import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s40347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1044949469739221060) (lf 57349)) (node (lf 14966595743) (lf 7822338305145354944536) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8486529189186280128556) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1035947769116541018) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 125355869642884) (lf 7379535384781250838556) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 125352379449396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 828752500785184780) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 109955995041799) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 4295393320) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 7822338323837052616762) (lf 114912858317001) (lf 114912858317001)) (node (lf 974951) (lf 738675005847797786) (lf 974951) (lf 974951))) (node (node (lf 88520954912905) (lf 1026937269984591883) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 94562295382060) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 8486457146985404858440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 828759099599880230) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 1053925883742339096) (lf 4362346525) (lf 4362346525)) (node (lf 47833655337027) (lf 918836583665713204) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 8781343808202534502408) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774704907479523460) (lf 83571943833624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26940786663461) (lf 85769960554524) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995074) (lf 981884780365217846) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7449927759) (lf 828750302298767380) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801187861) (lf 8053489675) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 100063611633704) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8412697184591615311930) (lf 14698569875) (lf 14698569875)) (node (lf 210014640521278) (lf 8781541976481743814682) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590957989897477251082) (lf 119854821228555) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515702) (lf 8412535047308448284716) (lf 1515702) (lf 1515702)) (node (lf 6241820701) (lf 954875276960628812) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 999900283755282474) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 6862963500321660567580) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8053588020) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 85770967367708) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 8043735265026314502172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13960323274) (lf 954863182332723254) (lf 13960323274) (lf 13960323274)) (node (lf 16040730801) (lf 8191291198819703324692) (lf 16040730801) (lf 16040730801))) (node (node (lf 954848892909928580) (lf 102263641784378) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737416605713) (lf 8053588008) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 1026932871938015296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260681) (lf 891813892027105312) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621714) (lf 83570937102360) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466155389082) (lf 1053936877918748716) (lf 104466155389082) (lf 104466155389082)) (node (lf 6376103969) (lf 1026932873280389196) (lf 6376103969) (lf 6376103969)) (node (lf 3424565) (lf 936853188446388286) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 55528357404707) (lf 981870486713958428) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047028745) (lf 981901273039798324) (lf 7047028745) (lf 7047028745)) (node (lf 15638257893) (lf 8191246156226359771144) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731940489) (lf 94567060111404) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 1026906485001322524) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1035927977907241014) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 8191147084731138834454) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 109960223178824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959840787) (lf 116556286296104) (lf 3959840787) (lf 3959840787)) (node (lf 8120868937) (lf 1053962166686400576) (lf 8120868937) (lf 8120868937)) (node (lf 3227925) (lf 8191102056431446442020) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575436) (lf 819738703118647320) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015575691422) (lf 918828890037256236) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1035944470581657684) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 1044949475108126800) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 8781587036667273412678) (lf 155655)) (node (lf 12819095703) (lf 954846689658306584) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1035922480349102124) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 1053968764695822438) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540153895) (lf 8043618171436002656284) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 7379535399074901999670) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 855785093665898508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 112159246352436) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 119852807651368) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724066449) (lf 8633995063081749282874) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 7674593216869081333786) (lf 7986798647) (lf 7986798647))) (node (node (lf 6789122479188201341064) (lf 1053958868151468043) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 981879282806980652) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 1026930672914841672) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522845) (lf 101166210383910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 837755296490520604) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217785703672605851654) (lf 1026922976333217844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 828750301493461000) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828892453707908) (lf 900803493189845003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727649128487) (lf 8043681221830785957916) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 7822320307239519846454) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943823) (lf 8560009907512451268628) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840614172431630340) (lf 900819990092513334) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819243183) (lf 954865381221548072) (lf 12819243183) (lf 12819243183)) (node (lf 6241820693) (lf 8634103149472806371386) (lf 6241820693) (lf 6241820693)) (node (lf 3195139) (lf 828752502127362080) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 126451891093515) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 8634031101774372962380) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 855785096081817648) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 7822194192156302082076) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 981894675969933364) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 855785093397463048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927837191354318982) (lf 85770967646236) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 954848890963263516) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960323212) (lf 954863184614424630) (lf 13960323212) (lf 13960323212)) (node (lf 1712305) (lf 6272586621870053474326) (lf 1712305) (lf 1712305))) (node (node (lf 84022336846697872777953286) (lf 1053944574500093963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 1035937872303685672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167561) (lf 981901273039798336) (lf 5839167561) (lf 5839167561)) (node (lf 3195149) (lf 1044936279357980704) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 774702704563159064) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 900814489246040108) (lf 35738356244535) (lf 35738356244535)) (node (lf 761889) (lf 981901273039814740) (lf 761889) (lf 761889)) (node (lf 3359031) (lf 108863999754308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3391859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 55528894308389) (lf 85769960456220) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 116556286296116) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 8560289124092278980616) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715081) (lf 900814488306286603) (lf 10805715081) (lf 10805715081)) (node (lf 59926403964965) (lf 94561490010152) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 954865381221597242) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 1044936278686892054) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 109960223457352) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 128649974693928) (lf 12550824099) (lf 12550824099)) (node (lf 991257) (lf 125352379449408) (lf 991257) (lf 991257)) (node (lf 3162391) (lf 8560081973902582349860) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 837753101628162072) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 8486457131592242069548) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442819) (lf 1053962166686400598) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 891817184522174526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8781695136252470034526) (lf 548883)) (node (lf 1318945) (lf 981868287690981400) (lf 1318945) (lf 1318945)) (node (lf 55530505150469) (lf 918834384642424884) (lf 55530505150469) (lf 55530505150469)) (node (lf 15571132580) (lf 5903624711100845686792) (lf 15571132580) (lf 15571132580))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338427555) (lf 837755300651417628) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314784459) (lf 8043618185729653817398) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 936849886958714892) (lf 7315742765) (lf 7315742765))) (node (node (lf 7748434236364146507923) (lf 9060401204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 100059853537320) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8412670162993851039802) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 7453250302382673575962) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 828750302635278472) (lf 119855827861590) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802505322663) (lf 94566053478444) (lf 135802505322663) (lf 135802505322663)) (node (lf 761947) (lf 8412697192288196706376) (lf 761947) (lf 761947)) (node (lf 3162407) (lf 999900283486847014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 88521290514584) (lf 954848888546983964) (lf 88521290514584) (lf 88521290514584)) (node (lf 127007083520195) (lf 109955995140148) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 828752500516749320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 83571944390680) (lf 647199) (lf 647199)) (node (lf 57727112224777) (lf 900805695434719260) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 8486403093894271664182) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 855785094202769428) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 86321931657349) (lf 100064618528822) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 102262634922024) (lf 16040452267) (lf 16040452267)) (node (lf 14295908500) (lf 1053944575440011322) (lf 14295908500) (lf 14295908500)) (node (lf 3318163) (lf 6494001599448057430048) (lf 3318163) (lf 3318163))) (node (node (lf 102815008776339) (lf 702645107438092312) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814563866) (lf 8633913990591875072044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087639) (lf 1035940071327055948) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 999900284157935664) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 774704905868115996) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 954875276826345524) (lf 4899528713) (lf 4899528713)) (node (lf 57731273269289) (lf 999900281473581064) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288473613) (lf 100059182333963) (lf 3288473613) (lf 3288473613)) (node (lf 129205167055019) (lf 1053928081825906716) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 1053942375477067830) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 828750302432985110) (lf 958547) (lf 958547))) (node (node (lf 84023517546408279781031942) (lf 9060401216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318457409680) (lf 1026932871938015272) (lf 97318457409680) (lf 97318457409680)) (node (lf 991319) (lf 116556286296128) (lf 991319) (lf 991319)) (node (lf 3162383) (lf 999887084515262496) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 83567179104280) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 8633977040986658373676) (lf 4362592287) (lf 4362592287)) (node (lf 6913040483) (lf 116556286312532) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 130854232637508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88255274378863047984037892) (lf 7527091322972686172188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127556839325832) (lf 128649974693940) (lf 127556839325832) (lf 127556839325832)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 981879282806915079) (lf 14027071633) (lf 14027071633)) (node (lf 59926403915789) (lf 954857684640038952) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1035930175722225722) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 8191246163922941165590) (lf 958565) (lf 958565))) (node (node (lf 18143619751945) (lf 981896874993221643) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387172460461703204) (lf 119854821228584) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398212635) (lf 918844280918343752) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 936849888569327652) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 83570937298968) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1026915279752052780) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 125352379449430) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260741) (lf 8781541996272953114686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 83570937479192) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115941660810297348) (lf 1026920777309929524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 6272586614173472079880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583015338118) (lf 981870486714056732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768067) (lf 900819985864589366) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 828744804740546580) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 125353386082356) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 100061329932328) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1026922976333447226) (lf 14698586323) (lf 14698586323)) (node (lf 7986864223) (lf 8781442897289941483546) (lf 7986864223) (lf 7986864223))) (node (node (lf 50029859676187) (lf 9060679766) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 8634103157169387765832) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 119852807749684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 6494001586253917896712) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 837755296490422283) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 8412634117704157593628) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 8043699250522946633782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927441) (lf 891794094777991188) (lf 16040927441) (lf 16040927441))) (node (node (lf 702645114753925252) (lf 100063611633675) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450033) (lf 5771886632) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 109959216431168) (lf 6376054855) (lf 6376054855)) (node (lf 3383707) (lf 8560081971703559094304) (lf 3383707) (lf 3383707))) (node (node (lf 837756402579759250) (lf 83567179005976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911211163) (lf 954857684640202796) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177917086) (lf 8486484170782192386124) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 8781541988576371720240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 900805692213329948) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 1035940071326974004) (lf 4899512329) (lf 4899512329)) (node (lf 66527500509225) (lf 936823494653018120) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957257) (lf 116553870016523) (lf 5435957257) (lf 5435957257)) (node (lf 1053944579064430763) (lf 8634058096983858167836) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 981884782378696758) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 828752501456273430) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 8053587979) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187619) (lf 981901273039798312) (lf 3557187619) (lf 3557187619)) (node (lf 8120885273) (lf 128649974693952) (lf 8120885273) (lf 8120885273)) (node (lf 3293455) (lf 8781650066171335786528) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 819738699360550936) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911309471) (lf 8043699245025388494892) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 981901275053113428) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1071965575314260038) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 125355869642914) (lf 8412535038512355262492) (lf 125355869642914) (lf 125355869642914)) (node (lf 50033081294923) (lf 1053962166686400564) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355929156955920744490) (lf 7453178237092054122508) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1812111379) (lf 1053936877918584839) (lf 1812111379) (lf 1812111379)) (node (lf 11068532857727317475340) (lf 1035922479140667432) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465229) (lf 900822185827434554) (lf 5436465229) (lf 5436465229)) (node (lf 991351) (lf 6272613645666841002010) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 116557292945492) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 126451891093544) (lf 1499191) (lf 1499191)) (node (lf 12765570287955624935450) (lf 918844283200045128) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244315) (lf 8191291207615796346916) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 8043681219631762702360) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 8412697176895033917484) (lf 5570617411) (lf 5570617411)) (node (lf 59930430971941) (lf 8486529214475047567450) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 1044943972181000260) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1071971067906097220) (lf 90117)) (node (lf 10671579287) (lf 918817892639277080) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8634103141776224976940) (lf 15235375299) (lf 15235375299)) (node (lf 107598678058756990325784612) (lf 1053962167626055770) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 42333143932933) (lf 3391869) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 126451891093556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 828753600296828940) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 109960223064116) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 109955995041832) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 918836584336949306) (lf 14027448525) (lf 14027448525)) (node (lf 974935) (lf 6272640667264605274138) (lf 974935) (lf 974935))) (node (node (lf 101715631349909) (lf 1035944471588290644) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 900814488306352172) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 8634031099575349706824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 8191147093527231856678) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 4362346521) (lf 774704900767809564) (lf 4362346521) (lf 4362346521)) (node (lf 47834058006599) (lf 954865381221548084) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 6051252706886319079432) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918820095555379332) (lf 83571943931928) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 22542605918217) (lf 7527172387765978988572) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 1026920777310011446) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927727) (lf 7305631310497920057364) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801122309) (lf 837769590141796359) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449600047) (lf 102258876825640) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8634058113476532584506) (lf 1744981) (lf 1744981)) (node (lf 210014103650366) (lf 8781587012478017601562) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85232590957988797898440714) (lf 125352379449351) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416630936) (lf 819749698234925100) (lf 12416630936) (lf 12416630936)) (node (lf 6241755165) (lf 8043735291414593568844) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 891806189405896746) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 3422904355) (lf 774704902110019612) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 918844280247222324) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 828759097586614280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 981870486713761803) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 8412670146501176623132) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 8043735279319965663286) (lf 114362968260748) (lf 114362968260748)) (node (lf 1908945) (lf 8781587009179482718228) (lf 1908945) (lf 1908945))) (node (node (lf 954848893111279748) (lf 102260353220619) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 35737416572945) (lf 954873077803057192) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 1053954470104891456) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 909828290536620064) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 7379472332187444281368) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 94566053576748) (lf 102816283967642) (lf 102816283967642)) (node (lf 778321) (lf 8634112166567665778764) (lf 778321) (lf 778321)) (node (lf 3473717) (lf 999903583229689918) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528894275619) (lf 1026906483658752028) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035271) (lf 1026937269984591924) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 8560181037701221892104) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10805715085) (lf 94561490010123) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 8634112140179386712092) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1053942376416755766) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 855785094336987158) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1035937874518523976) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 119852807929896) (lf 12550856883) (lf 12550856883)) (node (lf 8120868889) (lf 119854821228608) (lf 8120868889) (lf 8120868889)) (node (lf 3277077) (lf 8560036937906308562980) (lf 3277077) (lf 3277077))) (node (node (lf 86321998758028) (lf 7379535382582227583000) (lf 86321998758028) (lf 86321998758028)) (node (lf 860289795624386718) (lf 954857684774584364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 1053958869091172436) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 1044957171689521246) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 8560289158177139441734) (lf 155659)) (node (lf 14966579351) (lf 8412670144302153367576) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1053936878858616876) (lf 55530505183301) (lf 55530505183301)) (node (lf 15571132642) (lf 101166210785318) (lf 15571132642) (lf 15571132642))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88858040197222780681601030) (lf 8412553052910864777244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 7527109351664846848054) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 101164465553420) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161207443) (lf 112155286732811) (lf 14161207443) (lf 14161207443)) (node (lf 95119165653132) (lf 125351036878888) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432081) (lf 918836586618650682) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 8191102050933888303130) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 116556286296071) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 1026915279751774252) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 1035937872303800392) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 873787397950718084) (lf 3473755) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521223381137) (lf 85766202261532) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821732469624815622) (lf 1035930175722176564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 8560009900915381501960) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 954846692946640920) (lf 253969) (lf 253969)) (node (lf 57727112241161) (lf 8412616103305648078876) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 900819986804178998) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 8191093040436098662420) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 900819985864507403) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 102260353220648) (lf 16040468655) (lf 16040468655)) (node (lf 5704818709) (lf 1026922977675739194) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 7010501426313609642016) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 128650914381831) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 837764094462738476) (lf 34638576050203) (lf 34638576050203)) (node (lf 778327) (lf 954875279242330188) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 101166881472560) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 774704903586414620) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 1026930672914726964) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498665) (lf 101164197117960) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 85769960259595) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 981870486714236956) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 981884780365398070) (lf 1695823) (lf 1695823)) (node (lf 130857454665904) (lf 7305604289999667413014) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 84023517438318590189256710) (lf 102262634921995) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215908654132681310224) (lf 109959216431144) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120885333) (lf 1026937269984591936) (lf 8120885333) (lf 8120885333)) (node (lf 3244301) (lf 7305766425083811184672) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 8412490000317058220056) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 8043681230626878980140) (lf 4362592315) (lf 4362592315)) (node (lf 663585) (lf 1026937269984608340) (lf 663585) (lf 663585)) (node (lf 3408183) (lf 111063023042628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187370117) (lf 3424627) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528894341157) (lf 6863008536317934354460) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557309112518) (lf 119852807929908) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 26941055082509) (lf 819749693805658152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 102260353269818) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 855766397136388118) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 954875280248963148) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 8053768232) (lf 12550824083) (lf 12550824083)) (node (lf 8120770585) (lf 126451891093568) (lf 8120770585) (lf 8120770585)) (node (lf 3211543) (lf 855785095276511268) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 900803493190172696) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 8634031084182186917932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442787) (lf 119854821228630) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 909831583300091966) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 35736342749213) (lf 1026904284635775000) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042021381) (lf 954863182198259764) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 918820090991345692) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 8412553067204515938358) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693645) (lf 999900281742016524) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 5771788299) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 900819985864507432) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8634031091878768312378) (lf 5839167571) (lf 5839167571)) (node (lf 958573) (lf 828759098794573850) (lf 958573) (lf 958573))) (node (node (lf 828750302635262088) (lf 125351037157387) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802505322647) (lf 6863008545114027376684) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 8486484168583169130568) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 1044936279760633894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 88521290514576) (lf 85767678656540) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007486189767) (lf 112155286831156) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 7674584199774221926408) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 83570936971275) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727649128457) (lf 7822338307344378200092) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458639373) (lf 900819989085880374) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411994799) (lf 999900282278887444) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525703317) (lf 100061329932299) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 109955995140136) (lf 12819226791) (lf 12819226791)) (node (lf 14295908500) (lf 954873077803057216) (lf 14295908500) (lf 14295908500)) (node (lf 3350935) (lf 828753601639006240) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 7379400274593406222360) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414162721943142426) (lf 837764096744439852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967062734) (lf 1053954470104973388) (lf 14967062734) (lf 14967062734)) (node (lf 3522861) (lf 1044936280431722544) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 819740897712701468) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 112155958018100) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 1044936277747367944) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957261) (lf 102258474024971) (lf 5435957261) (lf 5435957261)) (node (lf 129205167022243) (lf 85769960734748) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 100063611895862) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 5771886603) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 1053954470104891432) (lf 1466419) (lf 1466419)) (node (lf 712729) (lf 119852807929920) (lf 712729) (lf 712729)) (node (lf 3211535) (lf 1071944679626932256) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875768844) (lf 954846689523826712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228341815) (lf 900814491527741484) (lf 4228341815) (lf 4228341815)) (node (lf 7181475939) (lf 8412697198885266473044) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 936857586492899398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3424633) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747592) (lf 8053768244) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13355938164705535475786) (lf 828747003226963980) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 11068262641749675245580) (lf 94563771711528) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 1053944574500143162) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 8560289131788860375062) (lf 958549) (lf 958549))) (node (node (lf 2214797333) (lf 1026932871938015243) (lf 2214797333) (lf 2214797333)) (node (lf 1387172460461703188) (lf 1035953265466703912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 8043699260418551283784) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 999900283352629284) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 7527172385566955733016) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1035922479141011500) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 1053968763756265558) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293509) (lf 8560289153779092930622) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 981868289704280088) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 100063611633716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 65428391780423) (lf 828747002958528520) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981061849222) (lf 1026906483658850332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982156300482) (lf 918834384642506806) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960551) (lf 7010438369321756573716) (lf 7449960551) (lf 7449960551))) (node (node (lf 46732801155093) (lf 125351036878859) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 1026920777309929512) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1035930175722405946) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 855785094605422618) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738724379) (lf 8053768203) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 7822239236948668891180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761933) (lf 1026930674257133640) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 8560289140584953397286) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 1053928081825529884) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 125351036977204) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870068535266394278) (lf 828753600028393480) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 918820090991050763) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 8633995046589074866204) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 8412634131997808754742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927409) (lf 8191246162823429537812) (lf 16040927409) (lf 16040927409))) (node (node (lf 7822122132367603810436) (lf 900822189115768890) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 125351036977192) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054807) (lf 954875276826345536) (lf 6376054807) (lf 6376054807)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615122) (lf 954846689523728408) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102816351084699) (lf 94563771875372) (lf 102816351084699) (lf 102816351084699)) (node (lf 14966964382) (lf 8634058123372137234508) (lf 14966964382) (lf 14966964382)) (node (lf 3309873) (lf 104465953226814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 29139809902627) (lf 918820090991247388) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259970569) (lf 1053954470104891444) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 999873890375729160) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288604689) (lf 119852807553035) (lf 3288604689) (lf 3288604689)) (node (lf 1053944578930204834) (lf 981870488727535644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 828753600967917590) (lf 811059) (lf 811059))) (node (node (lf 711652314142883974) (lf 954873077803057159) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 1026937269984591912) (lf 3557187603) (lf 3557187603)) (node (lf 696393) (lf 8053768256) (lf 696393) (lf 696393)) (node (lf 3326223) (lf 6494001601647080685604) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 7379517368183718068248) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844192430) (lf 8412634126500250615852) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504023779) (lf 8486529211176512684116) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 936859785516154954) (lf 3277119) (lf 3277119)))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 1026915284114751620) (lf 8486322014807327686684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 119854821228596) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355938164155175485482) (lf 8191048000041778364428) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5570207763) (lf 94566053412875) (lf 5570207763) (lf 5570207763)) (node (lf 11068532859376786243596) (lf 1053936877918584872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448841) (lf 8043681238323460374586) (lf 5436448841) (lf 5436448841)) (node (lf 8121147495) (lf 828750302701420570) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 981901273039798283) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 128650914381864) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 954873077937373256) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3277083) (lf 8560226089090658467876) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 8486403077401597247512) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486484153190006341676) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8634103167064992415834) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 1071965570347876420) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 8781560015069509140550) (lf 155653)) (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 1017928978064261315) (lf 1026915281094344748) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 107598678076771388835266596) (lf 1035953266674679908) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 56627600613411) (lf 7822257242551085383708) (lf 56627600613411) (lf 56627600613411)) (node (lf 99740291233317385788735498) (lf 128650914381876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 8191120057635816423436) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 109955995041803) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470564) (lf 112155286732840) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 974903) (lf 828753601236353050) (lf 974903) (lf 974903))) (node (node (lf 101715094446217) (lf 1053958868151468039) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 918828887084269612) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 954873080219074632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473693) (lf 8560081975002093977638) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 85765396955164) (lf 4362346513) (lf 4362346513)) (node (lf 56630687899719) (lf 102260353220660) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643271) (lf 6125039683181291503624) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 918828891648401540) (lf 900803493189844999) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727112241189) (lf 7822320292945868685340) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1035927976698970166) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 7674566191972782178324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83417800140907063963435012) (lf 837769590141796363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 900822184887795752) (lf 11879702699) (lf 11879702699)) (node (lf 51132995625029) (lf 981886981401952314) (lf 51132995625029) (lf 51132995625029)) (node (lf 3162371) (lf 8781650062872800903194) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 125352379449355) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416630936) (lf 837764092986343468) (lf 12416630936) (lf 12416630936)) (node (lf 1826911) (lf 8412670172889455689804) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1071950177185071146) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 7379472334386467536924) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 954873077803057204) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8191147077034557440008) (lf 1908841) (lf 1908841))) (node (node (lf 1695903) (lf 1026906483658555399) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 8486457122796149047324) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260748) (lf 8412670160794827784246) (lf 114362968260748) (lf 114362968260748)) (node (lf 1908913) (lf 8781650059574266019860) (lf 1908913) (lf 1908913))) (node (node (lf 1237015) (lf 981886979388424203) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 109956934729768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038389123694614) (lf 112158239719488) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 936849888300892192) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 7527046284777389129752) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 7527172396562072010796) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778273) (lf 1035940072535146572) (lf 778273) (lf 778273)) (node (lf 3506485) (lf 1044939579503476798) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078370853) (lf 1035913683047710748) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 1035944469373550644) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 8191291192222633558024) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 11879456909) (lf 11879456909)) (node (lf 59926672416811) (lf 1035913684256079900) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 900822184887844922) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 101165136642070) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 1053952273028038728) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 125351037157416) (lf 12282388643) (lf 12282388643)) (node (lf 991305) (lf 1035953265466703936) (lf 991305) (lf 991305)) (node (lf 3293461) (lf 828755800930730020) (lf 3293461) (lf 3293461))) (node (node (lf 87971467526284) (lf 837753099346460696) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356162593) (lf 8043735273822407524396) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 1026940568519524438) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 1071978769453793374) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 8781650087062056714310) (lf 548875)) (node (lf 14966841503) (lf 8634031073187070640152) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 100059853537332) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603428) (lf 122058139672670) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811084653856798556166) (lf 8486340029205837201436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 7822257256844736544822) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 891813890684928012) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013756563) (lf 116557292929076) (lf 12013756563) (lf 12013756563)) (node (lf 96768634421388) (lf 8053489704) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027399313) (lf 954865381355978810) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 6494019610548032061466) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302635278484) (lf 116557293224020) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841239) (lf 1035922479140732972) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 1053952271081717832) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 725166411895472272) (lf 900805692213231644) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768226848774) (lf 1053944574500094004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 6125057697579801018376) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 83571944112152) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 8486403079600620503068) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 8043681236124437119030) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 828753600833699860) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 954863182198259719) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 1026922976333217832) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 8634112156672061128762) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 8191093047033168429088) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 128651921129578) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 8043618180232095678508) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 778319) (lf 981896874993303628) (lf 778319) (lf 778319)) (node (lf 3391789) (lf 891813893100847152) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 8043555121041219354652) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1035937872303685684) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 891813890416492552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 3489988615) (lf 1140957193) (lf 1140957193)) (node (lf 102816082649251) (lf 1026906483659030556) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 1026920777310191670) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 7453178242589612261398) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 109960223064128) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879702701) (lf 954875276826345512) (lf 11879702701) (lf 11879702701)) (node (lf 5839167513) (lf 1035944469373550656) (lf 5839167513) (lf 5839167513)) (node (lf 3293453) (lf 891800691847757856) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875818004) (lf 8633850929201975492632) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4362592311) (lf 8412616112101741101100) (lf 4362592311) (lf 4362592311)) (node (lf 1585318752055590944) (lf 1035944469373567060) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3424567) (lf 114361557975108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528357404677) (lf 819740898383806492) (lf 55528357404677) (lf 55528357404677)) (node (lf 114362699792520) (lf 125351037157428) (lf 114362699792520) (lf 114362699792520)) (node (lf 61030211084363) (lf 828743704692031500) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14026940553) (lf 954857684640038919) (lf 14026940553) (lf 14026940553)) (node (lf 59926672416805) (lf 94562295316520) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 981886979388473402) (lf 16040714443) (lf 16040714443)) (node (lf 135255098540210) (lf 8191210135125922136086) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214797335) (lf 954875276826345483) (lf 2214797335) (lf 2214797335)) (node (lf 837769598262853778) (lf 1026940568519524392) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900401952093700120) (lf 128650914381888) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3227927) (lf 891813892295540772) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 954846689523925016) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 954857687056285740) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1035953265466703958) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 999903577189679166) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846493) (lf 1035911484024733720) (lf 2214846493) (lf 2214846493)) (node (lf 97926090784102505085681668) (lf 100061329932340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 954848888547180572) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461699) (lf 8486340043499488362550) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693613) (lf 1044936278015803404) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004465171) (lf 119855827861556) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 918834384642424872) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 954865383637680186) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 7305703371390492999706) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 126450683002891) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 819749694476828716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 981894677983346760) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 88521290481808) (lf 981870486713860124) (lf 88521290481808) (lf 88521290481808)) (node (lf 927851487757353094) (lf 116553870213172) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 8191093033839028895752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 774704900767711243) (lf 1187975) (lf 1187975)) (node (lf 10920940892388331929636) (lf 918820091662532636) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551661581) (lf 7822338321638029361206) (lf 59928551661581) (lf 59928551661581)) (node (lf 1076488969238724782) (lf 1071957876316946452) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108257235077) (lf 981884780365135883) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 112155286831144) (lf 16040452263) (lf 16040452263)) (node (lf 14295908500) (lf 109956934729792) (lf 14295908500) (lf 14295908500)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 7822122132363240767512) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 900814488306450476) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 112158239801420) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178801) (lf 891809487940780080) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 837755296490618908) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 981896874993221684) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738601) (lf 1071957875511640072) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731785) (lf 109960223064104) (lf 2214731785) (lf 2214731785)) (node (lf 837765199746654370) (lf 8412697168098940895260) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 8412697182392592056374) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 8191075027137100775446) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 8053587975) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 112158239719464) (lf 3691421747) (lf 3691421747)) (node (lf 8120885321) (lf 125351037157440) (lf 8120885321) (lf 8120885321)) (node (lf 3244303) (lf 8191246169420499304480) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 83568655499288) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 7822338316140471222316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778806339) (lf 8486484175180238897236) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 999907981276201030) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125905692565637) (lf 819740899860201500) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557309112456) (lf 1026940568519524404) (lf 127557309112456) (lf 127557309112456)) (node (lf 13355938164705535475754) (lf 7010456379322219577356) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1204243) (lf 1026915279751708679) (lf 1204243) (lf 1204243)) (node (lf 11068532859376786292772) (lf 981879282806915112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 102262634971194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958517) (lf 8781650060673777647638) (lf 958517) (lf 958517))) (node (node (lf 1677893641) (lf 112158239719431) (lf 1677893641) (lf 1677893641)) (node (lf 11363716796102272647188) (lf 1053967664244621352) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765570287955625001034) (lf 8412634141893413404744) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162395) (lf 1044936279626416164) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 7822320290746845429784) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 1053936877918928940) (lf 5570601027) (lf 5570601027)) (node (lf 59930162520101) (lf 126451891093590) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342661) (lf 936857579513495620) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 1026904285978066968) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926681115943860034904068) (lf 102258876825652) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552835717) (lf 702645113813434392) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 1035913683047809052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576194228418) (lf 954863182198341686) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449960527) (lf 828747003763834900) (lf 7449960527) (lf 7449960527))) (node (node (lf 29139004465157) (lf 126452897726516) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468971) (lf 1035927976698888232) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1053944574500323386) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652382) (lf 999900282681540634) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 819749695953223724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 1035937873511891016) (lf 761885) (lf 761885)) (node (lf 3522857) (lf 8781650069469870669862) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 85769960357916) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 126450682822708) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 7674593206973476683784) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 954848891969896476) (lf 1302663) (lf 1302663)) (node (lf 90067113590792198824411146) (lf 918820093944234012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 8486421108292781178934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958097) (lf 8781541973183208931348) (lf 1958097) (lf 1958097))) (node (node (lf 954848893111279762) (lf 918836583665713163) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35737416622121) (lf 126450682822696) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 112155958018112) (lf 5839052823) (lf 5839052823)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952629915) (lf 83568655400984) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466155454634) (lf 981879282807078956) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610177917086) (lf 981896877006602316) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375413) (lf 891817192172601406) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 55528088969251) (lf 954848888547082268) (lf 55528088969251) (lf 55528088969251)) (node (lf 7047094345) (lf 112158239719476) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 1044909887320522760) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5436088337) (lf 8053391371) (lf 5436088337) (lf 5436088337)) (node (lf 1053944579064422562) (lf 8486529180390187106332) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 8634103147273783115830) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7010528442413815775254) (lf 679987) (lf 679987))) (node (node (lf 819738705199775878) (lf 954873081225707592) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959873587) (lf 1035944469373550632) (lf 3959873587) (lf 3959873587)) (node (lf 991317) (lf 1026940568519524416) (lf 991317) (lf 991317)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 7527091320773662916632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844192414) (lf 8486421102795223040044) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772459235) (lf 8634103163766457532500) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 125355399856260) (lf 819740902141902876) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1035953265466703924) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 8781343810401557757964) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 100059182432267) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 94566053412904) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 8486403096093294919738) (lf 5436448785) (lf 5436448785)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954929289) (lf 1026937269984591879) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 819749693805723692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 8043735289215570313288) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 8560289139485441769508) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 8633977029991542095896) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8634058105779951190060) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 1026940569861783642) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 1044946171204288580) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 8191291226307494019142) (lf 286725)) (node (lf 14966579355) (lf 918817894920978456) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150531) (lf 8634112148975479734316) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304034852) (lf 1053967665184194660) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628003282983) (lf 837755298369716252) (lf 56628003282983) (lf 56628003282983)) (node (lf 113813212455107) (lf 837769590544482358) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 8560054939110678544396) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 112155286732807) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 5771788328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432137) (lf 8412634134196832010298) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 747682205102555162) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715631349897) (lf 1053958870097805396) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505339063) (lf 954857684640104492) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 981894675970048072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 819740897712603164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 981886979388424244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 6493974564656153624584) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 918828892453732493) (lf 900803497418096664) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663433) (lf 900805693153017884) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 100063611715638) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 8191075026037589147668) (lf 16040943847) (lf 16040943847))) (node (node (lf 83418980732527781374738436) (lf 900819985864507399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 918836583665713192) (lf 11879702695) (lf 11879702695)) (node (lf 6241820741) (lf 8486529196882861523002) (lf 6241820741) (lf 6241820741)) (node (lf 3187075) (lf 6125057710773940551712) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 126451891093511) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515672) (lf 7527109346167288709164) (lf 1515672) (lf 1515672)) (node (lf 6376087639) (lf 8486457149184428113996) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 7527046286976412385308) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 109956934729780) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 8560081958509419560968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 8634031075386093895708) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758972044) (lf 8634031089679745056822) (lf 13758972044) (lf 13758972044)) (node (lf 15638077617) (lf 6125012669280108625942) (lf 15638077617) (lf 15638077617))) (node (node (lf 47832447000599) (lf 1026922976333217803) (lf 47832447000599) (lf 47832447000599)) (node (lf 11215841098488869093392) (lf 1026930672914726952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 712789) (lf 116554004594752) (lf 712789) (lf 712789)) (node (lf 3178765) (lf 999900283084193824) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 7822194189957278826520) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 7822320301741961707564) (lf 1564735) (lf 1564735)) (node (lf 6376005665) (lf 1053954471044661324) (lf 6376005665) (lf 6376005665)) (node (lf 3522869) (lf 1071961177267748926) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760605864921497911300) (lf 3359091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528357437477) (lf 1053928081825628188) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 1053958868151468084) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 8560226073697495678984) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940557) (lf 837764092583575563) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 1053928082765594652) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 918836583665762362) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 109959216431111) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 126450683002920) (lf 12282388627) (lf 12282388627)) (node (lf 598041) (lf 1053967664244621376) (lf 598041) (lf 598041)) (node (lf 3326229) (lf 828759099465662500) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 8633913979596758794264) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8412670155297269645356) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1035947767908483158) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1071984267011932264) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 8781650089261079969866) (lf 286739)) (node (lf 8191210140627843104918) (lf 954846691940007960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 900819985864507444) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781412) (lf 828739306377019400) (lf 15369781412) (lf 15369781412))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 88859811120685952352403462) (lf 8633913981795782049820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 837769592020877366) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 909828289194442764) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161240211) (lf 116553870114827) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 837769590141796392) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 8043735281518988918842) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577773750) (lf 828755800259641370) (lf 16577773750) (lf 16577773750))) (node (node (lf 828746454143238280) (lf 116556286296075) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 1053936877918650412) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 109959216545864) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 918820090991149084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768159698950) (lf 102262634922036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 6493992579054663139336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 1035911486239457304) (lf 253963) (lf 253963)) (node (lf 57727649128485) (lf 8633977032190565351452) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 8412616117599299239990) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8781442893991406600212) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 954863182198259723) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 1053944574500093992) (lf 12819226795) (lf 12819226795)) (node (lf 1745106) (lf 1035930176930496570) (lf 1745106) (lf 1745106)) (node (lf 3293443) (lf 8560027928508030550048) (lf 3293443) (lf 3293443))) (node (node (lf 120409073885339) (lf 128650914381835) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 8412553061706957799468) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 778271) (lf 1026932871938097228) (lf 778271) (lf 778271)) (node (lf 3440941) (lf 909828291610361904) (lf 3440941) (lf 3440941)))) (node (node (node (lf 738671712145571973) (lf 3342697) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12013854883) (lf 8412490002516081475612) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 109959216431156) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 936849886690279432) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3489988619) (lf 2214731789) (lf 2214731789)) (node (lf 129204361715875) (lf 1035913683047989276) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 1035927976699150390) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 8781343815899115896854) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279848181766) (lf 116557292929088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 112155958018088) (lf 11879686289) (lf 11879686289)) (node (lf 712777) (lf 1053958868151468096) (lf 712777) (lf 712777)) (node (lf 3326221) (lf 936836688792551456) (lf 3326221) (lf 3326221))) (node (node (lf 10478164982626875817996) (lf 774702706844860440) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362592303) (lf 8486403088396713525292) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 1053958868151484500) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 122058139484228) (lf 3522871) (lf 3522871)))) (node (node (node (lf 684626317392527492) (lf 3375481) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528894275589) (lf 7379517370382741323804) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044949476249747592) (lf 126450683002932) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 59926672416781) (lf 918828887084204072) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 1026922976333267002) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 999881586957123606) (lf 991349) (lf 991349))) (node (node (lf 1677910025) (lf 112155958018059) (lf 1677910025) (lf 1677910025)) (node (lf 29140480991253) (lf 1053962166686400552) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 7822338331533634011208) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 909828290805055524) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 83568655597592) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 981879282807259180) (lf 1597507) (lf 1597507)) (node (lf 59930430972003) (lf 1053967664244621398) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227973) (lf 1071961172301348926) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 4362346527) (lf 1053925882802651160) (lf 4362346527) (lf 4362346527)) (node (lf 97926681079912863791333380) (lf 981884780365135924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 6125012661583527231496) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 85767678853148) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 837769594302578742) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 8560199054298754662412) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004497941) (lf 119852807651339) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 954863182198259752) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 981886979388653626) (lf 6107619411) (lf 6107619411)) (node (lf 208914994790492) (lf 7453277323980437848090) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 32437673631771) (lf 128651921014870) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 8486529204579442917448) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 8191246172719034187814) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 88521156264080) (lf 1026906483658653724) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486430125394151096454) (lf 5771886644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 8560027915313891016712) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 85770967089180) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331913224) (lf 8043699236229295472668) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 100344827939109294114947140) (lf 918834385313693750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958121) (lf 8781505944386189901844) (lf 1958121) (lf 1958121))) (node (node (lf 117108525670533) (lf 1026920777309929483) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 116553870213160) (lf 16040583343) (lf 16040583343)) (node (lf 1745044) (lf 1026930672914726976) (lf 1745044) (lf 1745044)) (node (lf 3547567) (lf 828759099197227040) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 702645112806801432) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 918828887084367916) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967062686) (lf 8412697194487219961932) (lf 14967062686) (lf 14967062686)) (node (lf 3211569) (lf 1071953475719954480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 85766202359836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1026932871938015284) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 891787497708224520) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473609) (lf 112155286634507) (lf 3288473609) (lf 3288473609)) (node (lf 1053937981860438178) (lf 8486484144393913319452) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 8486484158687564480566) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 8781370837496880168982) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 9060679744) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 116554004594728) (lf 3959857203) (lf 3959857203)) (node (lf 5839069209) (lf 126450683002944) (lf 5839069209) (lf 5839069209)) (node (lf 3260687) (lf 8781541979780278698016) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 83570937200664) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309487) (lf 918828887755554860) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806307) (lf 8634058127770183745620) (lf 6778806307) (lf 6778806307)) (node (lf 3506491) (lf 1044943977549987910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900803498022609030) (lf 3473785) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 94569074278532) (lf 8043600157037493141532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1035947767908483124) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 7305604284502109274124) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 11068532859376786292748) (lf 1026915279751708712) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 7822320309438543102010) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 6125039693076896153626) (lf 2023543) (lf 2023543))) (node (node (lf 2214797321) (lf 112158239719435) (lf 2214797321) (lf 2214797321)) (node (lf 1387172460461588500) (lf 125352379449384) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765570287955625000986) (lf 8633995070778330677320) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195163) (lf 1071957877390688292) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 900803494129762328) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 94566053756972) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971973) (lf 128650914381910) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 999907975236206660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 1035911485232824344) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 900822184887795764) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7453178234893030866952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552966797) (lf 83571943735320) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 1053928081825726492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398221003) (lf 100061330014262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449960495) (lf 6125039689778361270292) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190509573) (lf 128651921014836) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228243495) (lf 1053942375476805672) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 102262635151418) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652350) (lf 8191246166121964421146) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590831888008332066826) (lf 119854821228551) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 8043600165833586163756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 1053952272021405768) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 855785095679164458) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 3422855203) (lf 774704901304713244) (lf 3422855203) (lf 3422855203)) (node (lf 1646665) (lf 128649974513716) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 8191102041038283653128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 954848888546885643) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 954848888681562140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 918834387595395126) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 8781559987581718446100) (lf 1958065) (lf 1958065))) (node (node (lf 954846693886673028) (lf 954865381221548043) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605737) (lf 128649974513704) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470487) (lf 981896874993221696) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 101165807730720) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 1035911484024356888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466155454618) (lf 1026915279751872556) (lf 104466155454618) (lf 104466155454618)) (node (lf 778333) (lf 8634103159368411021388) (lf 778333) (lf 778333)) (node (lf 3391797) (lf 909831590682116158) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 29140078338083) (lf 85767678754844) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416009) (lf 116554004594740) (lf 5436416009) (lf 5436416009)) (node (lf 13282196222757233557544) (lf 7674737322161552801800) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5436219409) (lf 94561490010119) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 8634103132980131954716) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1026920778652483638) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 8191120063133374562326) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 819742003801809030) (lf 109956934729735) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959840803) (lf 1053958868151468072) (lf 3959840803) (lf 3959840803)) (node (lf 696345) (lf 1035947767908483136) (lf 696345) (lf 696345)) (node (lf 3195157) (lf 7674593222366639472676) (lf 3195157) (lf 3195157))) (node (node (lf 87971467575444) (lf 819738700836945944) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015844126878) (lf 8633995055385167888428) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 1026937271326900308) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 999913478834339920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 1026915284114751620) (lf 837755296893321244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1053967664244621364) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 828750301761896460) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570224147) (lf 102258474123275) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292621) (lf 100059182432296) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 900822188109135930) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349911) (lf 1026937272333533268) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578646) (lf 837764092583641132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 8412670170690432434248) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 828755801064947750) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 900803496411463704) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 981879284820557868) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 8634112174264247173210) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 999913472794427460) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11403751658a0e13023bac87d0ee9458e03c80d105d600e4043516184d240ca8afc1fd01914576122827c8f431e84160475786621ad22b9c059008e01ca2b8c5730ae240da059c7570165413e023904ea2b703cc27180c8a2b3145c81e50eb81e613940644a7fa1d6022a535ca6b079a29fa8abc17d00b6056c00c910880df05ec037476390be1d8a8aac3e5044d1d463fb873a8e4f02cc3938750a2a741b432151518b5637a28a7c7f9100b21fc402514d864a03228a5c0e5019145261a780c8a1b302cc86c814aa28f039402e8327019145163379036a28700bc045475b8eb602ca866c10102812c3e330827c890b19c424248158e7e2052434c75101650a06140828c8f73221443486de8f2f0f2c587434b8e7e1ee2002c16b01aa0a9c18980048517014401a845b00c9001e1f2834a800b014400288310f2e0a2c00780072199001602887430ee200123edc85f0fb545063b68778a1a3005405990d10e5144fe080913e82bb016c0ae513f80b6082c0ad47ef90da1fba89ec247061120063ee8800a1d743ac059513b80960c0489cc24704ed1d4e3a980b2a26f03941a8513583060e9a899c051019a021c03291318e7e1d2a897c5910a2e169c2bb50bb80ba42ea896c32907bd0af603e82bca2371bbc88d512b867e0fb2894c3cb07cd449e44987d3910a1f4a3d2c85f0f491e9e40b87dd0e9d1d363d388310e994496072830306a143c6072830321e1448e43987e2a2430c9c14b511f8e221c5c438888511051e6e432879aa1bb02dc05e90dca23b016c080815ca1770c9c85d511b8df21c4288cc893104f221441351178d3218ea850c6ff0e220df415483e68fa342843e8487390ea21ca3acc759016520664428818a22b1bd41ab8372a2270f9c853d0a70fa1444638185ab0e41443e1ab837087c708141f1510d8c8e40ca885c35d07a60eba86bc0e321ad223e448888f21611d7e3af887f0e794426074817d00dd441e27380c8a20b13cc2dc50e781c2439a85fc0b7217d440637a9100845b03a4116510186ae44023cac0550eae1e5405986a1051d440e15f87a1816643443d0479f90fa1e7a39fc86d0e7d44061b89093075d43fe44887d0a1fb03141f147b78dea0dc485787108e931edc3a450fb8f421ede3db8346a1f321fc3a450c3a1860d1a81bc6df0e2e40dc43350f78e721c8287ac6ef21e71ce485850f180960282877c87f0f41438602a90e0a1db07a40e380b3011243ae3a8887d0e8d43a606882eb068d439e02180a0a1cb010c02281e28e67200405987330eb51d563aa80b28ff721b43fd50e38e620d1a870c2410519001603180050291412e023904aa1bf1d243dbc87f0f6d4376022806ea1b7138406447bb8f7602ca3b6c86d0ed943663b6886d0ea91eee3ab862d02911cc639887ba971b1a6c5c650d783b642fa3b4c87d0ed1430605990c10e75435642f877aa1a70164037477790fe1dda3fbc87d0fed434643f8752a19f02dc1a8476f8ede217c3ca50cd8292018c865c76910fa1cea864c87f0ebd431e4498853910a214a140c79701661cc43ac427984f2006c14050c582120702861c0b30f6a430643e8750a17f012405050bd80ba0ccc85dc245052d01d602c8074a17300740148276a16f1c04814c71f0e73223c39c888191021c5a1eec6f920510f6e1ee80c307b51f3e06283de8e6f1cdc3e75093a1261f42128c24f04a21bb285ac095099142ce0cd81cca1631be43905089a1121f42857c8710f7f22143df473590e61cd43f183e690270ce41f347278e4e204c27f50ad81e208ca855c20d07be031c2dd509b8e2e173484d8882a153092c01550a78e721f7a852c7050e41428e11183e8a1431ce43ef83e8a13f0fa41bf909d8fbe1f2644887c8a1372214419509984420fa284bc13303bd1f063e083e90e6a1f8a84ac88f212722443de509186e6417638b905d0f8121ae43586de903721d440d4825904a22443bf508f905a20e43eb508d91222092845c82521132244437508781de0d42842c7350f9a0dfa40fc891103d420e1df83c106d20b5a840c78320ff21d43e0507d865a0b5a83dc491098120d64398875106941e638283cd06f941de1248247078541d61df83c3048e41ce19782d6a0e313bc82a506f80b203ac03745b787f616da836c4e907f6128a835c101027141a65a68dab0caa3692833c139004a09f2000c00700020c4c1468791868e1e4443e87b4a0cb02dc05d85b4886b017c21a50638ffa18b642f876e8c4b10dc312862d0dd94186060802aa0bf1c5c41f905d90ea221a125c24904961bb282dc05f09d210d282cc4eb0945415e27980c8a0ab08042da50538b521732828c0e903fa05f4117504f81d201640c3806ea09b05e4080813a846f02d405e8232846308dc05b8230a09701642348072a093030c119504780b203ac03945b789d2126a2d9c5b7018a16ca822c4e50b71410e270849aa083138c2328434a07f1c5c1f38883110a1f8281ec59508fa1a3c81dc57520731c5c41290379122220281ac24d05a940ce37787110c0240c6438883d910a20f2817c2f5205b1c5c3d88865111140ae2c88576a0531c4438f886f204f22444475025821e06ea811c51b0a3a00aa810c35d07920eb280fc24d065a0a7a80ec5912037169c80cc5170ae9405e2a885651a6940562a885651955404e6ad854f1a71) (ReplayFast.packedGroup 6 0x7c40ce91410295499e11e82e7057949962f292638e1a1bb2930c0970611497e188823d05c20afa92ec4dd0c2a10a292dc0c701760a6400d8072a4b3080c0848160a47313a491c52578cea49561e3925385720ef2928c6d30e39493e07280a4a49b41fc3f1524b86c60ef2924c09f03c9491e813871ca48b0a247c352438ba21802920c8451075050e08181b8827b050c00c813ca47f0f1c888523da42614ba91dc32f07c126a628c852e932b26544d4523987f610da91bc78903a148d641f8854a4671bd4433480b901612ea918c0e7014948be1aa87c706e148b640e8886a4570d541e683e720f20a841b852298d1a477a913c6ef10b948962cf840f097515f62d8857ca4470f2c1d852218bba487e333860aa43b027c0d781e2a437146429a52198d2219de44088510ced485e1aa83cd06fd485643388570cf1484e373860a8f5721443d55211835e483e248858ca41b1f5483f9114a4170b2c1e152098bba1a0a903c3c7077d48162488586a4071e1c443480b90a2202a900c1af0b1147fe2d48578a3fb0cbc1ef51fb826e14d28fcc5e10bbe00aa8eec59d23b926562a88994a3ef14642c35149869a45228ebc59323ad47d689183e8a3e704cc29851f1824207428f7c85710cd47b61e383e8a3d70ecc87f877ea3d30b2c34251e791020d5c87f83b2a3cb0b2c1de51e386ae0eca8f0c24705ad477e03f807d23b1477603d807923b708840e751d98ba619e28ebc5150af50f8e19783b907c5475603f84d91071474e07180c8a3a3006413b51cf8ea2019a8e6c03501ae0acc22d8066a397178c34151c98086028a8e3c203021206e22c0c58120494716194835084971bb4125802b0bbe09fa087c1b9037a043c2c351c383d603dc29e814b0ada208c3b9516f8bd645ba8e0c56f0b6946fe27285ba87ff0ffc1fe86ec8f4301f418d83ab0f413a5e3638e96a37b138c21b51bb90be20a42ba51b98652421a8dbd07704f946d602d8209019146ce0178455096246c603291afa26202228d6c20b02b146ae2ee860aa35346641ef51a78b221cba8d2c4d30e4d457e02d915ea347174430251a1863a1d528cfc0c70a1d46761d5831b0eea1e7c8cd800f0581466e1d581f3033946661f0919786c60f0a875c329041a43aa82bc20d20ad46561f88426a3271aa40645191820205821c9c15b004e10d21c6c393071a1bb28c7c4ef0879415e19b9056a31b13bc21d518b8bba1a228c4c7610e95461e3ba819ea30b0d5c1d65183896202228c0c4e3086945fe1b887bf0fc20f9a8bec629087945ee0a5862d0e5945e6271850e8f231e4414651778a56049a8bac14b2282067a3a6c74d010d456e36f87bca2871f9c38b5133866e0f7a87dd05f0c092236188888ca1db1c5c833c7e707d1404e19b83e094ff1f243de489186220b84446c23d21f60afa445c59510b922260748181110b01148694883a1ba056a43fc0f10a1d1d26080815a873b1d240434395872a1b941ce487d80f229fa140c05505011e56190879490eb033c876462580be18923bdc31b0ef5001e18a8006890b01fc242486d80f244ca435c04d20cd21a680b901290cb017c8ad400583d60012431c07922852186026827680cf0144033406380a2018a034c05100d1019602880648c071bc430146058de218120cec07b0339022e03c808a811b01e404642bf80fa0afa0cfc07b033d069603d81a48857015c215442980ae10a2043c079010d120e03f8482884f015c213442f80ae10ba216c0570859068603d81a0851f0154147428d80aa0a320a8c05302a1052e029814a829b014c0a6414f80a6053a0a4c0530291120603f8480811301e404443758dea0dd21b9c6f506e50dde37a83768a5b1bcc29643718dea0dc2160c07d05811c463778710834701ec0d146078de2181a2ffc6f10bfd1806378860080df016c037485f90ea21aa423c875108d1f3643a87cc907f21d441f485d910a220a406c88510191eb644287ac8f0322143c0472b90da1caa426c86d10991d864368760907321f4434472590fa1c92401c87d10b91fa643e88028fcf1fa43f347d98fd21f623e3c7e90f8d1ece3f487b28f3b1fa43ce47898fd21e2241bc839106d20b641c882c903b20e440e4811907220423c3c8390f0d215e432885690932194424480f90ca203a420c86510811b7e44886de90a322444284845912221123eec7dd10c5213e3ee884e90471f7441148178fba205a3fac7dd0fe920c641888609043217c410478d90be1e32394c87f0e511fb643f87ec8f1f21fc3c74717911a1c5a443c88b0e2d220e441871690cf222438b472f910e1c5a36fc8670dbd005639780148e5b1cb400a472b8e560052394c72900291c963928014a2e7038402190d2a2430174890510f8dea443a820c05f20810a5e02e8296853f017414f429b80ba0a6a14cc05d05310a7602e829c886f017c21b415980b605620b0c05b02c101c602c807080ef016403b415b80b6056a039c05900e510e602f84388877017c21d505b87f6416a823c047208d412e076904aa03f017480f510980b6010c88451718bbe10128b7c5e9005545b63e187b190ca1ec20afc05b02bd45ae02d81fd02fa05623bdc07d03e60eac3bd819ca2d30a841a3434987ca0d2221ec05f08791dee3bd82c08f4b08042dd477b8f4a1dea8b3c5ab17dd20263ee880880df)) (q (ReplayFast.packedGroup 6 0x1c429dfc1af272d4ef6846857aa3bf091414b42f7a05a0bda3d5c2f90f56477a9ddc83f0c014ee6381871ca76f192c133869524854ed6193829ca76714ac09453b1804a006413e53af87020a6a9d6c24505354eae374863ea753177430651918dd60e6a215c3f10855057e0af919103254e9e07380a6a74b13cc9d1c20d0b710a3e120828ea74301340a04e15881e49da0b3c1671c2a059c0b68e28a73f1c342ed8638a73b0f0c17e9074a73737b42a38ddaa733010c23492f6a39303848e4427b848e09ea9cbc5190b114e561038142a727034c269887ca167165c85953918bce00aa9c7c3f3094e120283ec24d20f94a4694886ed0d020b7299bc4eb266d4e362f4848f0d054e2e9c5938d147e09a4527538d84ca099c531538b944628dc1358a24a71303bc11a53878a8e15446a8538585960c129c1c6e10dce09448a0c3270531054607e85ab0b5205448a081a4a7031fec21345ff8d2617fa9bfc55d0aa225e29bec355206d4d9e0e59366a6f71104732537983ae028a98bc23b262d4dde353863ca6eb160c0dd537383d6036c86c537184ee183a9b7c4a50a1d4db637186eb073d4dae7f28fdd0ce23e829b4c1f90a86052a9b3c2eb010d4d960e580cf01114d8e01b81c9024d4d8625780889c2300dc0678e10a6bf182c9aec6e70a694d6e361860a86f70dec002535985d6022a9abc5db0c154d563f383e69f931f1c1bb4e4da6aa393422c8fc8a6ab11442218e4aa6a71c448578372a6a3113c22b8e569ff311642308ff8a69f4af430350e1863243829a6c2b92041223e447911aa6970bac8614e639cc6110c72e531785424c5a9a4c1af26254d1e36b8372a68b1efc95d53438ffa1fec31687550016052a723c5d30d1a1802720ce471c81255e464822112ad21d603d8874a68317442ff46418f7e0dda31ec6410dc218f299fc4471f9938460e58e10a67b1be438e533b89221a0a99cc5650a9e266299bc5830b714cd604f84c8a6670f2c858533187ee1202997c871265b1efc1b8518984d2443a7cec0bd016a058c11a8f9c9c2302248c4812691434c94726489d803e005c09f9249003e005c09f889d11420884708532b806a019420bc41726531fb439e52c78d2a4b1a7cec05b00b23e72993c59121ed4c9622684551f914c8e39d87f7084d45fe1aa917ea643456c1b8434ba57a0dc21a3c34b068d229e45385530ace2582453c8a70a9e22b298dc7ed082940460b68e149f3b059c7ce8e1300b601640b28e149f3b016c0b380591c51059e0b3816b02e23a620b3cea102ce3b427cbd0111f363e5c30a8f9ca023404480586172019404630c861d20213d7e1e690a51e630f9c754c7e71135391e1508e469d3f06bc0ef4e279c4a0aa471348b785560acc79848a1916e2282708c05d00b23aa474f82ab1c2138ce7af82ab1c6522be44f88af114e22b4990842526354c8602e80591c763e041568f5ca63f0a9c1518f66a63b0a8c733531b80be016472682a31ed94c6633f86810c714c5e1898280a13f07c40f9909ea62b0b74989c363077d4c461f88443084d4c3e2a88acc851b08ec190828c80e3010c0708070a61b007401180292617408c2995309899a129c24084150fde201a21bc4f1086d3ce679c82a71e694c1e35885e30c714c1605d80b90d694c0e0778232a6030c5c0688754a5ff094414b52fd88061bb20bcc17902b54bee2c185b6851f0c6414752f983b2050a0a8c1f702a145d60f880fd038a05948ba52f781c201ca3eec2bf0f521f7435252b7a56e1a9297ac04d0c1d19f6276867d08061272979c86710ae19ca455c8571055228644e88ab0242228245bd2f3116e046c45e52f38232045c48652f18aee20940e752e78d264b9a977c04500e94bb636d8374a5d71034974c5d30bfd4b9e20586530bfd4b960ff926ea5c719cc863871ca5c3124426352c98bb64b2296fc5dd058a1a1296ec697010a4b6e433880f09794b6624584c4a5af16442d48574a5ab027c18452d38d2a099c19f82faa5a30f341f44e559fa239542238fd8a56b1bd495a52cf9c763e242238f8aa59b3dfc7c686711f294b2e397907f06e14b26331860aa58f099c30352c58ba21bc481b52c384d6443a960c6990e3d39b67508e9d038e39b295fc27d06154af642087c2a5770d541b952b98226078a95bc8310eb148de91b8716a56b417488752b38ba61802958c47d0ce54abe23e8574a55b11f433c52ab8a321632954c867108217fa953c8570ce947be8f78674a54b14542d4903ca10b421444a529b8f8e4a6a951c73710f54a861ab9090a26316a42bb4863805e0194898886286ff1bfc1ae837314fe0dfa94fc6ff06ba0f2484f529d90be225294dc87b0e214a66196824d05310a2e14590cb02914a5e193928ea52b2d6c5a6840b16850bc637a87bf10ba0bc41bb50b78d221a6c85b52938d220aec44090ff07594a4612982550dd94a3e1228298a51b170c2e58f50a517039417f80a4a51308141dc81b8a50f1c0438f528581de4a0e0ff80c8a50303bc93fc201019149f6278843aa4f70c9417e9279848e0b52447c88f10dd40c68188710a4ef174c3025275a23215da8e7c4cf089a473c21652738ce2120a40ac81509fd49c63f3882ea2ef00fc8bb526f865e0322936c333052d1d7e22c852b00ca1d7c093526b821a0702934c7e107d1436602990d8833b) (q (ReplayFast.packedGroup 6 0x7413e5411803e128c01381bb03f6065400e814108060ae423b8081060212fc30794112896209637a928d28323a9456188251ba5506654d8d4b28323572a25d43d1f3a375c5638825a3b620949f1543d953e353c6b09419a7c620948f85411857247ae9ff941127ee4a3463a8c3b23d6298aa08cc6718f2299c61f91eb8a2a08842d492f0803f47ac00f415f82be06428f5c09f0912123415c84771a3a47ac0ca81ad03525064a0882dd287a0c94186825904ea512c9fb9447289b1bd49468d10a897319ca238d12a3d7347404f81e303c21624083944b003647ac09882dd018608d2a25d43d027e08a4a085419891a122468e809f057211dc0d681a928220b74a1e8325061a09d499a85072832505aa23d1e32126443aa08c021048e45241864d1d813e0b0c0d7921d03c2162408381790dc61baca0883bf25ca07fc11a805d12330f840c1839a803f007c2c486e70a42246468e9446a813502433d5447891a0ae423b944d288e512c37a9433a51a50cc9468dcaa88f0ae46898dcf288e353aa26c2b908ee512c9fb5449884a187a68ec01f1232162429086e72892347233dc5d90d3619eaa24c48d2892512ea1094392879512637982b908ee4a34a185441879634aaa1fc55d1be150e6123860e9a3b007c48c82b9283650e4a208ad11a3a50fc1e587d30fc24262a20d441288f0f2ca22d1850fb2510e44d9110a883152c698543f9a3a0f2c8c2543d85ba02fc015543ba24642624aec5fd0a5924662c485210dce246416382b912b950e62a38d5892bb123437a847712ba00aca10942d251a50dea1894359b9650ce2a88ddea8631574a17c5471be150b67ce942b9bc6265e2a88dce92bb1bd423b805900be4ce44cb928d282a25fca0f895c932f261c2a38996a8531be43818c72a84f225c8885425912e1c7a48cc589058e148437382b9091a11dc48c942128474f9c9fb542184ea183a48cd3ff08ee00ac02c805f1232228ca0fc5070cce11baa0ecc672837151c6384eb59d623ad438d8eb2a82721cc88d5411812e47aaa04c85f10a94ffe37786f318d14ff63228710a7df07ec06448af824248322c2c25906ed02d642e88712235007e2c28489099202d48e393fd27fe500c00f93fb115e504c28386c90d864d9c186860b0dd21b842b9839f07424a460c592909f3b1574481c5471bed22be26482b908ee141c9fc93f70dea22bc9468d7f0aca377a457cd830aca378a44fc3cb2201227638b88670fb2215c9f740b58992122424683bb0772502444f801727f602d402e805b00b21b0c9b3860b0dc20e7c1d0818b1f3a2272451d3391205227e16381b7115e00ac079827506192276451889d113d50262648489057211dca0994092821504ea0984c8a8331bcc2ad855d251a366aa0bc55b0aba367aa0ac55d0a8e2662a09c50727f1504628588aea81f1be4819540d86ee443c0908a8ea8174ce44ae5409921a261c4bf86f52519501e11081cc92332464946891ea80b08847ac5403849a0cb416e54018242088475053ff8036006416e80c303714ff605c80b705ba00940dc53fb820605029fcc55b0aba151c6c7529182ce283c91bc551141147ae28584c88b0b122424684bf013a025c2c248af858606d40644585803e0bfc18080810b0a065415c9237115e471c8f586110c1e1ba437085db2522030c1968143073e4fe411986450cce0e84039818927f60d5c1d987d50fae21cc3c393fd22362b229fed1db039e086c4f653fb99ee153c68653f99846319c6328c130e021a6c1e9910b224e1c7a8f5c195057211dc9fb86f527f24a345618d1123d6352a9fccd13158e353c8f5c35723d6476a00fc32f2512081400f80c8a7ef318c63393f18de24a32457c2b908ee06dc1dd83b9058e06d40a0802b00b601744c3890d0dea4a344bf86110c1e1b842ed88aea51b1a349f848af873e08cc02d80590cce0e847ce8189115d48de9468103036648da9fac6dd06e54a360a0928ca7e721cc3c153f18ba64852946d28d037207ec752528d836a48de1198ea49e9f215c9194ea78de6048491b4ea59d4a170c2e5928d0a563a9a752cea51e9e3ffa9f7c6790db6174c1d98c28a7db488c61653eb99021a3464253e9987e1a3461d53e78aba151c6394ec18ab615746274ea58a563b042e28ea4a7cb15742af89d6a767151c636536783f608ca7a7c5c51e9d4bc62cb92f0a5bb168c96e51c382e6470a3d0c1f30f414d8e01f93b2a613036c9b34f3987e64c2245bc8b71e714c0603c9300a39f03648e74e158d1a38529acc0f926c500e601c93589ff311447fc52eb8d1a4baa8c1c0d323054a161949284833b03f40ce457d8a2e15f29f1c59123fd46ce06991b2800f036c003448589b21212436c02f10d90f7637783dca0a7164482953af849e4eba9c7c4cd271d4cde1039336a6eb081c9ba5365806e4d920bcc1fd02f149de3469276a7c30f348525383840242b2313c62727054bde02192f68b03081c2c05035865a40d23d5d3e100f201f44c488ef0f5626029f0c8ef04d626029efd3cd27b602929eec49f093a00a4200920105b54f6e00d801d27b30b5c063849ca7af1b642bd53d5835e162a9e9c1af27a3162437583c2a79f01ec03e91e2a79b02e405d82d7005212729e5c4f3066203229e4d08106e54f1e38b8789039d4f1613582f8a787044c1bb53c190e6) (ReplayFast.packedGroup 6 0x525e0fd8233037602ec01384a2a92b16ac6f2549380320074a3fc1bb018a128aa3ec6ef0de23202a3ad33912d1253699c894c92cb4ce44b2546b8de61cbc90a907f0b9e51d2a29c025004e0b74a26c0c70945469606180c528fd423e0ca91e2985b009c00e813e930b007c8d28151013e0ae423b908f185a51f474e86f5130a5134a35945307961be42d49185224e1c824c2c9851bad51f674e86f5057211dca3e8de2985b0ae423b8c23186a4fdc63083cb0b5230b4322888f18d1423e00f8151234a157474e84770572423c379928d285d423ea0e855d1ada380c15c84771a620f2c8f5908f2309524601281c0a8d71bd4a35548f832a0782a46c11306e5522e36e857aa1131424064402380464222a44c33907d9469600f815125420b0c15c84771d3a4694a2a88590aba5214a2c548784220782a42c6f529070ae494648598dea11dc42c947da51a377a42cc47710b250bc8ecc68d23b1515674e86f5057211dca2a855d28d74a346e954558dea11dc9468dfca34b007c0a8809f1d3a4a8415c847728aa3e746f189859bba1bd425294530df226142d4946b27c64b5c0ca86dd03c60784089821106e61ef43e287bf204e20dc3f0905307da159406f91a4a8d720a4439911b0caa2d7a8d2c7210e3a0c8c1e891a4a8ab51ac6eb540d8dba0dc242cc09f08ee216441691d7032a4cd427084a30046009c00e940ca8471c141e6871ea81b078c0f0813f01e2502611480c8a7db08ac09f52a19d3a2272849c113032a078a844c0c109453a7604f933528aa13849f64ae38806128a44ec2b908ee508a33dc82d11321c720a8c01f02a219ec44e4add824252024aed09323091f5e37a92a08cf71bd415c84771d3a2574946867b15ba3444561819b23c61f5c41693e295bb3a744ae847705721bd4946867b27ae500c836851515c62a2c1ab8dff15ba18f43328aab0ac22b826ffc5d90e025022571c47705721bd494694830aba34aa33dd3d7280641b415c84771ba62b5469081211bfa4454a4087c30c8a215c31e867b1bf1257674e82b908ee37fc4ae8d13158e066c8f187d7105a51f24aece9d1bfe4f5ca01906d0572257456f8ae7151e422432286470c7a2b8a844ca9f1a5b0f2c88d90892309257623b8121290614548368d311a522574438911b0c8a191c31e8d2c92bb1bd43df881910ba2574a0654838336475c84791e29bff4f5ca01906d1a462b646eb8dfb0242380ca4086450c8e18f46ff5481a22a42be857911aa7af13b4198947e913b054400f8e9d11391b469eb86cf0da219e4455857aa7af220490a908d27ad3a766169481018e128c2018e9ca9030b74a1cc255287130b661682dd018e4fb625193e98806182a616c255048e183244ec2b908ee4fdc379889d185a4a346148c7514c6066c8eb882f0fb20ec41e58c3a985b30b463c8a672902066c41787d927da4fa244ec6f311024234a40928d113a30a463a819b14c552066168c7914ce066c8eb547f85ba00a4251547d8afa373aa3dd4131129456e1aa915b257551e684a871ea84b1c0434d867b28f2215c1e39424a8f314542ec87010cf6215442c885f105a0d4ca3491d6a8ef080c08481baa8eb1b6c1ba947384b2183aa38c7c1257551be4388710a7834f0442a534790ba1cbc438907f268e1c42a36c195280d51ae2ae8e02a8d306541df54678442074a40ec81d0a5948b6916852ca8cb40e48f5500d8b624032a30c2970c794036212900ca8bf41fc1bb4e558d363952a2dc7bd06e150fe2d485ab1b9120962ec921482a3007c4128150a87b15442b28d7aa4e337f428a83ed24e24b5aa19c64110e150161108ae6a3d7145496b4eb38b521a6ca02482589da121c28180c50176030441282ff0991209616384770d96191411984c90602027401588250c1e198433386e125324bdc8f58eb3078e4fe4a08d3c907ba223c34d85ab1b994f266c2854f1ba13ace1b583bf27f6042475951eba82e50aa760cec122a331a42b28c44904b0dac18082b9104a0efc8a894229e5b3cb4a1551518dea0f1c3229151251a47ac6ef8f2b1ba547aea1f85ab111e50ba8a8c3c70c8a5184796c903111e16a48a84f2b8b52223a412c081057206549fd91eb104a50f47528dd7158e37745af82210b5209a47964eb3873e0e849484151a8b60542755d24d07d9054600f84a3080605443058e9d8c1e3a66180945482a30b1c00f84a3003a09f423b801f0946008c013801d0282504418684bf0586025c06481e7061a025c04082c705860ea415c8f2b04224b940fe83bf262a0d4c1d094230dea0544a19942a82a3054437a928d1d324c3c5704e9982424f240e941519d5605440908ad195ce154456841519d663a6474e8eb1079a0542a2ecc850aa231c2795c2b91e56083c1e383d90742517437a8ea528a6517ca30cde31bae3774a308b5ea8c7037c393545d85725172a30c5a90caa223a795c2c705860ae410493150742517437a8ea528a63caca2fd28d1586374c11085a91e8d3cae6638ac71bba2d7c1e6822104d23caaa2ecea527ed5046a08945b85fe1b2426454598aa2372a8b0c65522c1448e1f691230e213aae54f8d671ac22cfc2d4812104d23aaaa29cd4f251a352aa08c01f0946100c1639411061a514ca2bc60b28ab1b0c26452919d4a4a42a29d44b094551462a88c6ca89f31a42a88c5ea897)))) (q (q (ReplayFast.packedGroup 6 0x48ac44e94e50dea53b46d594eb1aa153b6a769387a70e351aa76c6f529d253ae3478717135b1f1c3f3822129a60fb41a98339135a0dc2a74c5511b41539e1e690eca9cb30d49ff8c510d1e1c5c3f3822129a60d8c9688c12a9c7533c1ba54e186720c12a6bc68f0d1a315a915d22b1f3952de2ae8ae6a457227473d8f2d296e48ac2ae8aa0a4571bcc2ae8a69157a28f4347871711021f9c3e38737204e535c9158a7ca9bf0a841f354d786c60ef41e3911115a552de44e94b71cf6535c2ae94dd8a8e356aa6cc69b1879535e37982210aba536409094c90d1e1c5c3c487c729a6074c1a9808129ae0dd2a38c3cd28e1536662e868f0e2e2204a69902706c6531460d8c830d36508aa69c7890fce08841e183bd032a0f1c8ed83eb01020ce418454cf8dba14b2a5bc6f31cf63cb4a67855d1c0e52dc64254cf8de6227473d8f2d08ee1574a6d94d315c2533c55e54d3a9b61bcca698d69299e3512a69d4db0de60884a6c871702421f9c3c4940703a6065404083c106120f1ca6954db8d1e1a346e054d98de632049f58c5d299f221c433840f1022210425d94cf24ed535e12c830aa9ab039c05154d386720faaa68c68f0d1a2ae2a67c259282f020418549ad84b20c124b5c69b10b1227673d82c7113a26b415c94c1298a25ac6f18987299a260e2b28d8292d711dca0b86f512d636ac4128de092d71bd423b896b104a260ca6694618aca36024b5c96b299a15946b75417a7fe31444128c64935b227416394610aba26b4a609417299b199c3058611080609d40155461913a39eca3086f305723cb423b94c529961a3ca35855d104a2b92a35c12128d5532e2ae94c98a8e36d2a62c5db0cc2182aa61c5db0cc21832a30c89d1cf6524c16382c3057211dca61868f0de6209433b94c7298a1a643309460a98f1a3c37988250cee1a64a628661273d53162ae8c82a987157462e54c18a4206dc2c454bf84d2490aa5ec54b159952ee270849ca973191c38854b5a7ea14b244ec2b908ee2274a1a93f1285550c6a1894b9296a20963478824a973151c6f654318a8e36ba44ec89d0dea0ae473d8f2d08ee50c49f8855d296f2b9c6e38df70242103c3498513245952d6703854b1bdd525e1b19264a9270fec274849ca8231bac1df540b99024fc464250f38d364a1a796c1af0b124f442908401058e127405d80c520c202640f181e1026208d273dc01f27a6005e73d801721e60f1ca0580c50946100c30586450cce3cb49fc9410a81743cc1e38e7b003e4f5c00b8023281650aca08949702a313b419b8150a823191433086672821502e00f80171cf64f5c879802329260f5c0a884ed2816525e36591990991524e80983e1069a1b2ca05c66727f14a468589067a0ce226a72acc831caa313a8ccc6c521e21842879ce7b003e4f5c00b83bd07821ba41b1836b292606eca4b93fb04061324305866707424bdc9484f5183764662752c68d10b939ee00f801708ee39ec9e3940b1d4a50648798f50a57f0d5428b9036a1e71bd487992bf079a521666494558aa23302a29c3cd198543ce6a48d4b21e616a434683c7110e0f04416941d832a15e27a8c6f51bae378c5638d4f1bba331c2d486f904420f3487b8f510bee223aa0ccc6118c630d46098c6918ce16a434683cd21e9502e0fd81ff07814fce8888d52a78f0d8c1ec83bc9d4b005c73d80c50946009c00e8141003e4f1c0ff8ea4a78f0f04a4b8ea5a7ae3a9273dc01f002e39ec1e083c306d20d8c1f080c7069a128ca2583049cf7007c00b8195292606ec1b583bd078e39eca27942b257f1bd495f93c70d1a51629e3d43f21e94afe6ec8ddf1ba216a495f50f39a92352c6a885a90d1a43ca95fc703278d39ee23b801f27ce1bcc0128f9d27e639ec19c827d0616020495f903f07ce1a343f08ad5104e475a9f9c6f304fa0c2c04094190d1a221c753882d23ae2a629e3c68d21ed4afe11091db257e0faa950c70321ed39ee9d8830492ff0ef44a7c2050375005e00f848d09124f440db81b5002e243402c805f283e502c246848927a206dc0da9415121b452473a82730609005e00f93d1036a06dc0ca8489091a243473d86f525424fcc4a788bd002e25fc11080810d1a4f1a9f9c6f52292054473a83050612092412c8081097e0ef41e383370d9619149978ac31a9642648ed92bf8f021f82950c9871bc62b1c6a78ddd22920c240408b5f23b619549504017802e008495f53d7897e1b2418451a5a34a446a997c5d30d1a4bce82f8600a5434fcc88d51a586aa4cba486d3ff003e4f440da81950912507473d8c6314ba243461a868d22921c5c18487890102476a73dd415003e12249e881b7036a45240a88305061202e49d084bf26ce3a9273ad1490056262604e8308930b157463348598ba61a349794151a2924984064401f82a2007c74e801f02a2027c4c2807b00f221649eb91a528a647f40e08e751cfa1c6c73d4859803e05444c282b908ee0b0c950898928aa21642ae9485130126264c4855d135d52ce270852f0a3614642514b738cb219345b94de98aa237a2a58c19b155552be36d8678a01b1a6c8064dff86aa37faa56c2c7135252ae01194a32953408c29754a790ba52964499110a947007404e94a18946140c264549f818a0f82a4ec6d50e41526ea4c85650ad227f2a4ccd9f0a9e37da845d08b0af5) (q (ReplayFast.packedGroup 6 0x544193811f0b421bcc23b855d149250bc94682b90de6168434687170f121cbc41f907f02424f4468e819504d63a9c93b8375010210341aa84c90a0e32ca524c5a10de6122423b942f251a0ae437985a10d1a1c5c3c4872f107e0d8c09093d11a3a4f1c1de819504d60f5c75392770102103426485070a1625a4064411f823e506a470c339207d12ce10883ec823f047c25948df878e0ef2259c4b30b421bcc23b93b30d1a4a3438b82b90fce1e249e881950aba306c5c883cd07d516be32992ea823f047c259c55d1881047e1b185a10de6122423b93b30d1a4a3442c871705721f9c3c493d1077a06541e3811f07d62e4208fc36305720ef41eb83c7278e0c7434685a1094a047c1f5c22123b60b8c1f5411f878e168447088df01921a7487a91db280e032c2d7811f10f9124e37d94b8864f124c9e983270b3248ac2ce832789264f4c0a884b3064e297437a8ac714921a44a49847710ce215c44e8ac520d22b0c45e849d09c213b47965069958e1a4437a872f107e174c135860129e62b22193c4b32926054423b832717d6319c6d486f50d2e021483488bd093a13846f18887102212ec37a885d10e2353488d84571b0541a60a884b3064e2fac6d4808518ce524c23b8ddd0d2e1bd44438811097612e420584f71b06378c6a6c6f510ba21c488d86058c8a11aa193c4b30926524c0a88477064e22f424e84e109da3cb483486f5245e1a4438b88670f12215c44e8da7010a18146a6522f97aa299c5f4506990b631949ff9370864f12cc0a883268153012c054432788ee524c1938c690dea11dc33b8bed110e204438b87b31bbe09ac42c932f0d3219146d5808509720bec525c4f714950c9e33b83270df24b9c377888710221c5c3d99069010a12ec25c84f727ba09ac42c932f05f61a6491753dd8dde2174438871108ae19142358d7ea0d31bbc6d2826b20d24cba973c6770dde21744388be70df21c4432a8af0a45f1914525c3390d950c9e3778677170e314463180850ba62164443872f0d321a6c408883f18ca12e497384f7188a1994365863d08de0c9c07583508967124c9e984b3296e054424993d309661bcca498477149622f424e84e109da3cb42ae8abd15ca299e34793709497054424993d30966299c23b8a4b14a211dc55e82e715c1292e9e9922f14954f6613592fd86aa0dc2917d22f05ce52f2917c6f329a21cbc41f87170f8e2ae413589190a5649da525d3d30a96292a533c6f3292611dc52d8a3f14ce1a3c91788bd093a13842768f2d26e22992917ca6708ee296c53182e7881e1a3c37988870e5e4a34408883f09760b9c70a44b389260544259941b0aba371c6058697245d3f2620092fc9cd73f2438b44b38926524c0a884b31cd622f424e84e109da3cb437984770aba4f64347886710ae48bc9edc89d18114f665f08dc5279b1a449b8c86710ae2272917c0851d4e06549e84f2d8cc2530c31e86cb273e42ea735c4b3092605442ae8e6b0cee1bcc38b878902424f440ca8ea7010a501c6a24e6b8de619dc38b8789024234769e8946d1785246613583768cef1a3433b44b38de6124c0a8855d10b61c5c3c48c5d172231049e88085096522f6014801d117922762ec869b0ce5216e348868f170918169e884b3832a476a249c15108ee0ae468e889d0c0a124c2ce8f2d04a612cc56342539a3a4f6c9ef907d04a512ce38a8a4915662b0c13591d910aa216c41f87b324ee12cc17c44938b321812129d3dd035e078406380c5092641842c481e32106094c371813f02f22462302c1511a3a22743028e6b1e5a50ac15c847727e21bd49ef8ac30cee352c9ee81af03c21c5c06382110fce0fa41e390829e5b054468e889d27b64f7c15c949308ee31446338a5d18c64f740d781e10ba6476427081e310aa31a409f8181107e4b9c2368c449cd718140a88d1d113a0ae491786f51e5a1bd483e82b9292611dc735529584d6021417c522f88ee054415c8d1d113a18149fb4f2d97d636a46ee881d04d63cb2735d3f11b4a2f9c33b8085104a486438b88871bb61a643d988110c7a0be425d866504ca4a526dfd22f0e2d2f7e9468c80903b207434a869317bd207660186971b7d19de348868f17b518160a88d1d113a4f7c83e82b9292611dc302855d0de619dc5738c0b1b8e381c0d781e30d2e103c2c48113110e144440e4677a9b64a3490a867715c2173c2ec8699035e381432186e30b1118160a88d1d113a0ae423b855d1cd635146b68c411ad22f0c34785d3081e476413592350c0939ae0a8855d1a3a4f6c0e181410de6227415c8477281639ac6058dc726e2381a735c22108ee0ae4379928d0242070c9ef93cd20fa4f649b38e6b180a02146e053d988ee1bcc94694930b121b8c3738401286212742768642a6e309ac34b8f2d810a39d681682f89a3b009401393d8921b02144438811097522769ed889d005222f62019370913b1274a1c906082a33cb4244848d113a530438a8d1d27a206d40d785990b3a2b2456388bd0df239d4486914906d22b0c1828309077a174c12c84bf02a240cc32286ca9a3b3cb4244889d1a3a53d42ce94eaa9eb166444e54f38caa28c2a78c04b01453cb6796889d29db1664a7654ef9592168c6d554ed8b3a48ae2cd8ab29cf70884876489da45650ac73d8f2d24562274a75cac929cb154455f489d9cf6) (ReplayFast.packedGroup 6 0x1b5c1b842e788ee0b9c2cc84ba8b5f16bc81b42e78b3215745ff922b05ce36f225dc67707d71bcca32401f87d6047c9f384bb0aba1bcc08f84770b32005c00f809f25aa0c2c19c8259104a1a34a3292718d1a358c5b8932f1102191432b885127ee141c6ca48259ad237f493891eb042220a4924907f278512ee1d484770b321574a6d82df0de62094a3284bb1b79499e283933487d70fac7ce4eb3844251c25c6c19507810fae2d081c3171a005c379811f20da11dc2ae83eb117a128c05d80c50a0613b479682331d661a44440908d10a222748f58e009d6730245ff8eb317850fae2ae85a103862e3400b83eb023e11dc09085a10de648ac346928d0e5e220444382b920fe42343c3926704d60dd41a983c3032a475c0e682211ac5499e8f58bfea4571bcc6028dfd0d2251927acc26b265d31661b183c3278e06ea5efc691177d2e3608f849f0942031c0148027171a0b5c06280c703863d425c6c11f0942009c014849f018a031c1f581c300463d4415c855d0b4211dc5c6946b299a1a3c2ad8d78971b16849f888258de637049528dfc87d716840e1811f07d6209400b85a10de611dc5c68881211a47ac63d48258386127c250802709da138406280c70b421bcc836847724564b9424f84ed09c241b423b8881104a214462c48258942009c24f80c5018e11dc7a882b917be2094a628c82989306542d7c35307850fae2d081c30de6047c83684771eb21a342e993d1002e4a3442c872f11021a6441f908d0b5e499c37c8c4907d647ac61c43eb8b421bcc44387871102423442e87e107d64f7a624c6f306a61b94374885f0c7214543328c4887d70ae42d083c3077a06541e383eaa7bf47ac5c452678b421a34379888110a2423493353d1838611dc24f84a1018e031401392e5a5ca0ae47a852e58b424fc27a8c1bb1ea13d662d081c30de6047c836847725ca005c5c68881211a21447ac88bd0946140c2768f2d24cf22748f58c769eb3168463a851524ce15d25c6c1c320da1a440a88b81171222f425180bb018a140c2768f2d171a08cc11085a91eb14b9637984a127a222f463a92e518ad4f4623b906d0386127c06380c509c213b42508027245606ec2d084a1004e00a424f84ed09c2031406386f3004641b423b888110a231649e88f2d299a4f7c1f083c1057215844128c4ca7bf11dc1b183c30572531a9e8c6f318ea4b9628a903d24cf16c46364c5998ae22747968c58a45706ec379868f29ae31547968c59284a0ae47a8cf51078147b634c86ca8e9b1bd496544bb881e167c379885910ce4a3434f8841101e385425d84b704de499c069874c85cf167c173515b8b561c72886c26516bd37fe422886e9bb708448f64aa58e12456a3d5c5d10df64432193c3550e121b7a0a8c68d0d222e2a08fc3272982054408f87ab1bb648ac9758aa50aca2b226edc11f270e047ca15847702a2047c3d5832727a24ecc34894c1091253ac0d793d30b120ae483e85110dc61b9c37583bf078e0cbc16b801b0042292406492e507b207840ef84bf022637fc3f0887111260f9c19c93df0d321a6c36586451bb6446c82d86431bc14f7e38f94230df233226ffc7bf10a652bc1b94ddb878e1bd432286651bb633246ff8de09bb70f7488d869b10e2376c42991d8a7a3319c52e8c63035e4f4c2c48c5f05721bac8ec83bf10ae0f1ca1349838bb21a6ca2447ab864e1eac08f8151298248ac4c18d5120d315946994983864e1eac08f8151298248ac83486f527a2260c6f186910b3a088438b87e722562d824c1c151064e530491593d11306054419394c124561a4423b86f527be502c44e860b0bb65182a05c6f510ae167443353f78dea1c5c3f387c706e21b6c1a992150ce60ae434c83bd0d964fb61e38812a7bf1be4322871110e24f762ce885ca7a32fb48a8c565178d41a619387ab023e0544a60922b22a134761348af08f5711dc0a88327023e1eac834859d2766354423b89970dea1a4438b87b328b209ac99786450ca6195469986910dea141c5ad826b10b21a6468e86caa0d311dc0a88327023e30d43d5d44f0b3a1eaa4bed2bd06ed1eaea1586f52766070c34887ab10ce21044be8ddf04d64cbc93b864508ae3614283906892fb50f437a86910e5e21cc37c87110c8a219c42b889d1102409c38b87e7087e141c11083e907da44ac1e783d106720d04365869910b24cf44be865b0b5a21343aa53b397da48be2a88be2823f0544193811f25d65304915922f0aba2ac42a48ad2a5d706bc2c486e70dd641d4307522b8cce48ac3058611035e1ba483a52e78ab634e2917c11f02a20c9ca6081c327f248ae28386670992182c87386e9283e017c46450698992439c23a4ea78dd2182a464c6670992182c30886e70dc2012c125411f8aba047c37981511192381c57381af0b1237dc60586eb0e0616ac34a85991d4d3476264833901020bea464c55d023e0c9c0a8847720d23474464514ba22231ca464ca6914a209ac34686f3091211dc4648599251a216438b8867265e0ae434c87c7108219149e892fd24ee06d453e840d06c62ac41de850707ae1b2c8a584c8a0d31bcc57081af0b1237c460286eb0e0616ac2cc86911d4f0efc1e390f69a3b4f4c15c859927e1292604a81e127da078a08fc32702a2047c524855d024216843798e07181609ac34a8e6a9493))) (q (ReplayFast.packedGroup 6 0x174c34686f922c246662c88a349abf005c4d6950128da4664a5e952b0dde11dc6af8d5d17be16a444090f5211a0f1c9f192d7032a1b64845d4c70781357e23b94c5289a1bbc6af86f92115357e5de93cd1abd52f654c8a9b0b52531454e85af145622543279412a33354044d68017233252f4a95d4ad27af4f5c99a54bdaa0226b48cc946d002e54aca5e551f8aa215946c454bd8dde41b423b852f0dd6146c25185032a3e21c4439885d297a1a445fc552b823e132429786e70dd6183ca929074a11714bc28886e70dd6182c1e18645032a422c3885199802e008c83684772a56528ca5693d723322b542d4951f10de21cc81394bd27c20d8c53c552baa264c3aa90c591153151b600b952128da549e99a84e12246128aa36c71508ee164456a94c528da2b5aa90d5272a4154a62f3870d2a45549e2c8871520da11dca93907d289a14bc37186e70a36128c6f284ed0b56190ca0f8df8a89b22f4a26942eaa4f14bc375851b0786128c28184c92a4b076429b55238526190aa90d5130b222b52a63c2b9242926b600b89ad2a0211dc377859d0d1a21744498887105a174c90a82b90386531c29793f388ee1444a3f92d7078e4fcaa63c4770dde1a3438b87e70ba6485415c81c321320f1ca3f8b8d298d51fe375851b0a3a51fc1e25519818a06ea4d6d501002e26b4a8ac4a1224710042974c498442448a4d6d06d002e11dca8a859d295a4f5ca8c951f10e221ec4138c49135a144496b8d5caa3f446c32285510aca11ac6c4551da7623d42624c7bf0f02132429a808102260dcc62481d0aa371ba41de5519a7ae528c0e18023233313248cc830504e652a2a8ac1c30b3a41b423b95132a2a545e3488bf18aa22fc2a8ad5150a0e3532a8ac6ef110e20b42b28d91203a3622a89c11f117a132425180c701760314a1780a100323d42a88c72f2a1f41fc00f8374aa1b195458a550ba0b618f2a84c59d15c1531e34694c692fb25f493b4bdf8d1a2f7aa83c59d14d154161b183d70779540e2ce859b1579531e37a94c6aa0326a400b54ff879a17242df83e91d524292a7ec59b0b3a2ae2a7dc113243553e62cd859d152553de11092d0a9eb217411083cd24d153ce2cd859d14b5535e2a88c36a9a31464a66c04d0a69531e4438787280e007e0898530802f007c00b8de3003e005c4cb54bd8b5220a444a93e3297342c4903c195240d52de37a8dbea95f0f3481f5497867e40fa6eacdd50b2a369aa1cc69b113a431c943542fa8720b5a9fec69127f9330e2c88cc2a83b16445f254198dea21729fec5a9283d4d6e2c8859d15814afe81f885d067221c49fe86ca92d7164495f47358e6a1c4208fc4e10946100c9ad4017823e007ca0c896b283a11dca62942f1bb237842c885a9002e507c3488beca85f007c08f8477285e164438a8dd528db16fca0f542f8dea007c08f8477002e51b4348888110a22274a17546d97d22f942d485af1126209c80e8be2a83b41b423b849f0942138427684031e5a183c30582590c8a50746ec8dab1bc216a4a12c68f283d507637a911b10e21efc41383710dba5074347888b2849507696b8da2a7830f841de4d7d8df21a3432393c1113925ae00f9419023e5074346896b0dea11dc6be8dd90b22221c4169461a03a37426becd7d08ee1644a30546b879a45faa32c0c7018a121c01583e106d60ef2a30c5d30d1a1bd490a82b90dea221c41685a927c643d4a1ac19528630f1c1e04d7d8ba61a3437c94350b3a2b04a1885071afa194c819826916b150c637c85d30d1a50c2a24c68d20624ba2a18d33517ca09aca189032a86b1be437a872f10e61c44a18c65516b150be2a88dcca83b007ca1a44b3867212ca4b5d06d08ee127c25080c7018a1384276840108064e1c4b5941ca84f145c6e8496b8d1a1bd44b58dd90b521644a0f88811bc2409ca4b93e1199125ae346802912d6525c1f0942524e21b941de82b90b224fc2a12cda30b3635342b28d7c92d71a3437a896b284a369c2cd8d4d28c1509634686fb0c8e1c44438859110b925ae6d18dd50b3625aaa0ecdd31bbe36942c8868f1a9a15946bf5419823e007c630859120da11dc2d49419284a005c45e8b8709461a4428184ed283950968368477093e314427084ed0d1e5076796941f18c9506600f811f18c216a463486f90b224ffc23b8c630d1a43dc9469419110e0f1c15c8363105a50741e2541f913a431c2d7541b8d2a2172a05cdf7203a380a9fbc5131bd52bb6135826915d94f7e2c9859f1b6d4f4682f92e8a32f465c65c52e58b26167c62a47ff90621ffa938c2970c853e7634a903889771f1c25d401f803e3e721f5c83f0fc5007e08f801f07d641b445e84a309da12842818f2d0b3211dc379855d24e21bcc8f585a9105a22642d78c09254b1a44443527197fe4f34700522b832a0ae41e15197878e492a38ccb89279a31da1f5c01f0aba1bcc08f802320da11dc2cc8017093e128427084ed0052009c79694cd07d614548f585a9105a22642d7903d1b8916be34d87010e390fae7008dbd1b2a1a6c20484fb2005005e00b811f1d390b9e1339032803f007c08f847705ce0fac8cb85150b261bcc2ae922b0d1a174c42c93f111020ae4846857523ae1c640ca85aea32f11dc2cc86f30aba2ffc915826b24e10fae2cc919702a20faa8cbc55d18f520960ca91968977) (q (ReplayFast.packedGroup 6 0x11f4a0f54ad8b22519637c86f52959092e26084c70d86182c30886e70dd2519483a411f8dea092c08f94ada95a1cba125c4c10a0e25941254f319e621c7aa80c26506e14ee62d893b8a95b21cca51458582261612a55c67524a70d8c92954a38e22191491e548d8c7e18ec27884348497130412586c31d4d092e26084c70d86026c30586110dce1b8483a81ab049550c601184eb266e16e4841c0c3041a420a36cc5911102423443388570b524f8c96b81950db21b5433c90f7057250c2a2fd48d0a691ebea2f87aea9331f0497e54958242501a95cc6f50e5e219c83f87b106ea0be404092b8a89b099497e540b90ba4f5e3f083eca79b16642c88dd6a01b045c1bb4f9d85d60dda6afd11b206621c436d932c9a9b1b5c1a54c7f9ffe401c2238e6498e309ac6df494f8b5243da011c0232a02357a08fc59b0b2236ea011d5010e32005c23b811f129e31e463f947d18e22e3ca5194ad00461c649eb8b8e98e3164434a8881211a4074638494f802e54044a794a3004640344a7c11f0e32005ca80894e95b316742c88ad8929f14bc37a84770a36128c281894f1c06302ca058e070b223e724a7d06d129e1544a388def17ea1a546a6494f8b2237a208fd501023e005c9e694a3266a008e2978023129e0b1c81153cd823e1324a89944d279a0da4a96548b8dea480aa03c59d280d51fea4c94718aa215946c653fd8d2a54ca9f9c26b2a214fae2d49494a7b7166c2c88db6a51b0f348884219822e0864a384e9d828e3b62464cbff27b2336238cd5010e32357a42cc5910b3636f238cc7192a02216463d8017004641b423b85a91192528ca5693f3013e3a7496a830b27d61afc36294a9048a507c31e8c8291931c6442c950118f616a42c8801708ee2e44348941f19062324946851125ae20b444394c528f94a366208c7b0b521644a45947d10ba224c9f08c1b06c65454a3f48c998f6164423b951328fa2204846901d18e5216642c88c9201b4cd4a5980169193216400b86f50e325404011906d08ee4f6c37186e70dd6146c25180c7018a140c27694c720462324346900d07c20ef415c907d251a190ca988591277b33641e68d62a01b1a3428d84a309da031428e86eb0dc6144483684772a4640341e39531277a48ac9f8500d877a41f41cf815b11bf04cc29b48c9aa02005c28d84a309da140c28e86eb0a221c6483688c9298a548ca5548c9aa021c6446f802320da11dc9fe944d11920ef41e183c7032a4ef43488bff18122fdc8068bd2a77b22049de952e91bf11dc38a9483298a513446f9530a7b71bd423b93db291652ac346952710ba1cbc4408893211a54d46be950f04d62f0c5d195378b524f82a9accd917fe54ce13594b6aa4f164466c8bff1ac60d54382826b079a543c3f1889525a2170439054ab9bfa35a4602948319be16a434887052a4d522e08f93cd06d252aa9edc6f508ee0d8ca3f94b30052128c06394ab2a2a4ff434695330e5e219c44093f110ae423415c93db077a0f0c13583c7032a543ca45952eaa671a3423b85350992076484183c72a631644a97d4391c014ff66fe8c0527fa3812a8ac70d0bce1bb2a55d44d0a6a13240ec83c2a90716446fe4859802e1c64a808859135a11dc9f882b927e551b6135826915f94f0602480e501412166a80801728da21624d6c5910b3a2b6a42cc6f50e32540423b95131bfa30142c886911102423480e8df08e33005ca8095152a0252ac01280290946031c06285030e320b1c99a8f508e335404a5580290946140c00b8859135a54c4a97847706d21a3401484a309da031406386ef20da1324a4185110dc61b9c9e0871920724b5aa41c36908ee14d40ec9483078554bea9880290946031c37784770df254bc0a88c750b52220487b908d078e4f8c0ca9082aa6300a425185030e2a00a425184ed018a031c1b4906d099214bc37186e72a6654c49e0c6432a4641f49e0553388ee50e41e3853703b2420aa91c6e70dc6548aa98c59118ed54be01484a30a060da4a2684c92a5b54941e154ab802e5404a55952c98b30d8c62c8103078554b600b9501004626b4a5994c72951549e1e690f6a8ff008c1b194b320e651fc81194c781361322a3fc4c928cb076429a5073878641cc1df53cd8046047c45e944d279a13242518363013651929e6c11f117a513426484a30786026c0d59060935b005c42c950108ee544c0a892bf279a4fc415c94c7135a146ca3f84a3293f031ca4f54c788ee005c42c9501257e544c0a893cd27e20ae4297851d18b14f3637792bf1102423463a901d18d94afe2c8859d14c12166a8088591abd45862c8859b1a7d35f636e92d69abf128420089ad8a5e005a42ccd5f002e54044d693cd22c221646be4b338ca62cca6bed06d08ee35f44348507257e199423552bf8aa2355a42cc68d0dde11dc42c93f10d320ae429786ef0dd6146c1de84a3078e140c37c92bea2c3549c2c8868d0ba61be48b0906d08ee531c29786e30dce146c25184ed0c721914819952b84d62bd2a63cd7d0df2174c3468bfb04d640cc32286531b26141c23553cd802e4f34a36d4ad27e714bc4a7c6eb0a3a51fc4a783c2a79b1a3400b86ef08ee4f349f8872f11020ae4813908d28da2a6452193f325ae09aca5ec6dd2a1d51b634686ef08ee4fc415c88590d32005ca5986f9257e0f1ca3f852ea79b) (ReplayFast.packedGroup 6 0x1c8ca91869b254237d2841c1af18d6420c38c858aab3b1eb43f0559b8d2a1a3460555978b3216a46c09119214955b62d48a1aa22f088c876413f9bc6174cac786f1027e376436c95811ba104fe6348d511bc6174c4c68bed2b1e06bc88b859b1b56565c66483632a7a04fc1df83c320e655b41e383d9057241f412a8a4924de12242c693d50dc6169482b84ef0e46190caccc69b1bc1565e13586f127b20d54382957b0f7a1b7c2d285112401445e5f6826b1bc6563c378885d11023d64a5b889310a219146648363078641cc92b82b920fa09546f095750e1a445aacac33f16ed564e64293d919c5232634a86f118f64174464542fa11a50ba660c655162d31c606f8317218525f63788be3198231c46e445278a4e14a44be5591a4ee14ac1bb558f8d2a1a345f5532186aa4c82ac6c7030a2e16c493a8720ab1711f480d553d804a54f2ac4c09b03c9561e0d7848d2ada54e2638c59118e154ae134952aab0b0d54385885ea4b306540ef50c7a4b20574012836b20e51c8eaba90c70e45560e135833f05e956062c88881211a21744498703222244bc2b883c7032a0d4c1df557f8b5216441de83c3078e065487b92518daa40aa5c6c5a90de621745c6889324a12e362d4859110ba2204449908d10a21c8c6c08675078e2e32abed06722214ae613592b899871664661541d8b3250728b3c5a922cd55ee9f09579a12a4bf2abbc5a90b562842a89c5a92a2555d62e98674aae71bd487b86d721211ebe13587af05f1005e00b858a84a706bc129858aaa5f06bca979200aae31ecc421556f891a54e2ab6c1310136078aab5c5990b22374aab4c5990b223182959d2fd257a4acaab3c26b06970d2c95952a790ce174c9535565a49a0dcaab1c2890c4104fe09f9072aac313b47e484a2a113140484452cb84d64b2a955c1af255520760d7824a8cef19dc40e555f87fe10f2997c6f1265d3856379905f1c29473e2a191ceaabb0314287555b89d6127a975d0c90ff148ee8468576a21b0e0c1de4e55923e1632635c3c324760efa453c7011b1504fe00d8025027d0b362cd859918a1047e45382cd023d261642e88930e39240e42e88930e450b360d792eb059a1bac2c688bd10b713ac24e42cd859a0f0a08fc90310b631ec08f8c610a9631aa42dc11f1206216c63488a718ba4ffc28a8c851caa40f242dc8a71206047c9ff885b130a1574a938c509207229c8868903023e37642a38deaa8c30d548484903823e498ca3089030dea151ca568887105a2e3c6da555798160d8c1df83c70e421b5c1b8826516f5518608f92630dea52b4443882d1bc636ac23e9460a21b44342ae811f0aa23722886c8a70aba555c08f8c5b24c6556caae86f517d6331c1aa872f20fe44341b8555baaae047c62d92632ab6557623e86f50db1556e1b186f50df216a444390f7105a0f1c1df8195225e373aaabc11f0dea498caab555984460fb2aabcc5b1102409c6d485a90b5e53146d352638b32498a62dcc5b0d2e1a3c5f54c5b9b521a445ea4b8f88fa47aa42dc85b18b62e3aa17c51520550b3683982cd285d55560ef81e301c60292931c59b0b22368a898c5db24c5360628a91308c9b3604326864f168536066c0865916b9554e2f08276aaa30da41de554f8ab632caa09c3550dfe0df23f1c3e928261f8a09fc13f049550f619f83e6914f229c97581af210616ec9fcc4e5091213029e4d3f9287a4f22aa6d5390779552e0108257059a0322aa4d3f913ee283c2a98dd0aa8f16446ec4969a67225842a88968914f047c2d988a7002e4592453c5b3114d54fe0ad8394914f047c00b84c70982026c361860b0c221ba42f085df20ea54fc0ec81d700b2016c0c588a698f316a463c549ba93615942a78c72a937313c977c551188d403e29b8133122a31cc2a989d69cab169c639411faa62047a48fc4eb0b7524762d585a918d524562b489098aa22752125d535077e07fc0ef411f8b66047ca62824b1caa199c30586e70bc2177c29a84a1025e04dc0159061017e2454484891f123a1ad42d4869b08fa403a72ad4c5023e237c29785370dce146c30584390d6e4bbc1d3949b13ee395262dc69718b5092e011824aaa8b54e41df5543939e154c5fb55419436154c6f549f78ad215442b289f6aa7f54e4015953d835641caa9dcbff225e2fdaa9cc36906d600aa848c6f5212154d60ef81e301c608d265cc59b0b2232e2a50d4a1098d047e08f95318a324efc0d7952f8b1a13ac84185baaa5b1f1c2cd8716aa4f11f436c54ab9b2a153c6f55431a7ea15da92bc5d90d36495c943411fa862047ca55824b295b52b4347869117c152b660586971b8d52aea56811f28621bd4a62824b1c0221645ff8e030bb21a6c85b8867078e4ef442b94aaa95b047ca1894ac971b0ae45c654ad8b52164437a94c50496220481394ad0db216bc23e8dc4a95b164437a8881211a409c38b87c70b5238246b6870127c243dc67183c706c60efc0ca91970aed047ea18811ea9473f747e784af1d25047e125811f295a1a3c34894a317b152b6a518bfd0d2e36eaa51c5a90df2528c438886f0f7e209c8138721078e465c8158195077e5196375852ea32f144436e945e823f092ca6286f9023e52b48cb9464aa2716ac6a951978df2166c8b08db90bb21a6ca51887110de214c81386750e3e508c15c9196aa23))))) (q (q (q (ReplayFast.packedGroup 6 0x1312ad2c6eb072d479e37a91e6ab470f2c1e68c8ea5cf15746465069a5ce157483455a18e023382acfc3cb0759564e7c0931f1c85564667483d31939563e1e683cb192d553eaa78cc8ab0f1f3444a5581820a041c37649878df2261aabfc0bb018a08d2a04c22b281154ee0ff83de927754ec7c082ab1c85228e4519339129a24ec4aed10f07962572a93c5dd2a4d55e6abc9422aae3193c88d556f851241e2973d2e71aa1556e2128fd4a15f42bc88755578b2a529aaa5c05b017a0f7c1ca553f8a421622a9ec3a72a7d45fe1e4917eaa770aa41598e3aaa670f34acb547ba8f64cf2a98c5dd059654be34295278d6e182a2a6c54d1aa1545ea8b854b2a2e158c4f75523a4024f5428f849caa2f351c2ac89ec8a9b356c2a689f0a2971bfc8a549c7938e152c2b189c8938f2f8c2ac89c6a2a345442b0854b179152f628a859318cd52e65f68bf70a9a273a9a7d34f06e13dbe37591fb035e3dbaa34d55b0e31509e1358d5ea5970ae4965540d835e16329f9c6e30a5d4f3650d8595140d4d563808df4a59711dc33c52b9817202dc1f05275981209ac6414f6f8dd655bc2c64f659eca3ddc3388f6e8ce7174c339523b88fa36d2863c33f26a9403e19483e09d3b1c3431d4d1d879a0f9a09fc40f027d332e1358d1c998f1f1ca064c67a4762202524d57105f5261e381870519a525f6754871e92d71c0c2d8851724ea1c724a7c94f0b2616546d5494f9bb2167c6de413f881a35e208fc515284d005e00b811f027e381c2a88dee8db315444b5413f827e005c08f9517129e54c409f86ef002e047c2a88de50db2549c23b8daf0aca45946c4496b8ad2284a4a7c13f002e047c391c55d28b11c2e2a88de4827f005c08f8c0519021bd43488d69027e0d8c66f8705079a1c8c6fe9483129d04fe00b811f180a320437a8691027e54c46fe94830b524ae46f84017802e1bac297870b002e0d8c375813f0ad215745068c672b1e331c4c38beb2a664f342cd81af0b1a561c6d448c98a2e2bca385c70b002e0d8ca34896b0b6629244be85911192332a4beca4912d61c2c346801706a61bac4be94bc9493403c4b5497d8de24fca4b5d4690e16005c1b1896b149216444be4a4992d61c2c00b83530b921a3437892ca92d73724385ca490ba61a3400b83630de23a745d18bf70e161c8c4b58bfe9d3b292409f868d002e0d8c1b483530dd61bc408f826b2a1e1cbc2c894691bd633648fd827f0a6a04cc50d90c707463a72a34c723002d292600b86eb149254bc63d4d4d9a9a18029c8c5e527214ae628b8887294e20b41e394690aed37a634686f104d61cbc83f883f2b212fd60d783be942316c483a40179422005c2c88de90aa252e42d48bf50df21bc434a92b8a97328446f480170b2216a4a5c94bd8ad215442e488df139152e637c868d0de24ae613590f70e5e221c1e3907f105a0efc952c371032a4a8636e85769eb31a547ac52918a2a41d6438886f104e409ca5c857685cf174c34682e69bd3403c6e48a1096b316645ac4dc98aa24f9c62f4017802e54c450888df1095005e50880170aa215746e44017942206bc1df83c7002e17262a8855d17c5005e00b85990aa217242df92911a8d005e34a81af0df21bc487b85a5002d332e83a8695199637a42e98565229632e4656871922c9452e13586f12642420e288852e92fb25f45f2854b17dd25f634a8ccb0b3215444be50758aa22fba665c5512a66332a7acc6f104d61cbc5c6d07f003e0dda508ca110b2215bc09f959b0de229243978881211a16a4abf82b9171a0654a9d902b04d61444a5e4b8d8de2217444983bf078e529c3908bf70dae4ae2524c5912b361bc46428b9118e6174c95285a70a2e20b4ac08574942304fc5088537035e04ccaa04a11827e566c37883bf078654c41e382b918f62ffc7018deb2222174c2d58703112643dc3d6885310b24f1433c808108ee131a464c6fd0dfe332a425c5510ad22842209d27708fa20ec846857885cf1954173413f823e04fc6ef86f31c0e3014348859908262174449836319be35a439193e10cdf16a46fe4413827e047c6ef86f31c0e3014348859910ba224c2098dfd0db22e3433795811be1104e0d783bf078e094e8888df0827f566c3788253027e302c5ff85d30db256045fb413f84a604fc2cc959b0de21c5c3e3841306a60d8cac9859911921bc4440908d1b02065428a85d3206e1b645c687050ce24ae460d4413ab361bc409f85991102423438b87c710ba224c1298413190a380c9ec85a91b02338c0ca9556882704fcacd825320ea1bc42cc888110a22174449925710ce210484687170f66070c52481951b0231ec6b1826b1eb249dc206841310960ae41de83c7222237aa425c26b2b064f1417a865d01a2022487c884a949304fc129959b149141d62cc86f12a4e38541358c7a94931bc42cc83c30572217444983bf078e44446f585a921ee1b5c95c914a84a704fc2cc959b0de206bc39183bf04a60f1c42e889322222fda391c6eb2a5d094e378959b027e166438b87b3035e0f0c15c8253190a35b4ac18b7a84a706bc1e1907300360efc1e3959b0de204fc2cc872f10361c8c12995550b4a044c2a38db5081e43dc36a852c8e47566ca9e81af077e0f0c15c90730036008412a907d078e41d43788a4921060f64aa584890b1a4f542d2905709de) (q (ReplayFast.packedGroup 6 0x1b363668d3f0b3e3522a6fc0b70456585a972c3cb21ed24a637486e1073123563bb873c91471be49aa452d8a2a14b2326c20d07bd18fe386863e86f7575caa740bfa98a0dec32693c912522354972827304ea228c05f94a89253237c1d348a386f6193446a92e504b2537c49488a30bba0ae4a9754df8c9a0dec46a92e504e64f2413a94a8a9670f243e048d5a792235491e54758bc209cc3064929a8ea4ce4add95b5125123569e4864d06f61b14184830d25320b1c13a88df074e52cc1b188d50a5d52ce322864d2a6224a41bd864d27921b14184830d04ea0b1ca545479820e078aa2bc1fb03814b661b381c092cb140c96c49638bc2183a494d3391252258c4b25439805606acaa252e586160c34307834d0bc2177416e529386160c341a682dc8c9b53143265263879651e4887506985760bd2642d2e518c2165462846cd8b26165469d464d8d9a4a4c1bd864d28ea4f2426384c90a6e14bca5981370dce408c307860b048e1ae4342464dabee1932366c6cd18b726a49e4464da0d23b04326911b10e221ec3e987e72c22572a366d29318b61b3429b813313ee321262dc5dd2bc6183a366d06924c6316c36694dea5270dec00b85dd28ae0deca1c81af252550e600b85dd03c6183c83b8860a527005c2ee860f2bfe013490cc53727913216a5694df24324a4c1e596212bbe31ec6418c5d28723212b10cb5516f22dec5b8943988fa50e2949cd251a16165494952199ada31046b58cf51a8a358c15d86f50d3611f42ca9218ac3f0d5cb075611a9020d5caf596112c1d587615c81950761577e13295deabf30b841f355e78b22166c68255e18d4e1a12366d4ad10b21b34949cd31166230bc6858d250dea099423e961c98f31b5c39046cd87964a4c3f087df10ba409c36686f50e3e31e4390529387965784a1e86f506ae4a4aaf1d5bf2bce578c12395f8abe307fcae28234ab870ae4af854dfab86537ab0ed61d0d222204397885120fe22748878d2eac3b2dec69883cb2bbd537e5d98bc317222bf46048c0b07961c042ec869b0e3e224c44a889b0f7e211c3f3910f29be1882949cb3116f60f2c949561b879650f2b0cc5990b3636aab08c19502265842a48d49105a93f467dd8fcf0e363f42982d3050d95585e0e081e0ac2b16e499b9613841a0efab08c21103b92e4e1e683cb1725583e1e583aeac1b166459b560b8b322ee2b04d1bf0b15581e0c283a6ac0b16642cd8d3aac071b24262553f835a54fa1a8c0c706a1580619282d498b71bbc3268c5aaabb02dcaae494d8406056a494c94d28ea4ce41ee83cd1251433e06190ceabff44e4af3435181760d428c1c03b230557f612382da82b3080c0848158a3a300948e8523b9bd648ec6fb55fb8942177c3074c5b8aba316c05a55f9818e0b52afac0f70295579e2ee86850d121aa4af1c8bd0935519619782dca27719c415f49698802126a46ac6e32046016c1cd437b86f64f24af3809911aa09cc297896920450dee9e488d528ca0dea46ad2f70c1e184437385df0bc214d40998137025e1b141d3802b00ba235261fc5dd2a5d0dee9e4837b04e6012cafb947529510dee89d804b04ee178430586b70d0a4f24025827713521784305825906f60f1cae280a52bee1914a629355187e57d42d487210d86224c44d84c10f7e209c3f384772bc2465caf1437babee012c13b89a9048a009412c85b325ee14bc29b86e303b604cc1d386c5072e05741bd88690b5257d2afbc537026627daaf1d5e1221e578aafacc7b17fe3494ade8e02abaf1594aeb55f3867e2dc23e0c7c106e1568639090a52b41258e34d8962abcf579c00b55f18d321a129ffc6f527fd4d563819354abdf0ccc14c55ed866e1ad261fcc3f1786358c6208d6d1ad6164437a90b6987f446c61f83dca42f1c1490b55b78b5256daaf3c5dd0c1e579c30555eb87960fa2af4c82b0f620bcaaf3d13b2bcb1adc3425095a12a443aaf1d2d71a4957865c8943d1619577ea1e95dda49a443aadfc5dd24121a2412395beabb7123426055d98d8613029fbc5a91941418629081ad20c2216c2c650618b0e162424e81ad20c133ce08f93f71bb129fe97e8a7f242d30fe4388c3f0f7e443c6794c7998f216a434d8c7691ab4ce498f88d4abaf32a42ae8cb2abab069c1ec822902aa083aae9cb4b0ab62d82ae8cb4b09f62d52adec2bb12b956e6386954b0dd9563eac795b899130f2c64455938b56347a588c03100c91e5eade879716214c7eac98e31263e3d72ae7c2652b9b0cfc17942b584ca0ad2ae5c55d0aca33daae4c265221d571e6a883cb1a29042e1cd810b0dd9571605c80b707bd570e5e98c090ca22bf2adfc6890d560b52aa5c3652b7d02fe02e80bf2a9557065e9855b17d956c61058190ab2756c4ac955bf86ce00aa7c1c4e50a1d39167228f83056638fa722c2a905563912adec3cd07a62c8aaddd33911a90cd619a829893eb15742b489f49f633e447288fb11dce00147a355b999ea0f4c65355b78b5637aaadac64f12c553662d995af0b7533ce679869b19e130fea6c8c3eab6734c434d8d2e86f73b9c7c88fb11ca23f0c1bd8f46ab630ab41508e3aab5f06a411481deaa2f1afc182454daa2e1532ad6ce531f660a9c7c94c918e3e324438e55aba04600ac09785308c9b157432655a98b4a51ea648d423079616a464855a7813e) (ReplayFast.packedGroup 6 0x39ee2ce8e7aaacb0d5cab24f5b85560acc1588f5aad83443c3df87e122515afe28b8576ad7b1674a05c2212815069686a81a4a7571b949d556bb87a643dab5cc65504d250cea19911a86db00a4013836cad6f144429a56b58d1e168c42e4a858b3a16645425535804e147c2c695350b0d2a562ce8a94ad670bfc19483c3040a0322b58c59915915abe38a92a38caa4a8ab56c59d0b322b0ab55c5910b3a2a22a90c59d2a415aa6b5382c72a995a9e01581b72a895a9624684c6ad47177401382cb06d647a48c583c309da06dc24d56a185964e14b4fc30b01ca028ab4ec5e104e6183a4bec3cb12fa57aa08ac35b022a0dca0c5c3cb031657aa974c40f25d15a6e19b8684ad2f5a5c63456998b4a48120c7d15f031d5a5e2078c5cad2b20f4b49d32d0db6180a82ac58320a95a463498d4cad1f03dc0a6568d8db60dc2b45c7ff08591d463a888c0ad1343e49b25687812e0c32b42c7f70fd55a0e87c8088ad0307dcafa567f8ba24aa2b3ec0ef061957fe06c95feacf7008c2c353d18d1a4f42b3cc6ff23e959de4eb826b1439046e564811b14d159d62b18a12915b00fc45656738e1a0e7ab38c269215d558e3849562acdf4fa424e54e185725382b36c5a12121599e2e9937cac6f10042bf84a282170e5c1cd82090216056a9cac58d272a161ab09c2c707854a8e1348d4ca50313cc9404f8589224f527b4c3d30dfe39063278e412546446a7b1c2072c25390614496369c6f3d8c7208e369ec73d8c15382a31ed13d8e7b182ad1f090086010801b2a99509e37c8695284d4cf62d4933caa9f010caa7565987a60d741d652af8a2e4abaaf0c5e32bc1595eb3396572cb148c625f8049246159ae08181070b1159a635391caaccf072cb2c55a59f7a18647c34cf18dc65692652ccf107a63292b08c53d2c21105e01a83f3095e105cb32c0cd00cd598e19882dcacc3138c21d5113a0420f2488952519ece3dd47d982a11f253d9e7b382af054a3e027b3cf6705523d7238ec5a9204e4234928871cacbf1644368565d9d524b42b2dc6f30b422172b2cce7f038a39cab2bc1c91df559565bb8b0d04d62bf2b29c26504ce3202b28d651183209945d0565184d2099c5be40638066018a808c1772021593e017808688271654209564b81fa052ab23c56f0375018e1568062ac8300bc032563b88ee161ab1ac35d075d54d610381b89ce301f403d8e708e9f1fd43a7432d808e182c13e424d849a0cb414b51dfa3be011c05c90d2a0d754d40fe81de929b04244a64d5f808a41aa3ccc0e90469196e27483fb08790a3630b828d0f32213c32d46278c4e4a5c30747ff8ffe1a926a6cd5f0da63532b19c0d7068e019a5eecbd717c215545e28aef0c9e19545ee92c917b5589626684fea9b31bec34d871ca9731b9c2c4858d0806216a94ed29d0e415056275849aa6ff271ca5c53458bc618ea44bc849112d4ce624c8586a54f165c42e51b18266536286dc6f1254d016e02d9545021200aa53fc70514fd3f5e30e86171fad4216382908521493d5670389998d26371a4c8c2d10586005a4c6c1fb01e2436a4bcc1d903752586128829a91ab00c407c81c501aa067c46a806492af4ebc21e955f00520e2414d495183f214ecafa494189b64c42498c4cf0a7a4c42488c76b219204a2460c4d507ee109a16cc459095e46c212ac2d905aa095434148b182124dd23afc0310ebd22b61f884430a56105241ac0e709c212fc051801d093508de2ee8684831759043f040c18bc647a202fc703210a444202ec0c10df24ce402e805f00b601642a8937f0ad2258490d88ad2c6a26440c58591042211c4236864509ee1c4441a85cc818301744cc85470a6e263205ec1af2821017602e962500ba50544bc405d846e26a4b1a80bd122226644c8859100ba24c4060811321624d1444940c193221644b23805d80ba016c06083c7073e0d8c4a083cb12a1030699c896100be0164858888f0ad2226432288ad106e11cc09984f71182254411085cc817b26a4b1a8551017a154c45840bd818202f42dd8f550266255a7aac05f00b658cc77349578306255c7aa56338a7a3f5211bd63b0dc608dcb258956846f593c11b8f559332030405e805f00b658cc2dd8ed50a7a3d52b27c6e32c97592c4cc564d9d5257aab25d6250aa647cc45856498b362172b23c951079a24c2b22c6850572478ab21c4770d0559063e99638ac7f066c897563d82424aeab1dc6e30a5e4dfab1cc357075d58de1ae837cac6b16ac2d48990ac6716ac4cc505fa0be17fab18c3570dbd58be1ae83c906f958b61b191e4ac571a3441e8853248655d412c82b9060958a69ae860eac4f47a4165951aac4b4dfc2a3898cac471afc18656218c6e0cd2984c037261158460b29610ac2f027c26346738d1a19caabac68d2ae94d6e2cc935aa5d31a34974403981a200e2a3ec6f528f905e60808178a6fb1bd49be50a18dde42823ddc0530f75427e0f4909ea687014c9a1561183d657d2affc455006a01927cec04721513aae1778f9c85e33aac88a42ef85de0bc49eb4f9d90ba1cbc3f0907f1f3a0fb2a0dc6f1283557de378885cabc7165439755d782424452859d0b32103420488a51f5a3ea1c42940c32b25015596ab295eaab9716a485255bb8d0a40d432151bda47246f426055b586ae0f2c3e0554f81c20292a97c5df0c15))) (q (ReplayFast.packedGroup 6 0x76c7974e7180f239c2862c20321893e7602c8f9cab4313acb0a5585a16256821a5c68d069531c62698c709c2b1a4c70a505d8de64172830c01920c1559e3489566a5671a3495955418dea56129e2c69527891ebe34a87ae9097212caa04d818b263602a8ac3652a291c66335871896e7194c5b94d878b56361ab27c6ef0dea31ea9bcc0e326f142a602690a8ac9707c4b25534b85c6593a92ec0d1269546462c19058873b03441ce4fd3888a497272fc6e32321395e72b84510892110c72c4e579cae11642298e5e9caf3fd422f8e56914322847e9576f8dc21ba471f576d826e04bc9c8429d86660a72bb5d737061926262d5976687770eec4c49538ad7716acb5d57698a3247cabb3c2212cb95d9609a8532aec70a4c12b57618e060f2c8948ea90e415d7e2cb819b18cd49660899258816b1bbc05a55638ba2558abaec4e725050a7e14f901f07795d6e09085a103995d66346869517815d5e2ec869b0c4140b604285a3205a0beabaac5dd243e02fa881c07d22050ffe1b683feaea70b4c12b546389a6518aba8c39907360ccc128429f86660a7aba7c5a5272d427684e837cae9b1bfc88fc6ef223d5d2e1349744ae931bd442e90f50fc217141f457478b7e223a3a7c03b082a1d3c04457458dea219c38b88410f8e5d0eb468600a583173c36992c10d095d06b8d86e7241d45d6842889311361efc3e987e7222a57ac8ba960eae7f226c390573d80ae1cca1cbc3970c755cee28c8b8cae730f2c888573784f244f413e5735a2de1a22b83c17322ed23560b888d4a69f0d5c9a755ed8a3212449ca853485af1774b8d970525c2091c025830105ad535632386fb0f6d4a8685888930fa6209c95083aea65306e40df82070b0d49ce26c9272886b0ffc21a48758962133c43a53238cce4ea298ec6670c194bb617e9706a1b71fe439e8427015a01927cdc2b10bf601a499484189f3303e43af406780ce133c9914f7d83c201240ef4f7b809a012c0f147578eae57b41de4f61820606ea79ac04929a93cbe0718e698092028a71fc3ff087138f6ad18c9e86631a5c3498bf885b736f434b8bfe85ab00a416a82db06624e3271ac5eb2e351cce92e84dd0e6501d60238074949329243004e3385960c2a715c83d0f7e4bb43004e2584d20d5c3db4e238d1a436a155c6f5207d0a8e1518e251c460aac2e38e3285573d841558e349c4b389415882a51c7e171c71e42a385463cbc7be85c71ef50a8e7cc8e2b05463cd42e38f9a9c5738ac2e38e689f334c747cc5733acd257842db931881831a9c06051938d56464a2ffc40f0bfd5cc6013801d02715cb62b4972cae5f138425f849ea4ff13ac93f572d8aa6157c6e85237a46e283c2a38a188517035414552d986c64b6291bc55d246d2806500855d140d5cae37186eb07315ca619a8684a02325341cc4ed1a0223b42486c697121939d634b80850b4639d2b93c699046d284628b8a10ae4b1d840935723a0ba5132b90c3cd2879247e900940d1ec6247ab8fc2cb0d115c761c383e0ae37124434442d7814202e4073907b05ad5ac62ce96b0aa8f1664aa357198982131cb8bc0e701415c5604d84c6a97b1bcca5e43978dd21b841cb5283866e4a0a4bcc10312f149ce1f99272ae27122c8e5571181720a5a031c1492196018ab87c5510aba351ab86c4e50f495c2e33887dcae13093485d830a80cf1134033425184a20a62b83c0472271496e233862f24b610eab7dc4ed2df55c162ee860ea20f03cc883570389d64152b80c4f30b755bfe309865aadfb0efc16e56fb86565bba883c32b220d5be606a817700c944ee18e913aadef11048ca56f58ee6200421656f3808e09f42ed832cade308342dd56ef80b203ac06456ed83da0c5441c56eb80fa0c6c3aa56e987fe4102b73cb412dcb154459c56e387f641028abc1fd22ad019e06c8066a2d30b848b447dd863a1f72b1bc4eb2c6d5b862c1906cacaf024c0f2524da87a4934a8049f58aca27d24dac9b50aba26da4e5c9cb140b1a5c50249c58d262712736d6571cd951061e58b28994b51046b44ca3994a328c1e98cee994b0f341e58c92972b32941e683cb19292e4e5c98b9507a62e92768ce2902de3b42b6fd58f25cf5b7c1e583cd25cd5b7e2ae9590adbb3544550812118815b6e5dc855d17855b6606d8890a4bb0fc492e463789e2588431b802908791eee03e87baadaf006c0514863819a218ab6ac049028158962539624ada713c421e55ad9bea19545b347a78a96362227fc7a709fd4ed625f9492a68b3d8c01153438d4e4d127add0d926863c9e00884269c7338dc7ba8f930546394a71bce3705560a947184e379eba0ac471d4e27a76a0934af049b9878608141de493b927656b245bc8b71c4e38aa4d8c9b91361388e79382ab1c45389615882a51c4938be2cc859d146126e6111821b145526c64dc8221136138b671b8e391eb638b471b8e391eb638bab68c5fb1afd32261e68c88ad9f2c045768b3a9c7338dc15782b1054a38e2716c2a91c595b3634b82f8a52b1a4c94a48a78e06229aa67c121299e4242b65c3cb2bd6171485853218dfe4c82adec26b2b7923861e388e0ad931bbc81f566d824259b2b63c47d27e15b1637c9028acbb59749f047bb86361eeab32c591294d213e37286e90c71197e017865f2cca213c3a256c384b20c1a25ec0850979) (q (ReplayFast.packedGroup 6 0x563202cc245008e09f433383ef021e1374399853d048a3a6c19a9299275a011c14c80b921a609f411b816306f210fc02c9621065a177c8fc80f5029a1dcc40085071182465421694bb0c2a3ff2087c3ef1d364eb40238245053202e48698163061e0de4af7929922821ccc0a2810f04ee0b7c0fb89292c4205b482784650ee23d347da8fe90e62036c1a441f788d2496c7fa8fb51fd23ae47d184d301be03dc3dd410f808e091413e810f0cce05b674d93ad008e091414c80b921a609f40b183792bde1ccc0a28059125258848278465065a47e407a816d029207dc7a5410f848a3a6c19a9299275a011c14c80b921a609f411b8163018e030caf78733028a01643b590c92fae119482597cd1252413c9d7832d0dce177c8fc80f50222141ca5d85bb021e070c8bb8ea30b8a3aea1f7c2451d360cd494c93ad008e0a6405c90d304fa08dc2f68163061e031c1bc95ef22821ccc21f895708d2496c75790091f723af47f88fa71ff6037c07b852b007e07dc3dd8149200a1dac3f68419083a0fbc252849c9d5f14f475b8eaf1fde3edc7d2900303ee037c03e84cf1eb53adeb47814f03ee3ada757c3f10ed61dcc3f68801083224c47614957848a3a6c19a9299275a011c14c80b921a609f411b85ed02c6031c1bc95ef22821ccc0a2843f00b25f34494904f275e0cb437391f90a66255c07a8111032a3afc7578f3b1f6e3ee4295853d1a1a470c2e28c5f2efe351a75fcebf1d7a3fc47fd8f570a560f949c34ebf8a7a05343b587730fda20044608ebf1fde3d4c1f2970f1ab53afe1f8894108323afc762858315c53b5637886f31bbd3b4eb9692368e6709148e6915d0e665bcc122804700b24eb40a9827d23f20cb2494c92906593a6e8ae97808e67457412296f3239a4574beb84650a0a141c1229141275a4a6414c95ef066a030c2dd830f087e011c02c827704fa0cb4bc583090dce177c49491c92faa413c0c2953f0e663b4c76b871b1da91cce74d8ee10e663b7438d8ede9dc307b40f78eec9d37171477a47338e661714778473380fa015c74d8ef31dc23bbc06d87329d371c6ca1f8eeb0a563a6abebd15d2c43091423596210d965bcc94b515d8cce4572bead7730a651066295803f08315f4e37697d18a42147c0155781848a5bca8efc6e72f01473602390d301724a3c12291cd0c5718ac319832ca39b473492d97d0a39b477c02390d301724a3c12291cd04f95f4602390d301724a3c1228635065905b60f5816d02915f3612295ef25325f32be7c245273e09f2802c4cf09a6133480256f589ba5bd23ddc1f70f75220e0bd810111054576023915caf9b091402380592a9a54bc13e57cbae3e13b48f457c9809609f2be3c0bb016e16eabe2c5eb05921a12be1c2cb06115f0637a85a1024239aa8e6c663273d0d1e290811080030c4c06b80012c650ace06b82b3068e4732301c5d104d2180abdfc02323ed28e6bdf8a3d0c8e28e2bdfc64b0caa2b92b88d71100e55ef6b298b30af773f9c7eb8f92a9df53bc2d0859f15795ee63738682af6f14f446057b580fa0c443aa57b393ee154c4ff57b19642157458b514fa662453c46057af8cce5e2abd6c2cb046d480ea03859d2405292634a833f04ce2922bd5c9f71432159c6c757a98dca1ba431d57a7813e5282bd2d7a51b821a5c60257a58d2a1a4c5f0559bab3630143488e06af471a543498bdcaf4312448e54435886a190a301c64b0c055e7e29786e70c1d5e7612c87c0a85f1c042d48720a13b42741f4508183364204aeb85c5285e1ef2bcdc2b907614f4637893d0af331f4c41383af0dba40aabcbc20703791f461e487d126315e5637f9352ad870204b6150df8072437c87453478dde4d1a074c0e90ae55e4e1e587e2946b2b541348a34af07034cbc157918102476a950c5a92541438e276849aa13f1f4c3e6876f06f90dfe37f83c906ba0dfc1b987bd0f8e1efc3e490ff10f61f84a09963521420fa41f38313213e03f40b680db0296438c3b8578f8626037caff82a7068d5e2ebc5860a860f0ae41834141804e00740a04b339666195432c8d3696672ccc59d508183360484840578d8d66472abc5d1f92f1309d4308578788c6182a950c19b0b2e4a82bc2d72b0666397a535ca6b07960f4c53657838956133443e54318b2e07343c1877f20fe4234a18411b8b42522cbad4119af06046c08c811718d15e0e50789b70242275abc0c11127215dfe999977da24e587a183c339060d31e61e58c792c1d3ba62ce8a829dcb16745484ed99dd23b642fd8ee4a6330f24b1a4f0d844257aa542ca9507962a12781c35704d20d2a54ac59915293be62ae8d009d9359a498c95e09c333c3477c8f031d92001470c577b8e025dea506ca0b0d1a2832bbdc22112f9298e531822118754206840975a951f2a3ca2e517587920d748ba93e0a1c304848704a8f951e0484689431b863e0c6c7bf5751874e5d42bbcc259113d55960e295eaa1c30884ab2476fac6a0eb4b25876f21c15dde08681beaeeb0f4c8525773825a04d4015575d81e25d72babc7012ead23560f488d4a2b71c0c8ad5535891a54d2834c69120d14abe2ca92aeace31954b385771840208d2830c02520c147c62d091f0a3b716748ed533189aa4cc2b7bc4cf2ded357e0bd8d5eac830334b205615865254ea4a8c16912a1250629c89409e5f) (ReplayFast.packedGroup 6 0x15862b091df0caa1e9a8efcb450a962d0a6bac20523bd05460a8945c98bf26343478d7498972c0c32a8c4a8ac31964329856116b5275685485348ab327544e9855918bd27562a5856313a9528e35684330c79521e10680c8a0cf419c38f4ddb9bb63a7aa3cc6eb23f64092a2bc12f215140b634b902ca873165c07a4a0b8ab2152c505532d826e413a941c2930c7d0d1e0d68346a36304bc0155175825e49fa84fc59b0b323692842c55116c941262a88d549a6f39ec69b4edd8fc23c326cdc1952b1904ee081813a9ae735cc8248aa899cb09647a648918f92504a384c3d32b9616a40cd97991125144e2f88cb31a72144c55897670b56363a289c5f11a7233fc6598d9b189e144c6c287090d261a3434a8d791b3e2f4c1128d950a3250e424892050446569c27291b113fd08961e995cb0b52224cb2e8f5f2af61f4c112826911224082384cc4f0de20f4c382932719ca36542cd94391af217047af957b0672096473c92828a271bc41e9859919ca1a4c34686951af2367c5e9809f1dba365424896691b3a1c24288851322ea481276ed5970b520654a43965c99cb1c14b5d8d8e8edf16a41aa86ff0dde572c993888f112617e499645f18be232249e490151dba405c672908504420d7437f83e90fc6597494f909d0fc2191c32a853b0ad21dba842c35d0dfe515c2b485510b8a223c39090850c8e1954449909f11293396555822119c9515eb2e929f0a762a9a672c7d1287233926bfc4df21851e9e3d38d7e8edf1f4c3b7528189321a0a2f8cc8928ae51e476e94a306ba1bfc37792811dc204cc8f9921b0a224bbc6c385f1111d361e2d48d86a947154469a54798aba15446bd51758b4a45d2a2dc09f03c1515e2a88caaa8130f4c81390ff2812429202fc14700bd50262d294092c694c9e2d49326a87359743e885a5281306549cb4d9187a6066c6c885f9220117c694e85f12af536460cd85971b214fbe126950aa79704849a94d91910243fc8854ce5a9623642359c6b10d660322644cc89193232241e98ce4a60f1ac498384e923953dde7bb91caa75f51dc1cf53918de24aa26cbc64f1b2d4ce63468d9ea297174c8a5530b822614da8e7c83b10a255d26b9c5970b4635ca824c59515453f6e15d91d89f9716742cd8aa29d633b8c7248fc31f823ac47de8031239d3a4605c90489d1f3a4474784ab094e3a2a747cfcb09623a3a748ce911fb612bc7e64ecd9d9a078a81cc6f520714af62d3909aa5634bf495d8259022612ce92484b31cf14a0e9418c4ea51f15446c55285a502366a835c15920d510d637386eb08694a0e1358bd2a50315446c447338dfa447a301d2bd0c05017602e8732a4ff0174985526f80ba4f2a92dc05d27dd491602e97d2a46f0174be851df80ba477a91ac05d2fa942a602e90a8a45b0174bb951f980ba5eba8e9c05d2ed9473602e975c877701741dd51c380ba5cd28c9c05d24fd45be02e9390a2bb01748c9510780ba441a8a6c05d2505452602e96b2a2830174b5450eb80ba56e2868c05d2d4d432e02e91f8a1130174aa6505f80ba4a0282ec05d2871415e02e9408a09f0174ad5502580ba552a7b7c05d1edd408e02e9088a0130174a9c500580ba5512801c05d29513ff602e914c9ff701749374ff580ba4a127f8c05d22913fbe02e91d29fd3017482b4fb980ba43aa064c05d019100ae02e802a9f6f01748114fb59af2158c4f94fa58d2a3e927d3ceed23d13e9613597c09f471a3c73d4f77a0b6190a4c6c6930d1a35da3eac05d013e492499a9617131a078a193c2690ba20d54193945a8e1317441ab83c90e120c9c962885f0f7a1f7c34687d523124bf41f383e92db20eb27adc09529bd3d5e34a868d17a13d4e2f195ba9e9b027c1854b498caa191c5a44f4b8bba549c99d442d80ba483c0da849120f6142c216919305a21a1a79dc05d241e06dc902849107725cd434390570a163ca604884c49deb0b2ca8d971e817b02f4a064ef38dd6503209fcd85027e366a778c05d2fa24ce40154eef8dda3bb602e916e9dd7024cbe14ee1af665eaa76fc2b92e4d3b762a88cf888030b1c04f8edd0802131a76ec05d287200ac1dc94789daf01749e99201058e5f42766d45703c9018e06b80629d8b017404f830b1cf20d341a7924903c64fbc28195a7091613ac2448ec500464a4a762c025058e515a74ec2931d393b0e1f884149d7f1a4caf14ebd8d1e4ac275dd4a310c63a4a75ccf291ee6171c7b844fd89fa434275bc56f09353abe03f807b1d993a8e1e495f920413a6e1aa97949cf3027c1864e4181560192587d0cb2c95255e34985d120bd1eee3dd8f6c92530f3492247bb8c3a3dda3b8d33b0dce4812399c6eb2fa219ce16983c28ca30b2c90583c10dd20d8c106901323d118ae28c90248aff15fc3158e050cae3672315c6510c96366a2bfcb4b16ee19245bc442d8a06142c06443efa0ba0dcc36e922c866b0f24720432d86ae1efc88787b904b2173c30641f78aba2e1a039d2350ce50166023824500b201cc05c928f03ee496cb7941f7808e091402c807301724a3c315804700b201cc05c928f048a5c44be7804700b201cc05c928f048a2c3a0a7c53d2dea053a0b6c07900fe39e20a2c57f09d625a202cd15d00b247340c28733028a0914bc093ad2bde24a20a6cf471d26071c78e410f9be2151c6ef40f58336)))) (q (q (ReplayFast.packedGroup 6 0x1bbc59983cd1556195473d8a2c955734dc5554b1380da32bc32a8b12979b3d5c5e686911b3134ce26095db188b16cc0114b578b36341a5a1c6f90e3d15862b0806d298609642ae8b571a6632a46228b431fa20d547f2946a96af19645ab4fe585523f563de87c920f13f4665492fd18892d5e2aa8b56836748dc0d9858c9f431efca264f1da2de18ea589c06d1626194c58d4ee78b3630ca04bc09709893b46025804d03c93aee82b81e48e7316642ce8a5c868f166c39c915a82a7054c09583469d4f22746bac5a52c7533c6836846a96932d342d18a30968f1574aa649d580322d1c322952f0c161b9c37089d495b34a64b94406d99e201b43228ad916923aec90f952f0dce1b84a2b853496932d1c0364ad995b233c40368b491d76487c37386e11d4e35d429a4ea78c8a3a9cba84b4980da2d2475dcad91bb715742a88dda9c8b297c61b8f0d1849368e6eb868f1b45376e6e6864f16ad34362a88d0c9b871a3cbe04aa3814243c49824a45948a1a5c5514d978d2e2e0a678cad919e135d60808139009a2d1a678c565180f2a24327928e96e7216c0114b63aaba42b25aed4f106112d263228b2a968f19143084b2baa5e4d7c30585e124592c26285850301912b66a62806c941702ec062823293cf282cb3a8dca937f553c23a494d822618d245bc3cb294d21ae347847d26e118fe349868d1b8518de34a868d180d18d66ed93488c671a4cb244631a46e163a302c6950e5d17962fc87c088e7191c32a8569137d0e6e239855d07364e6a239c6470caa15745ae43ab9aca193c59d406d80da0e5a1cdc64f16b50e5e1cb855107350e5e2a8839687372d943278dec872f191cad6438b96e62d245b98d97168d095612a8686856314649ca42958d1a2bea104d52b1611053e72482b11ed5053628c86ec80db51640a78209295251640a68645052a0e2c036863708d501b61c594a928b2053410482950d5e1ab432283970c6211cc31f93ab22de01b40a9812d1aea03221cbd4a928b205341cb815508620e2c386864508ea01ac812839b030a14da1cbc38b29520534a2c820910d60a521c5d4a928b2053410482950d4e1abc35686450a0e14348e689a9093e46d41c582930c6618dc1c18631031a3edc202922c871752a4a2c814d0c8a0e2c318863f22de04b49ae438ba95251640a68209052a1ab4286954513524734360869908ca237c37c86350aa21794a9c8e45044228ca14ac70d0c8a0a540aa81ff071652c40ab8e9d07550e2e3868645072e0e2c1c18191031a5ba4035812d22de18e21cbc6450c090a5614a86452b761b2c45b839708d522de32282952b761b2ca5196ef08e90a563868645052a1816a58863a841352a4a2c814d0c8a082435e88b702aa181423548b7a952053410486bd10d71ab43578645019201b423a46358c8a22dc31a897d0aa254e231ac551165518c603584708c0b10c431b96730dd65d9481243ab8c7210c41074209829a51643868645075652a40a6945904120a4c21894de8bcb15442d48b62875752c431c439785260a5421884330c6a48b47f891472dde083c13c804e84131c34322863b2f521b9c1cf976502a645ba0a6c14d0d5a08242dd820d072d0a2e86e846e841352a4322828b08d61c34a549459029a1ab4357828b072e0e9c32284310c6e18c41d595c5236a0e6c72f820920490eae1b1810a85170e5ca549459029a1abc35683a706f214348e695bb236a079c10293970516191423890dd0a6d0e5ea54814d07560e5c31b860487571af40a64397a8b20e9c678852e84130eac23a414da8b205340a7c9a90b650536a5483a728b21c34322814d018e03142828433260e56e4427952900460f7c1cc815b0032040493f414da95251641d3870d0c8a0534104814f2a961914a549459074e1794104438f82ce55da0a7c14d295251641d38209071e0a5438683790c8a56ec0f381ff040a4e5c1458639272e079c21f861326ba437476895771dce3f540a78fe48517119476895771dce39447e78f1d05163d1a104c70d0c8a18ecbd486e7073608240ad81010a650536a5483a70e1a19141cb814d2a9652a4a2c8645074e0e5c0a685e5852610c431a8157041f3edc875415788ea011429b414d8c8a0e9c1cb8293052a52a4a2c843f0e1a141cadd820f109e18e41cc86e70bc617944a681572022127498a802b23f6055c015894d272e07f40a683ab808a14ca107d4a90c8a0e9c1cb82952b76141c1499459087e1c34218846513525ccc2db9011280657bc996814d07325ddc107414d929a055c0158fd1029a3ad4afc8fa11ca23f0c9b58f1d02ea0eac4f3414d822621ac0248ad9029a0b7c2b495771d7639420a6c9150dde19dc397907f06ee4e2c0a695f98ad255da56cd4fd15b217ec7b2532da65a14daaf7c23103fa51e41cc43978e1a0e5aaddc5050a1a03225b1cb631bc956e6356843309e956ae19c87a696c719545b154598aba553432a9458aa9b15445ab554b8c7218d4235554587ae5512145c0fd051555161ec80c8aa732ce432a8d5496032c0432a8c3a8ad715542b589bcaa4f14bca8dc51b29bf48b429b54b18bce52c262fc5b30b76081c2c6498d98be26346cc51d38dce474c29854b18dce179491a54a98aca4a1432a8a898aa22d12543ca870b622a228efc1312b1140461b19011077d1e9e18297c90611) (q (ReplayFast.packedGroup 6 0x47cc14540218c8a1b2c1a6818f049e528c31e8ff108620082127c24f049a0a5c1f0955085030a54000806d074215849648613052228dc1ed828103ce0e3e35783218d7e3f0416f8fa9193e312c06f8f8704720c4c3c841e79f82191421f86cb16023f1c1a6834f224a0bf485d843309a603247448f9f1f0e079c03c80d3063a015439384a5096212aca498fea85030a04357806d052a000414883db0ac24b2451b83a11ed63f0430986bf05be3ea464f8c4b01be0abc7c38239071d0a0603682950c8a000414883db15ea15849648a3707423dac365815d17a201b414a864500020a441ed83a10ac24b2451b8fc11f8e134c365834f0c262f7c63580a31fe23e1c74481e706420a9411d807901a60a020aec34d1f8e3dac96486450036057489092931f7e18f404e949285230a4435f829505220d3432280010ac201b40c7884f22ca34cc5a4484f8002191414a806d15ea0a441a6818f069e15845ef8ff113720b1c0ab900285230a540008af50ac24b24322884f17a201b414890032e6e00a416394f125724222427c29500022bd42b08305058e0b7680182918c8a055a0c7c6eb0dca4bfcbd440018ac20a5457a806d0c8a00048e992c90d921af40c78c9f049a0a443d3418fa7e618ea000c6c90001057600d82dd22423eec7cf8f870bf619c41528b74800301b40ae829507b615849648a370742141c2868613087e1914000818e8f230aa43c84001a9e23ea416f89d52e6e0934023893b0001063e036815d052a0f6c2b092c9146e0e847d485070a1a184c21f8f6b055e063a1c7c3130f21063e7d482df13aa0c3412691c9000300047c3415d8ac214142868af5052a4b240ae86c9031e301c13e97372a4a41da0c7c6bd0d92474c182830d05860b1c04c884f2b75057614a856115ea01b41d086c90a0a143428392c90c8a275412682c3058e063c9d8827d008e0134a68893b02b9063e286850713aa0934282830d1ece3cd405191c9243600640aec5b3031e26c4118815d071e3d1a0c7c18f0325213e322904f1f6e10c4202884f26892d2601191911691330602681dc849f093414b824f1371327e1268297048a0c12010c9b9034e0bfc0108ff503c131ae32286cb052a3fc41a6861305be01b41268297049e00a411c89b9093a28dc1ed8fc11f7e3f1c7cf84d32e15312eb3187a6800300047244c0780363dec76887a71322496a4cbc55d132d016623280590c792f7e28280c70d5a528c36582972dae5c22318c1b50c612f760da8bdd0b161bac7b14bdd836a163257acaf51bb52e5601380192112401416181b101912d76011858a8043191401097a9077d0086126802122412d267b18c6a967b154464f4a138c8e284a599d3df1b4a16546e94b1f8b32352a551d4c72aa6487a430c64717290a5655182950ac221841cb43ab87562c56323865516792186322921f0a6e17844308610962715746324aa3852a376a513c04b15450a56322856115ea2f4414a92c9002e19dc2a88a371626289ca7f953896271544377871721ea1f9c2e283e92a712c2e2a88c8e944f166c5134b058b36166465a4b018d9642ec31e4af58ac24b24a2c49bf8b3a26fa574c5990b3a29ca555c59b0b3a28ba53cd75917be359a51bc06d0f2e19546514a2780da543465d49bf8b3629c214ad4c5052923265cd854b1739149e609854b18290a5614a8527119219542ce8a4e9193167451145278ac2149c32a94fd0c8a2f44b5645279192149c2ce8a368a4f15844df8a270a4e28942d18b048a4f09ac8a585271691289e5a985a3147526fe3228bd11c5d2326036859d144d0a564648677137e0a5432a85610c8a2f442ae8be6852b0a5457b49bf8ac21914348869517a215746ee48c9937e29e43778aab17ba232432a8a4f1716300c5df96b506aa1f2c3f08871079a4282464ca790dfe288c57b8ae915f6599c1aa966d2122044c578921b11922bd2555c5610c8a2f44a2c4a7980da2e8432a8aea937f01b41d085610dde191455589bf14f22c2cb918b01067e0f34b644b0b80da0e8455585610c8a26fc53c8b1316ba2c2a589c06d07422aac2b08645137e29e49fe8b3294f309e40368b150caa594465d8b1314f12c565138aff16362c541358b13810a3a02555c5610dde191442e872f0fc241fc5e88aab16261954a268c3b14c644aa589cb1327fa0d548488a3702422d6a589c6ef195e2c02555caab163e2c4a5e8c50722ca26a46784b5da7fa4212599c551160d2c7e0368b1f0caa594460c97c114f12c7e57f8de9163526fe9d389be962701b46608cc4955701b466e8655163d2a26110912a8ac315942b08c0693ab2d74182498d979209945a245618aca158469b8aab13aa263459994ff162526362b08aab1a6e26344eac64513a926362b2806d1a6e2aac5998c4b131a35dc12c8b13079a2a224c6cb330aca15844c68bd09aef19146bb4bd180da40544d48bd09aef39e404f86bf0d925c24a8584c493ab51d44ea952f209d34de32293571a6d2a261aa92fd0f7a1f1c3df886915121f2443d87e1214134de322806d0ac2159455585f11dc252c429786e30dd6146c28e85192a365234163829113723d425e8c3cd1b0e43d2555d4c515552f36158921a978b2f345e2868f17a12f3634886971aed2aae2b28bcd00da17c400b8aab162532be440902727c20f342e290ec9557) (ReplayFast.packedGroup 6 0x16ba1d1c1ad00550a46b0f9565222909de14882770aa2334213bc527136a1e4414883a3153e2ba413b837a967f16645cd4527936a1c5414883a3153e0e3c29392a32f612a7e2c8859d11be26a453b49b5953e0a444da9015137f199c91e49b5852200042a889b50d1a33323c8c29107461e444df4a9f8522093a4dfc001052226fc4e9c551196d26fe34789b48f232c144df8133243632e2294c9870e2110c62cc843085230a444e98a9f28ba1bfc000871110e21efc43d87e710de1f243e987911782513459f429193a62a7ca2e86ff00021c4443887bf25fa09641aa935302260a4400b85292c521574218452993a62a7c148945d0dfe0004388835526a6044c43887bf25fa096400b8c030a522faca2682ed189228ea5f5c55d2c522faa601c55d2c52353a148c9d3153e359ca2e8db306aa000437f93530226469400b8f9f15be300c1488c4905da5d327cfc001284e157429b8bea9b671bfc000871110e21efc3e9886f0f9221ec3f387909acf274c6d98d6698d71c444398c6a9b67274c54f8bc10002509ca2e4a9f8dfe274c0008a9f0e2221ec3f388710f0251748d2825906aa4d4c1d18fe515f636cc090909918920f1c1e483391a260c3404091db032a0efc374860e9b67274c6d983a31fca2bec7cf4a9f8746274ca2e8db31fca2bec1aa86ff00023fac54f4fe593a636cc7f2945d20220f3437f800128761c42808c0010dfe1c4443887bf15be3cd451d4fe5a8ba3f946b34feba796353a7f2c6ff00021c4443887bf1e6a2cfa7cfc55d158d13f620384fc9b67274c37f80011f3e1c44438887b0f7e1f9c6d992b128b936ce2ae8db29c2b06bca5c4db38dfe3e7c000871110de409c4e98db31c2a4a346e74db393a63e7c37f80010e2221bc8138fe5251a36ca7f2cf9f13a61bfc000871110de409c2cd80b50d264a346f74fd1ac525a7413a927e9f3f274c2a88d589bd3174c6f48e469f3747e405f4f9980d6013a5b6d43d16d9274e7cc89d3074637242b289f525dd3e664e98001234a0964bcf8d4b279134362ae8d0c9eaf477445f4eb1817e09de90f85071a961784a63933504ed3a8e2cd8d009bbb296c2ca8a60965f16646114aed8266274491649d38dfe274c000871110de409c5978aed0dfe0004388886f0f9221c43df8ddd1eae2d926eec6ff00021c44437902725192cbe00089d329fe1a34ba64afbad3a549a50bc65b08d9274e80b83a313a62836b8789f58a6e487c09a812d2195274e00089d32e1e1bfc377904929ae0d54a3785d313db5adc3dc49d38226000474d94d693a30da416383c313723d821d1c3a3137715a42a88a16874715a41d1855113bd26d64c3911e8a530004ba643a38dfe000438888710f7e3a8c1d1937f0d225d344da8529257615624dacea300020e8c9bf85690ab21bfc38888710f7e51344dd43a38ad20e8c4e986ff000208c438888710f7e2cbc4fa89b513a2157400082210b3a3d24ba68667141927464e8963d13d9274e0008afb0ad23a8c6ee855d13a5377637f871110f61f9c43887bf256228043478ddc9d470004597c9150dfe1c4443887bf26164aea57dc5690aa227ba3c8d2fd00022bec758944d0f212bee57d8ea3165d3d5e1e68eb09e6b09a497e4c138b32304a76ac259022658a2758c6ff25fa1cd415094129d5741640114e9d85125d5a740c137025e432a712cd4b017d385605f86671a9647e4a3a827522e90086153802095db4a34636478f95da5b3c1338b8084e31e3c1384de984b2213a6eec59b2e99376e34893dc956f164455b42d9819a0b6202cc46900b1366637a96b48aff1bd4b18438b871615fa19ac6fb066935de066934a9a97199c3084d378bce3a72699c0f12ee133c6013906082db01ec0b64cdd8dde3b52662c5a1299d327e37a8eaa98d71bc43974c4b8b3a534a019c0331f35301e32a8e24921b168c4864bdf862e518a16cc03b05b12dd6377932080cf11340334b4982ea3e62580c0db2dd90c4618891688ebf05d43af4af5a2a2570252ec6952b0528de2cf8e1493634474835484f9e9a4b2cb0b479187922ec2357c59718a91ab62ae94e4886b1b8c21a45619f8a14966518695172512ae03c925c88671bbc2e994490a4a1b7a218c59d158d0e5e2c8859d15a90e3e2cc8cc48643164468742978b422a5a14acfb723e50a462ce8ade851b16642cd8b4c85170c0c92742818a2e16c4baf424f8aba51520aec5990b3a2b120abc15714ba167c52d41578b42168c628414f8dfa1bfc6664001852a158457a800123f21474297400180020e5a010c3132c65000614a80010ac24b24309806d07420084357814f146e0f6c190414f80422bd414a85612592053c036864500021afc0ab827d02ba41dc0f3c20520250576b9b827d06025542010c14f05020a54000806d074215849648021146e0f6c0f3414f95ea0a0414a800100da0e842b092c90c26093c51b83db071e01b414a80010ac22bd4140824f07b60e849648a371ed610fc7e3814f1f0e0a9414685fb1f75053e03682950c8a00042b08af50502093c1ed83a1259228dc7e08fc709a61b2c0ae834f069a184c16f824d052e5c247a68f9f004a00a411c85e718d61f7406284330ce2058431c8fbf0dc6128442d91f30b12434c97c814f1d61093e32280210d5a1abc35f9623060a026404982c70192413c7db84310a6a))) (q (ReplayFast.packedGroup 6 0x2c64951865504ee055c3578a5322360f34437887b28121f9c52a943d28de28faa6bc693144a195405a4b19944a2c64b5785a314ad2c6658c86ff144a1a4c32a911e96331a4c51292a3181928ce15c959e944b28942a88b4e944b1a4c51996e51556289437794f4946715445194a258aa22c62466c66b15fe233451288cf21e94ade2a88c5294eb154453a52a9a47a535a60ac551182932d65388121196943d637794e7079a40fc109821d29ca43d418b84df256d31ae3778c6b0da64aa2aa5d46f191542b6061832f2525293e8568a4eaa871a543498b84aa7304849a3552b8c96558a4ccc5ed133154962f59752956f166c55b41b3803206caa86c5e72a19399e2f48e66aa37146c29752918b264a42552c6f5154952a638196ba88b71114b9e42ef8e2a0bba193c6f5064d00ce22d8032a29303948a44d0da21e343257bc2b927892bbe5778af72951490e2cf9242a8df0b2cb5092cb0032007490d928f0dd225fc905528fae3e5f2c24d52438d265062770cf630b753b06ae5933d1c570f1c34c962697d34a3c88f4baf80da446ca0d887096271a4c80996b90242291a57cd05b1dc12bde37f929a82af5abc0ab4af195ee191c57c460797423da45d741f78c0e07dc2ae8dc9284e2bc2303c60724862c4c88d8871284e38ac2958be883ef099c13481f695eb3b04a138af495df1a54a5486931e6a2e12502caef28dd272e24b8022938b272c50289c4a9bf247499949639a9602fc4b14f99813204c47cc4abf8d32590a4fbc5511b61258e55f8d4b13ee183c4b186e70bbe48d26d0cda10d1e373a55fc6f9291a1bbc388887127924c8c2ae8551157e3684b5a8dcea6bf344c3478d008f9f031c3e749c998a2152c62949bd939224549af94df13793a063738e810a693b3600c81371d9954361b29762a9cb1bbcb6254df84ca42baa6dcd2d1915534e169904ea99f177498e4d979b2e310aa58d6591a0103ae075830ca5df1594977544195e21a5c5a653afa75e0efa98ed31d017d443694c910c966f510459b54a98d261a545cc4aef8d261a5457754a39a0e1a5c5d7548d8c8a4ea4000546f95ee1a5c5a8506f9c7241bc9284ee98b363ba231ec6a72bc259a412685b70c79518e8659244a8b357cc5ff54579a1611f469249c99392550aa2ac0c50939514e50d847d140d10de91c84370d0d51264de943b9382154c5b54f778bc63ddaa09c48b0191500e17a959d28794fbe32d93eea39f473c72353efada61a1a9efcd451ada11f46b153cb8cca1b2a9d5cd150a8e347a9d3cf7b2aa92f562cd859917a90a2e025828aa737157459b4f55a9b63d529cac2b908ee462a9c5cbed0a8e2fda6eec6631bb94dee1338faaa6e333242a38cd292af103c4ab47d184421f429afc5690aa227929a9c65b08d526d690d89b4a6a32fdc0428db4a69b37dc2a38de2939315a42a889c8937b15a42a889bca6972b841108d68a68b2d1c5b5854716c14cfe865921ea64b2b242a38ad2a643169c81d53158c8a46ac000530595ca168c6e252ff88761012204c425202d04fe204813ea5f303140de50fb8de243ea368c47d0da14bce2a38de0a5c71a1434385e909354b2eb5080491c652b8ea5080492e2e028426080bb15c54a4e8ae8684a50300ac24c91c29bab3bb4940802a9b7337542c9859f1b714a3e3698faaa51b17443104a17942e13026e5c5151b95497698c91d32041493e15c974099d3166467452418d261c5a91ec6ef29fe32ba8e9c2b9032a5d028a3c223228d45d62d7869b2c56224a4ccd4db133145be2d49766a2d30cc46db51518de259fa8a5ceed0299451e4f8821b1541449628384c8a243367c6bc847d1b2925f6af5897d0fc21a643e9934d046d44762d286990ee143f634c92e285ef168c04282f6a1bb0ef44dc83e0a1a7514c6a450bb9ada0f346714ff99ff226da856c697157141ae91b85889fb338a47ec8f3ea0c306bc28f84990b194166acc8de2a02f174430f92410c01101637186e108090b562f482d51ccd38f671e83d32b4633aa809d0130d261a545ea5001ad3e0c12204d0010812377a809cbe70d2e3692808d59107960f346464409881210346e05001881610346d54a058d2a2812430cca310c2563a7fcc22113e13fae8ae8d749fcb16ac6fa4fd9888e3d027d6c22113d53eae37892f29807300c7144f9f8b5637da733c48f0d11397627586869cab39542c44e59a08616dc2354cd199a22dea230ce5d08c2115c22e8e5899733fe49a88cb8922303dc48895f49cbb397422c84531ccd397672e845f20013db6aae88649ea71a9cb3493ef2bc13b863538f529cc7416c93e92089bff37fc71d456b9b6a16c46de45678ace3b822abc56b0aad159e4fb856682df05bc76d46199cc6185c30c8fd89cc73e2c30a8f949c9f2bf42a88af29c87578411b86689bff3e2c2268f8e9bbb416c31492089b67396c9bd8e609aeb3bb43424d679eda11347b84c0398063d126a3cfad1f56111c721407380e6391a65ccff91cc5155e4e0855716d522864508cb9267e393a2b3c5670a9e2862668cb5508fa2dc265cd3250882392a65bc0c721f9300e22a8f3e97d73f647ca86191fcd2e6e6ff8710936b26d4b144a9f8b3616446dc49b5a61a5284025927f2d3a028405d80e709461302357cddd0b461aba14bc2971a8d1e461b195352049149e38a889d1aea) (q (ReplayFast.packedGroup 6 0x10b61bf81b313ee294c216837f094a1be488d887110de21e443d87810f7e1f4c81388370fce27b46488a6d0b3a0a444e9822123ba31241e683d10e3617344918d0294db29ac44785510b522b2a4f6d11b10de409c43886f90de254845418a6d14e63a6c8d28355022617d44f64a73a23621c441393f71942321c447963f1c7929b65358a992b9629b2529c6f90e2221bc43d902716a209dc1658e670fce29cc52989d30442312c1e383ed07820ce41dd4a7384ee30e47608c0c885b27dc0d98b190df21c44437887b204e10b45ba492d9c6632d404e9008885b1be43888879106e21bc81388710f7e1e041bf84a5085a29cc4e9855d0442477462483cd07a2434c829892d1a064cf2539c86f204e1574560953714e52df63748acc885b09dc21685a9267a38ac4474b758bda1f9c13b82cb16ea294c1108c4b07da0da4ad54a5394a654dc5304b758aba30d258cc9f716a2261c388887b0fce2c6497390990d592d464c3871110f61f9c2a88e44969f446c43d87e7111e171c1f44b19a23621c43df842d0aba40443b78c9c93ef06cc1bf8277157612445e6827706fe06cc55d8adf2dbe27dc44786e72d312bbea11911d27c1232616590dc885b3524650963d153106ce1bf81b30df21c4443d87e710e2209c3df886f04ee1bc4464842d156a02d45778b1922ca465c23b8b4f234a0d542fa86de969f4b5c5cf4b198e2221ec3f38aef156a02d443786f116323a6c8d28355022617d4b5b86de963315945cb4aef96fa2c6451f442d84ee146490285a5111e10b45c948c9a84e506c95f8519085a57b20d9caf50df21c4443d87e710e21efc1bf81b315de23245a78b192c7a53dc5dc4b4f9486293451f8b35879a1dba58cd4f717012bbe283907b04ed2ba61699088952b16943b846b3952a53fc57441b38d2a509c57740978bc62aec56f84912a6a5e348e5971b059200ac0d986b32046025a577c739016927deb8d89f7059248da56fc09d25c12b3699e8abf25ad2aee248971f1dea1b9c79d4a718b3a29c255cc59d23312ad62c8859d149929c62c88a76949f14644fbd33b240a1a64ad449d384421f8a466c5ab15951eae01381ba86ff055c12c837f0f56293c32389d325fa1ef487f827713ee29c42ce855d119a578415c82592f4617bc0608b75210652c2538c5511569293e0ab8259234a055c12c942704ee29c464d8b99149e32f4af080c10572536a527d4d509260d4c1ab887b19160b2c62547aba56e0dfe1bf859b0f56055c34988cd84b209dcb348d4d0c8a1bbca5b87170f8e0ddc0899015049e486c9868e588f57055c12c86930f56166ca5b86778aa2333a1bfc37f04ee1a4c0ab82590f562c6432a94f311990dfe1bf86552dc90dfe0ab82590d26446c4388d4d29e657da0abc96302ae053c62b837f00da258c0ab814f1a822ae411086f92f2631246838363166a2f6c19f8b5086ff053c4b181571a822ae465d855d1b4a3accbb381130b52486c6db414f92c6055c0a794fd067a15444b1815706fe53f40a786ef159a53d466642a586d254920a7c14f0d2e1a3c33b896302ae01b41b19049223621ec3f38a4f196a0a9456f4a4f82ae258c5f8467792c6055c0a7806d2092446c4379027032e5144138c7d11449065e56697391515053e1bf82770d2e055c4b18677029e51bc52782711715053e4b18157029e4c3c5129451140a154436c8163032d28962a88d18940b1544666414f92c6055c987814f0e2221ec3f38ca321311f46438887b0f7e1f4c3f382908cef258c0ab872286ff258c0ab9048854b088400097931a520d8c59a427197423accbb381130b52486c8b4423b86c632d20cbc37f023a08841aa86ff07921f4494f909d0f82065cafa823b054a09c43b54157944a055c33b8a0525462aac9518b4e940b19dc0ab806d15dd223637791428cef055c4468363144a01b44b1868d140a19dc6a18abb166b088437c911b0fc6312443883c706721e041df830d032a5e42502ca05111a1a54512946f0aa22f5a446c157111a2cd25a7c06d223e1bf45a74b3580da02d4a7c8ee915270f2cba3488d8d2a1a345028a2502ae01b488d888d10f61f9c59a8a929a0715945ef4b3580da446c43d87e710e2209c3e987bf166a2c4c1488d3f2c7e34f259ac06d162653eca404b138aa2340a549ca9318652a0e9859346940b28940ab806d29da28144e48a830d1a4f4495193470a562d32541c55d1b51281633594ed144a055c03689630df2446c05a887b0d2a1f9c502911b10f61f9c43887d30f7e22345418a9305223be2549cf0d184128161b18a93166a32d45028b13170932d68f293ed270931ae09083770bfa52d259acd3b18660484b5c8b3495272a4c52391e5270a0f1c56ec3390e692a0e69d8c3315ba339a446d11b10f61f9c43887bf15262a0c52d91292bd634b4b38910f01b62232608c08525a52c663498aefa9e602d2512c1570d5f166c35749078bc643aa357c693067b01b405a43118d26103c6354157944a055cb5794f282af28941d086af02ae195413b86f9223602d4438886f10f62bbc3df87d3204e1f243f38b19079a3cd49f094231a3a0fa452d890b120e137c19c8343067a084c9c2883918420f6c3da90212c5e0c447b54b19944a09dc60896b92ce2552c65a46af82ae289464d86ff0caa30cc94d8f3482af535c2d18693144a) (ReplayFast.packedGroup 6 0x51725e7c5d923dd225e381889693072c2426248978b5e225c4c14bcd8dfa31b25e5d76f0c152b661228ad897732c242644bb584d22de2319c6f10c652e8616591e518960f1ca21485f86ae1c0c2ce819b0a2e25acb1f8699105220bc42f87d90b9e59125cfcde102422b925ced0e7142d2e662ce8a3c972f16646f14b958b322d825c9cbed024229425c1c70d2bc240d49a14b7588ee40ea5acc59116b12d46a8a8af4969f09a49974b3dae624c3259ac8a30e412c8e24584c0963b164c7004b1981364b8258ac59b1b892c2e09b921a881309ac204410b8dce1bac08544098c92102257cd1fb209d2bd6a8d932c95e304dc29b4ae98b3231a256bc5991aa12b061b38152956f4f9c6344aa9aa8a2e5254ecd9d0a9e37d2048c50b0122132254cd20526765c6c90797c7040e49ba53ac5191ca929ce2ae94e894db16742c885511595274e2ce8ab684ab122c12a478f8b3229d235ac92b002d17c657c96688b8f17b43c745619aea1a24276914c8ab35a147614557a5ee15cc07684c88a530b1caa84435a6a613021d5c25902263b121cec0991d990c9606180c50d690c7e1658abb1ea108a6733848f0602131a104d32f28b907de1ef972a805b09dc0d981f7013e00b4be1834d0d7e232437491e8805b06cc0fb809f05be070c2f683db0452141c28585f10ca61b0c3648e7925aa15cc12683a1041224ec74a8fc51f263ecc016831f073908a60d9933503ed082604f97371cf107de13b85ed03ee141c10486451ea60e2a104c1b304ee07dc283850b075624ac294887110de409c21a86c90d7a08a41d280771ca63ecc1d285ed04f23dd415682090b22155c19242298a16141c11485258dce11ce29793c8886b1b0c0fb43ab83ee141c2f685f10ca60eac1ed85ed074209e47e28f751726099c3cb43ab83ee141c2f685f10ca609dc28186b90cd2390c1268af5086a14ba192d41b176a2e5ca9b8bca845329c411489d283ef09dc0fb864503660c941d595e10d4e26449c686cb298e433c1f087088757195432385ed15e20eac58e869524790c9613b8645036617b429284730bc6578435386cb2676433c1929137210e52440f0452584ee191446f839b0bc6578435396690d964cec24590cf1ffa58040128f5a83ef07dc0d982770bda14942e385610cd257843538991271a1564a638a6c8ac30e840d9827703ee24ac2b089bda98e2a3438445c78a4a06cc13b81f7298e2a3438492b9238a171c35393ca8b8f06cc80482770e1217b413c829d2a4a413c2ac45619fc2527c95c93a3238a3f8c36585c7229a3d22292c1b30a5221c43df88df14e507de4de85ed03ee15942f841f78366237c1ed85ed074215840fb86950a4a5b6c5a78fc08ac314a443882770bc61a9c332933b0ac12a3624784c094db4024a6990dc8ac317b41ed856114d92a1e3df87d30edd2a0e16292d494f706ac1e14a77891e00aa53ac5911a9129ce6e4824f27b21722495d2110dce24aa538d1df14be27b2536d5f7283a509cab44a65aa7e3bc2284c5092169297e0d5812b03bd294e7db8eee94032d1c9518dc883ef1be481881f693db4e3434282d3005515669bf94270ab1274e34286831322504a495c49126763e145ee9700924f12440d4858a920b00a4a2549018ad228023b7d11524b258e202ec1af24023df402e470995d241722f2d42717510dfe34a937a844b0fb45ef9052836708940d9864504ee0dfc2f286a70bc659a406095e126760ae438485070d960ce43b78901120a51ac52f826b1569241648e8f5e9203305453888610aa22e72430c6f10d2a09ac817476f84ee1794353822501820dfc2f1933b2a422cf43b793fd0aa22eea3b7d2a90d2a2e02384c27706fe178c99d81b30c8e194c322866b2a160a0c384876f0dfe21844808355079a088484e4901966a2aa2430cb8314b2240495f89050d2a43d23b7c37f094a1bc45cb8a6f181e32b44938a7112561a54135902f0df208842d49327130a426c1e88bde8e1330c464c8bb52a424ff22f2c1b30caa191c13b837f162a1c244f68b1d0ede21841aa83cd0bc9218659a8ad68edf29948b78c768e1306cc1128b150c8e194c13b837f189a32c41e687090ede364a384cabb179e53fc9fe42258e12274c0d986530bda17c4322827706fe141c11288610d4e178caf086cb26760ae419c8a5322265aac52fc3cd28d617e4b644a538caa2c8c3788d9113ef15446a94861836617b4112870913a6218458a83550bcb53fc11085e52e91274e0d989d31829089638481b313a6194c2f685f104ee0dfc53586470c8a19ac28389ed044a1a9caf086cb05720ce44fb9113150e3d7a4fbc76f1531089656b8a8d044a2a724e9c37f0c8e194c2f685f114ea191413b86f10a0e274c2488b3d13ee1a9c365833916160884b5e83ed0bf257724fbc861192a4a8466b49d38caa191c13b966916391c261bf81b3182a274c13b86530bda17c44f686470c8a141c38489f70d4e1b2c48e83391ebd27de4308c77254230aa384cc1d0e1230e24f6c49122c9274e2a88a5e9247122c343442d85964e147198e67013a4024844949f229106ce0d9827706fe27dc529842d01821be4388886f10f6409c3f383bb078e248c84c873506724e1412c91a514ee50bc53d4923836627dc1bf842d04ee0eec1e39513111d0eee1658e672c4e47941e086bf0775)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c39086990b4a08dc15c8395230a22bc6c24395872a1286110818a85231f9c3e387d905210e560ca819b272e365210cc1bf2e0a183c2ef8b72837f06e433380bf0cc219141ca8219189e2c0c62686f9223621dc424867d04ea09cc31384a106c640240df8c0f09323a74a2e467d988629642d18d97223d0db613a914084330e540dc82590cce02fc37a8219169635e41b68363094232b469c436d8372199c10c86611b3a2d2c12c8cb306aa4bf43de87c92ade34e210cc1b90c8a1984333911b10ee21244388395017e3f2c10c8aad145a0db413a82730942189c1b19009037e29bc24c8e9d155d08660dc8667017e3f2c3df86f5072a182412c866110ba0dc41bb8353022604842508bc515b2086490d8bc70d2e35ba250c3bf23ca4cdc01143958372096433380bf0cc211dc250867d150233f467f8b252ae221c43df83770226048467b921b072919f625082590372199c05f8645221e1f1c43d911b04b2443c3df87e11a723c3455844a18372199c6278645017e296460f911b10f61f9c7868c30872b1efc4138371221e1b7496b8cfa837f06e436181b9043202a413a90250cce02fc0df86610b664c4c91c864509420e52226c67d1a710e5612c8395089a395c33ecd95189e2ac467f819b113d11366b18d391ab616c42264395872a581c33e4395872a220c33ed30d279112861a982590df21c4443887bf06e24bba189cd39079633fa10cc0a90372199c05f88bd0942126c2ee80c70176031494982190cfa4c4c93c4219917a5c1425040a98372199c05f86610c8a3b0c74a860904320c4c85c80a92086128424d80bb018a15cc9499139009a0e8491c88a11ae60db45058e6c86db291405a431387420b7c10c81b91d2a3b0c33380bf0cc248e413b836d0ae653c475a887506263224535879711424b3c6a38d03054e138443f8e29038e386a43ac6bb05fa08da1b6c21904ee06e433380bf0cc202e405b80bb0936009c223836d0e1e3f22223c2cb1ea108660dc8e951d8619843339239125202ec24d849f117a0b7c1a783a11dde086435c904b2c4e563c189cfbb1f0e3ef47248fa9006a0c4c22382a72c65086616f8667017e08648e48eb52b1e3eec78d8f871f823ef47448fa91e7a00ec02a831310e908664508cb3189e34e45588219079a3a02777c0bb016e02e412c8667042203c40748fef11423ad46598c4f1a72563ca4c49299d2a06e433385730cc248e41d08eef114232cc5a58d3912523672777c1b90cce13842874ec38cce02fc0df8e95ae0a57ea0dfc6090cfa3a5401381bb037e02dca788eb526ea008a75ad7ad05961aec1844e958942126c94792f88cfb42e48e89519093506e69f481b9235612820dcce9503721b2c33e860a837353143088ec3266e4fa40dc953f035e49ec37b8351093a177435f86849a1b2ecc34b8d0a8def09d4139802a83733bbc308929704b23b0c99b93e929da06e413a827322820d3c17e802b27f6471c35f9367021a08dc75a839f0dee3bc4000911f0e2221c43df8d0d28ba1a3c4e44ef1a9da4d3455b93ab256a1a3c7604eb5874209dc0c681191d6906e63088ec31de2433c8e881b89de33b0c99b91ab00453bbe3088ec3266e534477794c12196182a777c61124f64fa435f8237093a3bbc13983509ddf4fa43088ec329a24cdc015966b24353ba62d597609d873b0c3054ecd8d5a4c92761c5dd29713a568d58e949d8353246d54eb384425e4a74ad3e929753a365a083cb16613a2e0c88ed29d0339247dd8fc11f525e3c7c34e6b81c653c2237ce6b243e199c2ef85dd297611ba735d4c524724884a494e5980ae01fc26a87548b8f171cb678c3b04ca2efa247c51923f6400a085c537091e09dc297851b026604dc1d3810b0526413a71ed56122a5123eaf0848f05a6178c71e870d06c61bb45788fb6891f38f4b349123091e1c342f18e5928f2053431e4e599d161c3435385191cd617c2247c5e30d4e59a4af0933b091e3a0473590351d16199472c4e8ba3f6241a735c5e32f8a39aa740d669091e178c353933b170634dc735c39d041d39663718f769c7b178c35396692bc2093401689a90b6e4fcc321463d8cca5ccc386863c9c5709e471e92211c55394e00080b49c8b3dec13d4e3d802e57f2715c0bf04f1383e2cc8cc8909f1a34378932f10ce096442b884e9b671244b344da5a4161ba4b8f4d9388ee15e26c8c273045248b47e84a338db628cc9604cc5881e3312435c59510d5180e301918891931774bd682cb2842399c8449009066e23226a9c26b2345354612c92b49a931bd47354d3b8bc61a1417e8278959b21c44378827204e2b32314c62924f934a61db926a89b71da43fb854309b63c9c9b44d1d867e500a64ac1e5192a078a075d17301d601da683c0b9233d340e7468e0f088e3a2a3c9c0cd2d061e4a66bd39d225932f6b3b89ce82171b8c0854cbb80da0f72658d1fd225a0c22656cab117a6328619f902c8633329407a8d2a8483090418c910298ff3a0430549d59fde0c32313d2990532189c05c89d4889b113463f48cd8b52233264dd4752f1200aa226cdb3089a11547fb4c998dce50847db4c9583f64e22648d1e51ea9322e6c2859f1af1225e2d5889698ef0284025861098af0f1c1e593491a5d0ff68c6865b08720ff42c34c158cb659842604bf18d361a444c24bdb8d36) (q (ReplayFast.packedGroup 6 0x1a1c1b884771af912ee37a869504d61c5c25d898497272b6470085a90c7e0ba46978d6b2a620b2c7028b7904d255ec67093c717261aa48ae8ff11dd52e4e1748d2f0c7e2b6470085a91ad654c47028b7904d255ec6708363241606ac1659505153a4f1cadd962d078e2c547d397c5298e1e9c6e283390d260aaa5c7d3a52b421a1a56cc63f05d234bc0d78b8f1812194456c4b8f8c7e0ba4697892b1b8a06bc37a8a9d162a0b7c34b87170f8e2e3c702932304b24f0c9d34b8f9ad62c5437a863f05d234bc4958dc50d2e1c5c3e3826b27b22e4c62b8ce0962b18fc1748d2f162a16444958e00957f3d3496a93b10d7e1b24a638fa6909f156c6ce463f85d234bc00b8e09109e371458a868f0c7e37843798881211a2afc70280bf23f233c45c78e00957f38244278dc50c7e378451b8bb5190518fe704884f1b8a1a3c58a8a6f1c0a1bc43198881112642345e293f1057238246e28bc505d234bc00b8a6f1c0a18fc70081af157e5efc1e183c70b4a0d8cac2463f85d234bc31f943527c52f161748d2f08ee11f49558e00909f0ba469780171c123ac404f8e05178a378442785911c022f1e0d785191ede5a941e182c715f1213e04f91250ba63ac41c5884e978b151c6fa4b938dea43b438b82110f8e4f0c74f45858dea43b4155871704220ce43e392490b0a39e25a2cdf50b622cd2592c0932cfa595a58ec6f50e2e1f6495a8259055653848c242e985d2320a2d6c5ad0fb90ba6174910f0f8e2e4a174cd6b07960ba48c287d917250ba612c82e906720ae4170830518110ba66b583cb07ce1f9c44d86f51ad60f2c1f396c10fc209643df87d3222a4614b1c81130572065458e871705d230245928dc50d261a3c7028c3f1c112c967a68b24963b0ae412c8d6b07962c945a28f4d181249d415d8e051c1258a4ba08b1d1bc12d166e2859f0b2a37845a28e00972735ac44d97391be92d16ba78b34964b35ac1e58c8315ca0a4444d8fe516692c0e1e58add813e2b743f087bf0fa64454849963895bb57ac89482110672516c73c81952ef118fe6e285a919061bd4704863f207a1b549934ad9990637d456c939725e52b666b58195035e34bcbbe9738957f35ac05e8bf5269206bc23b86eb0dd233841e08c830b120f3438282b90596169470487212af6224c12c8853263a476470243ef8de60fba557c2b904b22572556c2c306112a9e8119334950306dc9404a6f817e29ae3338c7e94b3145caa04a498dea320a522c5a923d62afc4c24a2d832a36024c6d58f005a328a4afca7d02423322494c583282922be272948682231b9c3748110914f069c989488380fa4682422c56f0b6520ee5c98b908fab59543ea965328da2e423eacb772ca630123dbc1b316c22c3451e8fa515f91e5e1068ffa8e6b1c5c25d911e8dbf0af493446038a2e16c48dd4395920a126a1bec70506fa561c852431fac9a5ce215ec8190f7e596c143c5a118d501ce62380731a69086e08b821b216508de19f879680e701cc6c483951b160a1c67c82bd0d321a6c6c682372f5a0ae45e48d8f017e2a9c5a282652ae20cfc438887b0f5a1efc3f382f306ee072c89542bd850e33e415e957919560d8c1ca88a700e6362418f83c71b1e02fc036947b154e1c4443887bf06ee044c0908d7b0c0635c44da8f4b1b0d180e1ca88a70e2221c42d18d99016a363434b91e517910c7e65d8d8e857b0a1c67c8395114e096415e831f0e3e3cc4449889b0672214c3f383e9131a0e546c58305059636342ec86750d1e35c473c8221154d0c7e1438cf9078e0f34655831f07ca0d8c12c80731b12363c05f806d12c651ec88d8aa710e21e042d280731b120efc0ca8d872eb63d2cbdf8d7a863f0f346558395114e01cc6c48d8f017e01b46248aa6857b0a1c67c8395114e0ae415e8f31078e0f349258caa857b0ae412c82bc850f0e54453835707960a1c931871f04b2224c44d87d30fce567c89482b9057b0ce4170830517910a1e0398d89072a362c34c869b1b1a177411b82b912ba096430686451a5a363a039c07319f20d5c69a83cb050e49345a24287872a362c453807319f234d41e583570ba21bd44af8b4504d2192c301918924c6227c4ae96c10f820d2c3e187bd0d4207a41a188490dbe0904bda83f52702188a142c3cb180e191cbc98d2d284e0f74447873501b607bc18e8d7e80e70ea41ca88a71b16174418f8d8d0d361a345a282690c9618048e78073202e20ec42188c1108a1f9c3ce87c70ff2200431090ef0e8a0a1c14282bd1a6a0cfc5248377056e0fb40b89640863f17b41ca8d8b1b1e191ca138bc90596229c69a871110f61f9c43887bf168a4a8c13496b91e6a1a4c3db8113195635c41a99505278e32d43ea93b1063d21d61e3962c872b53146c483950d321a9c6c68d8f0df2000413b83dd0e220f1c43888532aea0ae469a83cb249633e23e4c06d284d0e563e496692bc2416c1ca86612a164e7c1264395872a1f265a28d8d188e53146c485d30d1a09a46c78001281d1e5e132906922da57221cacb451b1e362432a839517921be4be28d35188e59c467c9627059619f61e38add0f4d0e5632a9427188d0866347889c837f06e433380bf0cc211dc0df8963189e35e46ce8ab10b46086467f83951b3e1a3c7a7889c872b06e44b186670cc2367405f8ab10e0234e41e582911136) (ReplayFast.packedGroup 6 0xa343c783212ad60f243828b59067e444c76f8f30856f055414682b70f1e0c841e4835d2ad209ac173c7c10b8255ea15bc1550c7e05c60b8849107a61c7c34c87710d0e169415c90a5224e59620b8c1550c7e0a346748a9d2e423aa4577415582aa057431f828d05be330c35a8a8702e20f2c50f95df182505c6524815582e2057431f828d05be1ad415b806d0f360aa40aa82e7172a194c1f5864b05760ba45c18b96856f18fc14682df02ba0adc173c0bf0a0e2a8c6a542b782ba18fc14682df0d6a0adc0ae863f051a0b7c35a82e705522b5c3cd8ae906ae09ac880956712ba06549278b9685cf057431f828d05be1ad488d942710de2cbc42790272f26170499942b7963e1acc549865282ab057417d86450c7e0a3416f86b5056e0554173828d15122e5c88d859910f62b646a7415582ba0bec31f828d05be1ad416a8491035a59a43348507163213148e190251dda025481a933b22ba2a64769892702aa1b8c855839e85cf0a343c9879b0df2446c173887b163e1acc56cc7e72c351e6e15483cb15ad1e4e146879305520aec1f54793851a1be488d82e710f6431c58f43eb851a1c5456b865304ce347217dc667017d0ade0ae863f051a0b7c35a8b95153a58341e597930b82223a15ac3eb276d05c65ac82b52a8e1e3c31f84a5051a05740e181712ad10ad60369546851f2e5c11b8b9482e3099438a833f02e21c44ab886d72a021f0c3cd87b1056a0adc17a82fb051e00bc3c94171867e099438a887110f61eb43df817105f52a762cc8b289513057414682df002e16646894a878b323232448c09f25c11ace2cc8d10851b0a3431fd6190b3629ca289c1e30572423a1c7c1af059618fa146c6b3051a05741c78599150e551c56b851319922ba41668d15125606bc90e88911bc5144e54386b315ae0e3c289815c950f1acc1c7828d02ba2a1c12c8e790d924cd2543c7151a9a3722448d45b02264acc10892bb04b21efc73c87e129111ce688d9793079621c443d82110fa61f9ca2d83e706720654bcd92d4871f057475887230ca50a360ae828d2c323ac41c786538b32377a1c7c28d15ae0e3c0ae96190a272ba42898b0305510bc688a87bd21fe0d5c7a68e7905720ce41d982f1032a0844a2d4513ac32551c0ae81af243a4d24a2d8113078e08441f487e10f7e0ddc1348b94871f0a34aa3961915ae0574707838f035e4874a2d811304222ba495d87bf0fc20fa41f683c706722fd405e8e790dd61b941b5848d21510e3e1468e0f02ba586456b82a915d20b361e48adc8553166468a428d82ba01b4000828d0f1e5814758809f092224ac58f84c50ca6141c289428d800201b41c78b05150e427c4b19531059a096439c92fd22fe0a341e487bd05522242543c38f0caa0a321c7c06d02ba3ac401694ff071d1ace2df8a870df20574a0e8bd50d6a1accb0583cb0e42224c3e9888f167e497413b488f80da223a543c59917d92a164498211150d06b60d68521241d29262cc8c9c943f166458b479d84e609d4a3147398b323a8a190c59906411ace2cc8ba882bb0574359471f8e0a0f4c38f88930fa659648e9910a88631c5475394d882bb0574b5696b10f3a1ce20aed35b29da0b5c2188a1f298a057250fd6b100da446c43888530e2a176434d8cbb0cea0f1c9298a848f3b5abc7174171aa020ddc1ad833f0fce1e7489582b702e21664708484f8b3230d2328d5d70f7a423487f91d7272a478a25dd313078e39ea041c0830976320c5cf8d6b15ca08843288a1f1bc216841748d2f16f2213c12c827506ee1f143df87870fc2519ca0383ed07d202040ca8339078e0c2498983bf200a4a641d086e902825004756921f01d20a9c709484f8106287c6f08d4b109d287e7028a891b8a287c7048a4919052a2625d8ae5010637842d086f30d261cbc40d8cc51905292604184bb173e35ac57282211bc2168437982e91a5e1a3473d946102360f1c6708a2d832a4c4a50fc6510106378425d8ae505d234bc6b582cb157638042d4976719c20d8c625920b105e28b2041ca1f1c0a1bc40414a1f8ca2269eb4e8861993214ba041ce0505d234bc32880831ad612ec572822110c21a347048abb077638041e383e90fbe409c5a248619ad612ec57282210b3a0ba469786510106129416f89a710ba1c5c73d94e70fc21e241e383cf07a233841f6931307760d8c0ca8e091896501c8ed85d3057200dc06891ef0d3a21f2041c65105be35ac25d8ae505d234bc4d38dc5260a088452488611c0a1a4c38b8e7b29ce1e241e383cf07a2338498983632c5a06546258e0923b60ae404193f11c465e0c38d909a90c3292425d93051b8a2b94544825919062a7438b87c710c20ddc6ce811713ea287a430c4fb10c12a766e2865105d234bc34795311c1121866b584bb15ca08844304a89949235ac25d8ae504424c146e2865105d234bca378d4b1c12367434784fb10c33f9484d465189762b942ce8c83181235ac25d8ae50ca22e7c4308783993e0bb60e987830f0e522c83f87e506ee0bb41f6486189762b941108d6a8ca32de460484bb15ca35ac5448c09190609943f087bf26160dda31fc65127a512ee6418a9d162a18fc6b58b93181212ec15c8e2b26463814430833f16f112ee5c98c0915b238042d486f5153a2c5431f92211c0a1a5413584bb11021c5c34c908d0f8e))) (q (ReplayFast.packedGroup 6 0x12d40f481a1033e0d8484881c79b922ada0a0c061045e04ec7c481792462076c0ec82df1e661b0c3648f0503d23e4c35e8f8100f63e5406d83170566116c1904061827608bc01c8061097e39a2030c15d268a018471d88891e66021c0308e3b11123ccc117817908d211947c5803902ba01bc76d853d1f263a0c09d84e1087e05048d59377051e0e6c04182070c963c140e38ae08283141c0a094ba80c308bc361806082eb1b1c35c8f811f2a0c5c874406182f23a0c1178f89045a09ec0ba817900c208bc09d850708de4ec213dc179087e032cb20873b004e3e4c3fb8061045e04ec2708f89127638e4283846f0d8212747ca8d3b1fa6196c7c5422d80c2057411693a11c7108b61178f8902f205749d081759f2610fc7418f5d0bf6141c0ab865e827704ec0ba820b03fa0aa47c84175845a3a0c0ae813b04f605d401c822f027601bc0bc847109c608b474181db1e6617142dd8f9084f70404b6a422d82ea3e4c01c815d027601bc0bc84711c763e247c683f3045e10fc06582d92c82033425781c30e76218c99587e905be17b42fd8f5d009a413413d8f331efe071c17192731e0a3e047ca8203065621920bac039027601bc71d8f891f1a0fcc1178179087e032c2318f8b09aa08b47419641095e05d439d85390fd23e4424084e504164702116cf8d02f208bc2318f8b09aa3e2401c813b00de38ec01a805100fe10fc11681db03b23ccc78280d52df217140f4873b1f2220e4272820b061e0322116c04902ba433409dcf8d1f1208bc0bc843f019600e476d813b08c611a47c58e3b0a7a00d427f817511823a0c3fe88011cd218b43a284a52c965be48a78f051e6615bc0fd897882773e347c48179087e3e4c09d8049008a01347418e3b1eba38e42fd841682773b6c117817902ba04ec29d853d1f223e2c232822d1da64e0c0c8422d9c763e347c4815d0196070c16c8e8303b63a2a09dcedb1f1a3e241178179087e032c11684651f1623043fc87fd21f218b4b258f050276070c0ea81d91e663a0c01d80cf26c104ee0658179087e08bc2328f8b11821ff4316964b1e0a3e240ae813b03023ccc2e184a5095e472474145c382f210fc8a7856f1ec2081c043422d9db63e347c48179087e05740658e3b006a13fc2e1873b0ed2592c11645c39c76032c0349641127638e48788e8289ff3e2401a8179087e032c0e182d91d06076c0ec8f331e0a2c3cb7c422f845e3e220a5c7f70ed2109c008814a868b170c7c7422f9f1e022c2e08f33111200e42e08f3304023e3c71d84ff068a08ba2e0c5cb1f1d13fe06581c303b613fa2accfad136513fe8d98e8288930d547ea92ba868b16cc2b780cb1c7657fc39d87e9271e3e3427587a52b6216ea116d3fb1e0905e69e4815d82ba3e3c0bc8f8b13520baa0bdc4f10d9505e60ae8f8f089205ec0bc807282f705747c78523087e3e244d482eb1f1611b40bd83eb045a3a0a0bdc53d068a05ec76d422d935205747c7822d05d63e2a116c15d1f1e107c23685cb0b863ccc7c881810402076c11641798a7a3b6c0bc835c87d75bdc01d84b10ab10d762e58f32868b14e429e8f91227e3b6a175c5cb0b863ccc8388f9085d357fc25383f326361cf20aec03902ba3e2417491791f063e447c584430a7201ca174cf8905d23e341f9815d0a46032c01c843f05d604cc7348e83007612bc20a87eb0fea1fdc3a296411c7611946af8f8b2f6e3b6a175c9a905d50c867c584651c750bae06585b32aee3e42174c15d09c226a415bc9690a5d0aa62e28f32851f19ac7c58039019245741878f950c321374b45428d8d923e02113c45102e905deb258f0482eb1d44b20415daa363e244d4850723023e2c22180730a7a14e476d8f9104164112076ca1514262862065c0cb1e66057407641738d823e020b8c6b91f2905be16f82e305d63dfc7158f5c82bb032c799815d11123ab2083c13d0272041c297415d81963ccc0b491571db503b60768e3a81e7034c27f808881db05d4756817902dd032e0b1803902ee38ec0658edb02ca221475640e789621d3a065c0cb02e63ab203bc03900ed032e0bb8e3b00de00e6be380391f1e022e2e18f90807300e435e8f94810f17147c840399f1203cc7c0831701da38ec02880e71d0600bc03c80f11e66032c22c96f90e7600e47c884df03de20e201cc0cb01e603b40738e8301e23ccc7c48e3b005e1164b7c80390e821e3439e90f90e7e05dc0288f81017602e40458f05038e07a416c8d770112021c1138b4926023e347bf84a505be0f9475684dd028a49e48f08f87009a3e2c1da868104f60fecbc386250c15022e39e90f90e763e240798f81062e03b471d805101ce3a0c017807901e23ccc065815d160220e47c381eb1db6042404584af1f1a160c45890c5038635dc1dc8f7e8117022c04482e303864a247bf415d89b23e342c1906480731d0c398873d21f21cfc7c083171c76014498f8f5d261200e48b182eb1d5a12bc0e181c7068a3e34782821302064c049ba84df1f2105560aa815d051e0a3415482bb22260cfc0b8428f851e213a0b8c15506f205c413b8b9485530a3c0b8945c851f05740aa837902e209dc146828f15ad05760ae828d05be05c400b815506f209dc15441718c7e05541bc828d05be05740b886b5056e55ac0169546856f5d540ae41718c7e05540b882b702aa) (q (ReplayFast.packedGroup 6 0x28e3a288172c49022e22084cf00df4da42a1877310024652009cf890146070c03783fb09d202ac0098f05014a3e440fa80451d5a03e40458e83019645dc3ae87690eea25440cf8edb0ade126c25f8f8f0b96029a051c08b1d0602ac02180a51f2200e405184bf068901be0458e830156010c0528f91008a3ab401c8f8b0a7201bc05184a5097e3e3c7c496f72d0a22b2037c0a51f223e2c0228ead00263c1407c80cb038601bc7c440ab814a3e4423b8e3b01ce034c06b828d1f1d029e8848f32814b02940458e83014e027c0228ead00263c1401c80cd038a02aa066c08b1d060294053809f1f1200e408680ab9e663a448c940a7808a3ab40458e83014a3e24295803f097e3e3c2298537094a004c78280f9019600e405380a1038645dc3b387f5083a17b413c804501163a0c05285371f1200e475680131e0a03e425284bf1f1e029c05081c3021a3ccc0aa80cb22ee1d8c3a095ff1c7600fc229852b0ece1fd420a83f5115a3e2c20e875d0eea169423b8e0b1eba17f42fd8f932076119c0cf81f903e23b6a053c0451d5a14ac01f84530196010c0258e3b1eba57fc39e87ed219210746659362814b13ac0228ead00263c1407c808b1d06032c01c8f89019a029c052954f0386007471d91771692126c3ae80ab0ade461a066c0451d5a3e2401f84eb00263c1407c807b01163a0c065803905be033400e80430096126c42d8e3b1eba15bc335805108b223547999193061e0b147bf823d057e1e8c39f872b2bfe01941f88f8f02823e2a066cf89028a13ac0228ead00263c1407c808b1d06032c01c80a3038645dc3ae8775021a3ccc066849f19e252e42b7819f015607c40f9875f1db63e1c71d838d22d504360228ead00263c1407c80cb22ee1d842e58f8f02f2082c09d40cd8cd6070c0a284eb1e0a011401c81df232608041628f7f233a3e1c7f48e5525c5021e00c836b24160282009c08b1d0600e40ac8f9109d6160c10380c90026070c9ba81bd004a0064013810d014246448f282c31fd20ca496f87a6802703347c7808b1d0605647c884eb0b063e2422980451d5a14ac01f82070072032406580871db603dc8bb875d0ece1e7c3fb87f512623e2c2db96e1094a1054009815d2f2e075c1ae415d8cd60c3c1d482d105823dfa043c08b1d0605647c888b103ae021c7994159819a0d12069ce3b01b2039a066c08b1d0611dc01c84bf019a3e4406981c3239238ec07380d526ce3cca069c159008a486c01c808b1d0612fc75680d329e23e240ab852b1591034e01c808b1d0603340698f9082b300e40458e83019a3e4441a80d383ae0aa2066c4bf0b06081c494972f004e00742f481c1014a44148f4408b81163ccc2e28f9102ba022c79985c51f22011475681cb002204ec10581790ec20682045c0451d5a022c71d80cd01a63c140e4816e81a711dc04581db2e063e42045c08b07f641040458f8909d201147568f8f002212c40e181c91e0a414476d80d320aa3e42069c0d309a214ec0ea408b9f123e2c0ac81f91db614f40228ead0422382c29583f1088608b41f5822f011608e49888f9309ba05c20accf8b008a3ab4065843f011613dc2348f891f2614ac11c8edb02fa09ec7c8853912821fe43fe90c910424d642b68f0500da056213dc17d1a6508e67c583f1008a3ab42958057042200dc03c80cb0072382c07b853d045a3e44100822f262210ac05886192bea24448bd926f0ed61dcc1ac8f7f0fda208c11e841929aa15b2117c52b006e1fe43f684150b3612d484d422d92a2418c4a0408b808a3ab47c7801103923c14b81808a83f305f403b41db9c7603340734141808a3ab425f93b50b6e486c82d846308ca3e247c991ab1c7614ac06b8f8105163d7471b85fb16b5039e7c68345008a3ab471d8031019600e427080e70a1e10fc032873b0fee1da440189511db613847c489411f16524c154866b0072457c18786ab1f2a137cb7f86a481cf01147568031019600e425284bf1d063e2422c81410386072c0e48f3326ce3c12008cf8f01a60114756803701963e24229852b2306039c3a580112e49075603c80451d5a032c01c80f703f24364afa830f0ed6496c87c93651e6506860228ead038a03e406591771f1105e60228ead01f207a43bc819f0ade13842e285b51f2105de065832b066e3e040568f8682770114756813b1c7603540b7cb491f1104ee0228edb1d5a03e40658f8922ee1d743b496112dc63e2a056c0db22a901be4a092eb22ed018601a96f8808b032c01c8179087e08bc7c4813b00c2070c02284a5097e3a0c01d81411c7611940378f8b1db614f405680890e961d1c3b684db2c963e440aed3371e0902b60bc822f019610fc03081c3008a129409d84bf1d063e2401d81411c7611947c5803900de3b6c29e80ad019e4c4479987fd03aa18b40bb4141ac8203348d7404580c2070c1178179087e032c0a08e83008a11a43638e3b1f0205bc4364045845e05740228f3311121b2449d9344808b3e24089815d02f208bc09d806102820684238803902ba01bc76d81eb1f1614f40228f8907e2015c0a08e83007601e4030813b02f2032c76993450256071c0ed917b01fa3c14043d337010d076e11c825b267e09f47ae41a19d06033c01d81c3087e055406584650b6e38ec2b796410b8a1cec39e8f910eea43e497d80891e0a) (ReplayFast.packedGroup 6 0x4a412d81748087010c0228ead1f1214ac0098f8d07e600fc008846500123ccc7c9845725ee3a0c25784150fd61da44a893831f21010e0228ead1f1214ac0098f8d07e600fc008846500123ccc06580390386010c0be8edb22f203dc25281270ece1b0c3fa8f9308ae1052021c01108ca01da008c0091e66011475680cb00860184008817d1f1214dc2958a0880233e2c71d8451008a3ab4008806100263e347c580cb118220043a280659622035c1464011802200247998043087e07e46ff401180ca002479981c300223a0c7c7804300e20364037407180263e340308f8b118220043a2806500123ccc0e180111d06010c0228ead01962c44037d1091c75019603080091e66010c0098f8d1f160fdc0228ead019600e48288e3b0062089c2288e831182436c3fe87ed1f122084456852b094a15b4a78814e80c33e2c29c8f9100c238ec7c584510086002479981fd237e3e3c0378f8880c30024799915700873e2c76d853d1db63e2c0218f91008a3ab41168f8880873b6c02180650ed643e43bb80610156070c04480711e0902260e180091e66011475681d720be3a0c7c0803701a20222038c0091e66080401c926f1efe011475680f7019606748cd83a922663e1a030cf8b00263e341fb84d51db6010c038842f00ca1dac40284830bb24cc4460843f00c2011475680f700ae01fc01c8e0b1f2a186c33685731eba00f4394823f011a15c478240ab80123ccc10080390465023602b80131f1a01fc0228ead01ee0fdc01e872900123ccc100803904660114756803d219243e40048f330196070c0eb81251d06097c04640a387725192032c0131f1a3e2c76d804300e2230421f83f709aa01840228ead01ee015c03f80cb00725a3c9b4964b2d020de47c88f051f0e15cc7ae803d00ca120c403872b047a0f8c7bf406580723fa4009806480e3011475680f700263e341fb84d5019600e43fc87fd100a18b4241968f26d2592cb4083791f223c147c38fe900cb0f8c96640619db63e2c0098f8d008a3ab40658e3b0062018496780711181018671d80431db63e2c0048f330a863e441008061237e37fa030c0451d5a00c40098f8d1f16135406580611f1e036440a806480df004c7c680cb2bfe0364051406180125c347994043808a3ab476d80f700263e347c584d500123ccc06584a500c23e3c7c484af1d06010c967806f014b5c347c840718ffa200431687451c8257d2021c0451d5a03dc0098f8d09aa002479980cb008647249bc81c31e0a07c4221853d22ee052c3ae406180263e342538f8880a312948bc40098b8a3e247c880131f1a002426a8f8b099a3e3c26c8f9500a2011475680611c7600c4b7c87410f1a1cf43f6873b0f3e02c426580390a560fcc20a84a5095e11ec23c8e8311aa3c14103926f0192441c7bf81771f02070c92f94f11eb901867c880131f1a002426a8f8b099a3e3c26c8f9500a2011475684651f1214ac030820b230218a4013930d1f263614036816080c30114756852b0422004c7c680cb1db6063407b807101a63a0a028c43f1f12115c02840099f1201847ca8009087e110c22b8f8b00a318a47c9400980c23e540558f8703da3e440098f8d00fe01147568039001238ec01880d500a20c6c93782071e0a07140b7400980c23e540558f871f22004c7c680451d5a00e40568009014a0c5418d8f8124de4bb41038f5d1e0a03e40e285c10d8e3e4c7c485fb07e65c1c20c87f50ecd00260098f8d008a3ab402980091db6033c7c78f890a56129c08440cf80ae3e2c0228ead08ca46047c4930d0a56256a056c0dd01b6033a052cf9100c23e5427980ab1f0e07b40098f8d00fe011475680390eb220e4398878b014a3a0c02180ad038607140508f0505be081c064832b06923e02056c1ed00263e3403f88390f16032c05685cb019f3e043608f8e814b07b40228ead0196072c05280ad02e501860308f8880a3014486096f880c302ac7c3832303da004c7c6807f008a3ab4065852b00c238ec06780530012015c76d8f8b01a63a0c0738109094e3e3c29b846512b504260098f8d07e60114756803f019610543f587f10fd21d8c24081270ade070c0e294771e09034e2578e10819f004c7c6807f01563e1c0f6832300c238ec0228ead01a6039c74180cf095e5a243a940e7887e4bda069c0131f1a01fc0558f8703da0c8c0308e3b008a3ab429580d301ba033c06d8f8f1d063e049cc8f9301ce1fac3fb8fd31f1611948238f5d0c2214dcb6840e780263e341f980451d5a14ac01f8419082a17ec252828b1eb9034e0098f8d00fe07b419180611c760fcc0228ead0a5600fc06587550ea647543b087ef21de1e2c20a84a5095e3a0c02191c92a9e070c16f80ad22ee3e04007928b22763dfa030c05108b20354860806081573e4410880131f1a011401c820d0b8213947fd8f7f1f120fcc0558e3b0326014422c80d500c21cec39f87e91fd23e54441848503d207ac2b78f051db643140849545235902ae7c8803901563fa47ca40cd81f23c12055cf91041a00e42e084e51ff63ee40098f8d1efe19c47c480391f0202ac234904b1eba497c3d4880926de49ca055cf7f063a004c7c686710d3201147568f890a563e4c22b80ab1f16119429b86871b0502ae7e986150ffd001e0038b010f69029e97b8e82814b011475681cb0021)))) (q (q (ReplayFast.packedGroup 6 0x26a442544198cca2e7220bc6930c6643b43f0871b06fb0fb4525909a85430d54abd83cd1ebe0a841be44158e2e43ec204c7c72d190716b1c81c52229035e0d780d687eb18ac29843f18356399c776908903ce1a121f7d1ab04ed0fae34a8408820f26d4bcf804d020d0f8e4f2855113d10e6e36b839380da1c421a2c013167a26d40be8ae325ea5c6215ac2b52879041e0838536844b08944fe8345250a27fc4f594490726276c05f8559079a59e4322864f1ea627ea1c9c177044a27f41a292850bba183c4f589ff00da51241a29285044a27f412c80bf0df242bc4d9855913c631243f1833f07250d164f589ff07c60e6c1a2817687c71954a24439b8df208944fe911b10e21efc0bb9427215e46944e1969106e2278c4ed82cb13e60d4cb1689b92a0a0f1c58491f5266a15621c9c87513850d762c885a9120508961128176868b09a4a24422593fe0d14112866b250a0d263468e52844b02fc1124345844a02fc4ff92852d5e5122112c17713fe27ac4d986ef0cd6000488d88712d6a27cc43d87e710f220dc4379027115222943e889e3002627e42ac9099267a0f4411243438d26166cba5432b8922317c9024329907a09a4b494321a63e512218dc223063d05f60be8b7280c31c14030430f8d2a354a175c4eb13950aa62d182a8820b04149d042e98bce4a0a171c5930a5908161028d2885b31ac4b8942c189f213f215fc6f112ad0ace382897c85531a5c25e428f87024432146c9b11dc50a2e377873484f708bc5a5425f8d1a37a212eccff156234e4120c221063d08fe036911a84734ec40dd422f8aa201ca116c69b24c5089e2ec8ebc81d701d40754209aa8a58b2103c15521d907f634792ac83f3359c71841f1a9e6004c95f41e99b2648220efc51924364b84af681d9241d076e1a68aac83ab0354b8241cbaa5e326a0e0d35115a506f668f89e9028e325a0d6d5bb279505be63d816f18e506862cd8f58833b09a45b8419384d64ad20b7c16f18b9051633586f51436051428b9320831f09a44e0418d8ba643ea0bec0131d5505e6319887082ef24244eb41758cc646aa058d2e10a32486c058920e82e75b0c8ed41718ce251720b7d2af28b9058612690bd06090576148871682b32e445f6883b07dd053eaa28276829704841f74145a8a6288209dc6911ca504e61b193ae824b257c60d40f7a8ae34c2068cc5d01a231ea073c5a301b31a5c39740318336194200fcbb307962f0a009c03101ee04ec009801b06c641cc06c89a901ce1302009c9a927fe00c435a815504ee04ec00d80910026130426386c30d7a1b248738c770096566c42e87e1003e38b43db8144803f41f49368124802704ec00e801b04ee00c44d493ff0d6a055401185a52c6e464483983530dd2004cacd872f10ba41fc44987d5003e0dc409c93e11881004ea6280130c1d05166b48cdf26964b4209dc0310d6a04ecb8c40f7892203dc5ee82d1161213020a0c6192f7504ee0118491091212348c896f12009004e13b93ad003e0e8404181390512004a09cc277194e338c60d8ba314fa1bd419f82211bb64f5a00fc27716422dec57e8b0d0d22007a094d65115fe2bac1358b1a824b09dc1d087d51ed63d9485d41098faa3dd207bc4912e8238d43438a81036a1aac8ae8b091e5103662c18022806300c406c80f7024a027c04e81090b02317a092d3f901ed04262c686eb2c2648da018c48901ee160c24881090d7e0d347f886c5041a3d8c98983c1031e0e8412682770cb6002401880828213042424680f70b06043483b802b013a534407384c8821b0c34182809d058e00aa084c0f7091a122401280192de2434207bcabb004613048fb80e78a0e4f2206ccbdd098a580c5568b0881af3bcc1e140d58bba5c7c13982752d46126401540d38a2a2b32068c86b28b9033e28c81ad149e47ec77640cd88ee1302065c195078e4c4a058c0490206076409c40ad85120022055c6f10d2a40ea053cad3084a2ac2052c09f0a263d32046c6fb17361882044ceed215901de04c830880e3498c1ab895d113e5b041e5869b0d421f040f48343048101be1e58cba80d31a648f7406580021cca030c33f00a30f347984045ae8a082200fca3d06aa2e64b369461003e2d82021ce7b147900e613b83a10023020cac78010806713c4273846a802b0054018cfd717d50046ad28fc480133e24021843f008a3ab400a8e3b006200440098f8d019614ac1748f8f08c6002439e80690d9224ea004c0451d5a14ac06580151c76004c7c683f30022010c018843f05d23e3c2318f9300663d740048f3300721fb48648415094a12bc74194f10386075c06691768087002479980431f1e018402880a480c33e2400a84591c7501460218f8f008a3ab400a8e3b019601940098f8d09ae01447c483f30e761fa42d4848080a3010c7c780110072014200ac0151f1e010e00880131f1a01147568f89007e114c2958f390ade0baa00ac01108ca138c0048f33002a3b6c0fe817d072500567c4801108ca00e402185731eba029c0228ead01ee014c29580131f1a0fcc01f807f019612bc030841b00de005439687310ec604a4134817480df004c7c683f3095e0114756852b007e018420d80f70196098c12e81290eca1cc40ba4061808a3ab407b80530a56004c7c683f3007e01fc06587f30fd61fc439887250ec6) (q (ReplayFast.packedGroup 6 0x15c648791d7122d14f603280d88a5b0e9c7ec452781b215444a943c9a93e4b8a166c6f1248104c649e81d512e503664ac80d9119601ec8ee877f211a04c41e489a082630364465895923ba1dfc87f853d12961e1442b87890b3a01fc03e801312ee04c44d282cd135e1a3c2b842cd92ee1dfc87f853d12961e143d8807900fa07542ee88fb0d2e51cc17c413181b2232c4ac91dd0efe43fc29e894b002625dc3c3859d0de21a4c44340d9924204c44d08527105e1f6406c93cf1295036629689af124204c44d085910dea0b3447d8527105a221c06c893900f201f41b185a92a620b2cb1689a5171e1a4c742809f12ed14b649081311342164437a8527105a221c346868f134a3ac44bb452780f60f26897899a8263248437a82cd11f60f244a5838f0a4e26bc09887e110a62174914815514de2692098c0d912720f244a59349078e0b3447d852712b2248431a90a3022622cc099813102aa3b5c2d295728793256449082cd11f601ec03e93cf0a5a511c3e9811304b21f8425989770b36479c3478693135e533c4d242cd92420b344d0895900f601fc03c807d11ba4f8c19f82652bd10b3603d807d12420b344a5944704ca2372166c9210dea256416f80d912721ad49a48977078e1a5c2cd949711b9036649080d911f60b344a583c902aa166c2c889771342027c5e343c980f601fc03e83c9135e4fc44d28eb112ee1a3cb2f89a10a7733c47cd43c9859a252c4ac838f0b062682166c95900f601f4166944712ee09642cd91e70d1e1a4c2df89ae81b3256406c894b0792577c46e40d985be005c06c859b0b2225dc49589a081b30b7c00b807b00fe01e403e80d91256268429d87c30f7a1ec484693c523ae2694537898e81b31bd44bb869701b22684af1907f25fa4f6412c8e251349036616f8017035e25dc34b82df06aa1bd406c909120fe044c9ec93a70b7f5c144d24583879a01ec03f93e32232572a2c0cfbf1e860f947d745718cf21b3c38b43859e8e172c7ef40e59e4a3c2c30e8f1e81c303241bc807b00fa39c47878fef01c203941c283831c3108060f09397040229d22b6ce6f0c3a196c73b4559a63223f229ed3cf124114eea2688dc8a5b48349e74527802625dc3478693135e07544d244fd94de0552273c39d0a5d10c61658ef51b4a079c343439d8dce147428c851b09364a3c1ce802a849f30845c2838f18a903b60d981f101da154421840ed849e15442cd8693036607c42f688df021615a4076974c8863237c2b489de849f06cc0f8802d0aa2237c2b48a0283e307c432a8b4683e307c434981552e9a093a0f8c02d14e5034e1c78d3f0b52034c3749290832717b413c40cf89fa139c293819300da1f2411f887110de214c81381f10a5a164461c80cf0a325174218810b187914b65d7819283e3064c3e4806d0a4e1be434a8ee7223d064e29381f1005a064c296859b19cd14b627e8527005a064c8b0851909ce3b9c135910f0f7a47cca04856913b1064e29381f10d2a14b429d8193181914ee34a86ef1102149c37c84fd27fa50241e99327187114b664393fd1839149e0f886950dde149c036852d0a7615446578c8e8a771bbc34a885d0a73224c3f096ca8a5b13f4273852700da00b4323852d2436042c54f452d8a4e01b401684fd09ce04cc2cd94ff0ad22772294c86f204e106a293c6f90e2221bc813887110a61a5488f942709ce07c427e859b0b22042c20d8c21184e30ac06785190a4e5172273c1f10df2139c34a81b300da1f2411f911f10de409c52b8a55083716fc99941f18df21a5420d81b300da1f240f8911e883713f416f801709fe106c03686470a5213f4085802d153e4ff433b45298836191c27e810b0aa231ba289c9911611106e34a84fd083602d227fc51920c2247c8fd900884ab031c12a44fd838e05543e493fd049d13e626084c9013629da273c1c3036601b434a942709ce099c036859d0e662c1a273c1c3036601b434a859d17d1137655e82211a89136e24d827c89af2ac465997671a71134632293d0899742243d583c0898b44f418644bf8742020c7478b55015a32fa24dc0290bd60b2424d44bd80564024b0944b5a99a09f2258cd451ada4f7ca12407180aa2a845488a690e0201c224ecc031fb2341c7b6449b8d0a438c344448d9b2a08946278cff04362ac2244cb41044228f2241c1191d41010e0218b4088f7451c7fc44798a52005a238c5d10c960dfa124c2452f91091e124824712fe41da237c5810a5d118e0aa804488b732e43618e5688a7116c22c84531cc9116e7ff845f1cb50c666f883191bf910763868f76851719a43538e4280cb11444cb845b0e46118c0e393c9083a0004b878065111a4d1c14586ad022609644b19345096609942e44463a7921a3c53992c90a0e199c21a40658002447c03293470df604849648dcc88b711444cb868d1401114629b846308a251742a8845b08de27d46f7446f82265ae45b44451883a0004228868d0169114623784630a6e044c20e800108e21a3c2a88113000236bca8d916502fa1142238d11f268e2f32237c46313ea116a231c53702261074000947125de4d1c346951f2f3e0964a19445b80023b4c22d86d92f3e096448a8537022650ca22dc9bb0d1a107472944519a325204636442f8e2a353220ec41d14da10ae4d48154883b055420dc59111be) (ReplayFast.packedGroup 6 0x1efc3d6807b00fe01e403e823b0006001412c837706e2044c36e921b001618fc17c857112e1002e03d807f11d618ac4794005800608ec06c80d510e6209c3df87ad0dde01e403e896302ae465c0028131278a23ac75f88f2800b13fc29e400381aa1efc293800304b20ddc08983710dba08ec3d6807900fa486c002800b11e6573446d400b904e1eb403d807f00f201f42bd87150b2e0be445a400594de09e2001c0d50a7a08ec3df800300365c148cb800b09222bd441387ad00f601fc03c807d0009002e3df9197104e1eb403d807f00f201f4b8a84c70092486c002c00b278a23cc00288b4801701ec03f899d118e00162cb857a80070354a8d87bf01aa160c11d8877109214f4310808d05a649fc29e8583011a0b4c0158fb706aa002c057807b00fe044c097810302020ddc90780b921ae5c5c05090e7278242fc05d80031dfe3abc70f8f1702d6018a001c101020614f406c800d000601ec33f86810c1e5604141870d0b7a01b432d899501c2039404580051e463b3c7908e211e32150c156806681171b5c36d808b0c450386293807b07120e4477d8f1b07ca3c4a045c00b00f603947638f071c2e3c2477b816b0115001630e8e1d1dfa3b2c0028f14817314f4169802b020648b403d807902da39cc33f8681074a39f41079581132a0e242b6408d86aa1b6c29e862901c202e473881031dda00ac307808d0505038629e807b00fe01f4788868902063bb205cc53d09165c14141808d005604bc08180a1217e0f1405c80e085070a0c06c462986aa1b6c06c962924fe0234141c02d126d023606c806d0a7a009415285eb2a1a27b414189950d320232310c0d901aa21bc81388771092209c3e987bf0a7a0dcc08996290c421b9c28e8fb713da0b4c152869905061944036950d132a1bec94686288ca3149c06c802d284624da310c0d50f7e517a2dfd1dd118d08ee293887b0fce1efc29e82cb0476399c496853d1576149ca9882cb04b20ddc1b8811306a6482c8f289b9078e0fa41089249047108ee29e87bf01aa0364437902704760e3c0ab825929a20dc41a9920b23ca06dc1e38fa70d322d0a11dc52701aa21ec3f387bf0a7a08ec12c8cb50b071bac1a9945e847714f43df80d92a6221cc413837125fa1b74098823b0aa225ba11dc0d90dde5a44349806d2bc624d2098c07b00fe25cc315899c81ab1f4c3c0853d0a4e03542c1813112da188449f8abb047626047588f568477036409880d512da00b4036858310f61f9c4bd890f104e1efc06c807b00fe08ec12c83711a9a1b742b8c7150af504c606a8583104e1e0429e80d900f601fc03c807d23ae04c433885bf133a15c42e191f1059600b4461806d013e4b543628e868b7f14f455d86510a7a2aec24896170b7d19c603f807b104e475c3e987810a7a01e44b8890b279e47c449e838f117519b64b8838f127a4f3c485423b8a7a036429385c3047600b2329c7d30a7a036403f807909222aec2fd86510b7e00b404f8e792b4e01b474b46518fa6149c03d807d0ca104c603f807b104e475c2c187d30ca617b429e890b12e24f3c098465380fe01ec41391d70f0201e47588653122e47c446146539e9614f22c1c1f10b060964331865305e701fc03d882723ae09643e987ad0a4e01e403e82f3067e233c46b88db279e004c2e446638f5a149c03c807d11de0bcc19f88d883e31eb4293807903e2198c47792d311b1198e0f887ad0a4e01e403e8653278a4b4c467465391d6238c03f807b104e475c47987d30f0214f403c93cf23e2239c49588b48b071e0406c807b00f2258c2c187ad0a4e01e403e8647121e573c46c464780f61f4c293807d244601fc03d882723ae03644b1853d0bba1e04293931d0c8e004c8ee88c28c8f16fc47f41f1904e1f4c293807b00fe01f44c0897323ae26740099223128d035643d87e701b21bbc25281f10c8e167c06a865312c6197e47b869710b9194e03f807b104e475c3e987bf0f5a1e04293807904b218fc47988e325fa4f3c8f8837711ca239c4a688b481ab01fc03d88270c8e475c25287d30ac6096406a45638a7a03644b18157133a0e3c2fd40d5894a1f4c3df853d0ac6035497e93cf126e54c449240d5904e1f4c29e852700fa246c47e85712042035447f45638ac61f4c29e852700f601f448d95310ca3488c47f456381b2191c03f807b104e475c3e987bf0f0214f403c93cf0ac647c41b883530ca226742fd838f118d194629e82752a620f8c2e188b902a64cfc05f4647894a1f4c3d6853d01b226044b182590c7e23bc48793cf2a6224fa31fc07900fa5b320f8c0d90c7e07c21e4c53d0596589c1c783c88c7f0364036880d0c361a4c43d87e70fa614f4293807b00f201f4911893f0c7e02d42d188bf071e18d447781130f5e243a31fc0d90d2621cc37795e312f518ae2ca857a8c53149c03d807f00fa567c4a3801327c62672312c0d90dfe1bf44994621a79e243a30dc07f00f21a4c91245bf8fa61e0403d8079279e16fa30cc93725fa246a2fdc91b279e251a2e1c8270fa601ec03f85710bf64f3c2e145fb904e1f4c49f93cf0ae1179e45e817c8b93239c41387bf0f5a01ec03f807900fa096417c83710e2a1a4434b86dd129224f42bd95bf092225122e1d1d7128915c603d807f0ae117067e8893e8b7f47c445c458391c623bc8f88eb11169))) (q (ReplayFast.packedGroup 6 0x2b45b5403185962a04905400d93e205dc37a8079143600c4510806300f628743468049001a164438b87e70f8e4ac44f08b0307c60d8c0c780e6809305dc37a8031144201ec50e868d00f2286c4db85970e2e1f9c006847b009212941f6831501424c2c37a87170f12022c6a440a182ee1bd40188a2100f628743468079143626dc2cb87170fce012423d83ed062a00342528789141e0464be0808ba8ce09a486f407b806201ec5038eb100fa3ac4083407b80f2286c2c88031144205dc37a868f08fa221c416901d1431018e0188a21139e05dc031801701160f8a031c1770dea00c451089cf0d2201e450d85910e2e1f9c050403180f60f8c03c8031279a281c0bb86f500c6578406082b9139e1a5c38b87b3298a287452e89c080c701ec1f18031140e020c03186930d2e2874a9889ce80c701ec1f180790062281c50d81770dea578c41f806302ee5124a988a1d015f192ca5f40638e0205dc37a807900624f3450d87170f66281caf1907f0cd6273c05794492ada4c9c1329501067e018c650835b06b21dec17a40af939e05dc37a8a0700f2286caf1883f279a287465e830f1a92103c0898537141d01ee03c8031279a281c0bb807b143a1a4c0c792b4806302bc1f18079143605dc07085dd243e02fc4db80d50062283a070c0af07c601e450d83cb01c226dc0cd85972b1a2862070c0af07c60f2c50e817700f2286c56e89cf197a1a542c892b4815f01e450d80af2eaa287407082cb139e32f434a80e506c6039e03c8a1b02ee1bd42c8956d1a921c5c44381130f8e20b4952824a81cb05dc37a89e10e0a0f3499340e1815e02e44e78079143a1a5407080e70d0a03941e383cd07820ef44f081a725b1039e50d86e70dd247ec1e18a0f032a55b4a5e40e580f2286c0bb86f50d320d72070ca1d015e02e44e795e10106399c84483c7056a270205cceb1157d02be0578a0f00f2286c4db859702ee02e44e780d5143a32f434a80d9a616352206acb3d0bba531490f860f237a08942ab823108f614b205cc0c10776020c1e380491d5250ba057c9b700f2286c0bb8515024202bc50e8fa5057a273c3f082cb0182020c2e88aa513c20d8c9e39505196a4ec422340af8a46177490f954880fb0e9c03e408b846e270203fc113014901e603c83e302ee1bd40098a0700fe166c04589cf0d2e1c5c3f3808d014311ec89589c0811b5d5400b408b80f20f8c0098a0700fe166c0bb86f503aa288434787170fce14ec0098a0703aa288434781770dea26dca7b83a713c201f425d846f2f7d01fe03c83e30026281c0bb86f5143a1a4c03f89cf011626dc2d1872f103633145078519171a09a4a1d408b802605dc1c7800c80ff287403c83e30026281c0bb826b00fe0dc41bb8353022620740bb826b0dea26dc08c973b01cd01fe0098a070d2605dc37a952c80f327040bb83cb06ae49344e78079140e2b744db829111365ce450c407980f21a3c3498a2100f6287203ec13d046211ec241407baeaa11ec18f8a1880f305dc1e58357249a273c2cd83cb163a05da033d1e505960f1c625973e80c71c044408bf1130a4234510869903d1014645581fc809327c423d83e8801b281c50e8a21009200345074049943a28843468a070b36288450c89a9028900360c78a36801733fcb0d8d38800b56dc7cb8082800703640018871047e0014468800311261f8429393e10b8a4b42002c0d90a4e000c438800b0dfe1c4432c86550a7a55c44ca85e3000a224c3f094232e421a648f488e902ea23da005c0d90aa224ca002c0050a4e03640018538800b000c43880d9223603b44a38645235614f2001c00301b208fc29e800b04b200140068e33270a018c06c804902ae0264312853d0a4e0e3c24d833907921a648018051125d0126216853c801b1f4c293807b001a01242ac88fe80930034005825900c6001400187d30f7e14f406c93cf127e249437f92bb0e22044ca4685fb005a06cc1ce8530801b000c3e980d907261bf448993cf1285002e00680490a7a00143df953100150126001823f01b1003600180d9001a1f4c3df852700f6012498c93cf11f90036006839280c7148c00280030a7a036432380630ca6170c11f842c80c701fc03d882723ae001440687d30a7a03640ab85630c3619b2002c0030f5a001403380630c7e07c433182f300f1019e12c80050006203406c86ef00ce01e40f8861b0b3e197a03cc0d9291a446c06c406784b20364477890f04d6446ca46898080c7000c3df80d911c64bf41b8839b11c9012647f92fd124900363e987bf00f601f436b83b306e223fa002c781001a000c06c8005019e012403189950df60e4c388864507dd018e3c0800d01b2001406794c5009316fc293400d801a000c06c80490aa2264a024c0d90926042c4ca400daeaa14f2005c0d901da1862002c52723ba22d2001c00301b2154448940038fa61eb429e807900fa4f3c001800511ce4f142fd85dd0b92183a002c00b000603543e9853d001a096400297050bf5001606a8003001600343e993cf000900363e993cf01b2148c41387bf0a7a01ec03f837706e24bf408986db0dba1b5c49285c100da17ec819871503be15ec4a2400b80061f4c9e780d5104e1efc03d807f00160ddc08989430afa486c4a2400b8fa64f3c00180d904b2258c2fd800584d2234a001c0d5104e) (q (ReplayFast.packedGroup 6 0x1f4054802106c6182413a8273037619843339237006a491417d8071007606fc8c68ee1080a282c27286f706da26a445081b7071a0b040c88fb4837f01f433397bf279100ee361803a83770bac7708022807700eca788e8e81d3371c6da88971af100eebe38586806b15ccbe3967a80431984038839104e60bec313807d0cce0e8413b8009051e008482592f70ae603a41568f4525723cfc91c81bf08823d02010c39100fa09dc330807104e60bec31383a100120a3c054827505be00840ed803b07c20834011863080430b7c1818e6b1e6e38a479f8035004100ee1d086670cc200ec5b182ad247222840df403b84ee19841d08009051e199c73f8e291e7e00ec0108f370d8e12740df82ac8043116401040a9815202ec3308667087601c403e849f27920e44139866719320a0c91a856681531984038839104e60bec313807d0cce53c405480c52aba127c15683d9155204e497f86f6815301c41c882fb29e2076c33385730cc209cc313807d04ea08cc0dd83a104ee0f8400484cb01520a3c17e8e291e6e0a9c17941bb80e20e4417d94f103b61adc03e86670cc203242d9802303760bf43638f5109ea009c21c41bb8d860e4403e860904e60d8c2d9802300e20beca7881db01920de411986670ae61adc330862709ea38fc21c86e3004e06ec989971d071a3a3c7d880650ad501f6a98839104b2199c330807d010608a41168cff0a9e347a116c8690e02498c4ae86990572390a114c2fb00fa29a46208c2f04420c7c639407d8cce01d62b2822e80e30e4474c807107221824af2407180ca01d4758866700e20d8c03e830f279101c633080831d6201c4080ca69188230bc5ed977a80e3198404186670c8a01c467f8d31112e347a038c6610106199c32280711a7235b444b8d5a815b1c0411640718722096475886610106199c3228071221e1f0c42495b504422b9c56980a70bb21c1c31140718722096488787bf0fc257ac33080831d620e4412c82df0912088403840759d620e4412c8661275a0e84004810100ea09dc041828f076602b46538c9706ae563c3e040ad85120d545a094b3166101d603a8661041d01d6333839104ea09cc08080750aba1594801938704f632a419a8cf680eb0e4433093ad0742199c04180ad0cc23ac41c893ad0742002414782d7020218243338d91045208c403a848d237a3f62080c8c900260e4433093ad07423ac43338277010601f40568c4502010ece60d828916190e6e009817d0046121c7b185b4861f004c08095a1004501f603e8b3d02fa5762056d5d3015a0dea147c30f0911095e147825687270d3cb4343918c1e1b9c297866727910e2669c8ab100e60884abe430f81060a24653822114f90bce5a08cd10b010ad615a80651d9a071ca168dc3299108ee758853a841f083c2a88082841f083c6e6855d0105083e11d8ded134e083a11dc23b010608fc43d87e710e21efc6ab8c6f0bda083c5b392a304d24624349868d06e2346c6d88df306a6004c1658cb5017254149e3951c82eb508c9f084df079a0d543f387c70e6e0f9c1f492fd20f2036c0f78174847703b4041420f98de083c6f68bf301061a5411d420f97e6020c637830f14de0e244b182591b621a5c56785a30dea0bcc667820f0e5d0e2618793150712333c8d28ed51d350e261878acf0dea08fc43887bf1bb6465c6f985dd05ae2b346f3430f8aba3732179d31523490ad616082b510e208fc44987e106c60bcc17cc1ab1f350bce0aa9531270e0bcc1e383bd05724ffc6d580831bc641643478bce85e70fa41108ac721e62b12160c2b526260f1c438823f112644446e842b586c654c4a6282b505820ae41799313078e0be46788e15123e1b8c3ce860e85f350ac9c38155061e1a3c42e86cf05f10c3e6d38ab30e021a6c110906685f3214c42e86750dea1a6c63242f385e6258c15a81af07210bce15a81b72a620bca160c2b506c654c41e181af036e0b04179c2752196019417942c1aa62258c1c442b586c60b0400c8275056a26e41e1830b013206ea15ac2b50b9e0b0413a8963263a0e4215ac2b9058209d44b1953110a60ad2160c2f9061e432c2e783632a62214c1c881ab05810e46a9883899b56378c9ff96b515910be6a6283632a620be2187d4c506c654c417982f9847e21bc81386ef05f20c3c38a8da11422368a187c85310ba495c6dc42f99b52373c6eb859514210bcea62885305e61b8c6d58de301064ffc347821910ba11dca77940d129d0bce1b186ed18d21bd46d58de305e6376429092370a3e1e7416384bd035e4002179c68f11150b061e182b9056b36ac6f181fd1bb1039613580e480930e8402442ad84ee12fa142d64f19b236fc63d42838a3645c20afc3a102bd092e009823680eb01d4307423ba5462d9a11bc27902ad08962f28c22841f41fc439839b06e1001e1508a7f0a7e0c9a001c003000d07c6001917a83d3000c142418f80060b020c4c00317bd05de0018c7082eb000c98b416d80064dca0b5c0030e4d059e001872c828b000c3ad40b3800602ca09ec0030ea504c6001872a825f000c3ca41198006430a083c16703120032024c0490105040626086c31655039ea4f96f081cb1a54ba240e18e0e0faa06ad40b1ac502865f280cf1ba5022e2ae8d0e80f7029485384b280f3195c5a7406387f6100c321404999a6) (ReplayFast.packedGroup 6 0xf341aa87010ba21bc494395791126225444d826f04c617e43df87b90f9a211c3f3861f257603ec90b83e907f205942a081eb03e1062637887170f8e217444987cb0e0217449be942325760f3490b93e121da52bc07d86a30d42059429f816c829f024c04c962d06c6551490597cb03563bb20a5c357086501cebc9821100e5050637c823f10de409c43887bf00da443c9998d2d00de07a413185ac82730c5406f816a81730b2c05c4123869a2a0a08cc1331d7503de37c81e8815b0efc1de89bd034e144a039c3cb0edd002e117800a80cf16840a5400b81ee34e462786f5015a0d8c0058d9512ce16440398ab10442046409192850b52019c6cf868d097639ec38b88871102426c0ca83d10fce20b438e93e307da11f40c4406781824d540334123815a03dc1b1800b1b2a001406088a30b52019a08ccbd31a7201cc55882210016365462786f504f609948958cad0fc21f946bc87bf104e20dca8090530dba13dc066c0cd25ad01ce0058d950b2203dc62786f5015a0d8c0398bd3017e16a4942869504d6221c3a6882d0dba1b5c8158109a40e4c9a039cc4f015a01cc06082cb2a620e2c05c928504f60d0c6bc4073801636542c880f71a72313c37a80ad1b3e0014942868d0b52221c416807308ee44842c2809f078e076c453898280e7002c6ca901900e503de6278cb30016365469c827b0b520a82074c02123560042056ccff001636546278d39015a2ac40cd84a0815b02fc627800b1b2a4a142c880ad01d235e2056c0ad17a6002c94280f702322ac207bcc4f0dea33fc6ca80730502217c99c40ad9a72313c67f83132bbe09ea005cc4f01ee2f4c2b7810903860504942869504d6002c1d48013035e04e400b9061015202b4091851915f1048e37a872f10361c5c3e3928512ce361409f90fb29c63c042eb85d501f2048c0d190d502cd04e600580130271002e07b8bd302824a141358cff221e1efc3f0800b04f5050605f81099a7203dc5e9827b04ca2ac437a833f19425b046bc801319fd03de62781091af203dc0a080bf02724a14074c69301d1050607b8cff06ae2ac40a7814100424ea469c831304425e720a0c0f7021235e455885a319fe4a140a082cc829f03dc0848d791562168c67f86f51b3e1a3c38b8141852234e2074ccff01d24ad209cc59b1af103de09c86f50212367c69c8141035e2d7407b89a9191503de2d281091af21a3c42e889327c232cc1b180f68283367c0029285021235e434786f51562168c397881b198a3614bdf85a501ee0d8c26b4139821235e40ea92850d260304041838f1562168c9198841015e09ea08ccc4f19fe2c0c69c41099a72004c67f807304ba2c0c62740f7802635e407b91e5077e2fd46cf819515621a3c69c8221189e1bd408d920329f6361207bc3c701ee247c1c440f78b6614649e440e984d209ea061c0df023102ee8d2837a815b3dec13f40a986d219ca038c6cd10b9016ea6e9386809329cc760403b84f2042201ac035000a00443778451007500d6002802100e21c4c01a805b0092531404180a907960d5c05694050f8101c6a8180050042531404181010dea01c495a80a984b21842038cd0b1a3e56cc1a3405b9a621a3c6854049a8ba310462e8c2f14d20f2c7d1403b82aa000411f896310e209643df885d007651743478a5b18423acc619403ba21e15749af403987962c72008c02128ea0044a62829a802300141d08277004253141ed80110e1e0ffc004808307b6563c0088fc52da6185c7e3403380ca00849ab8033018a00e421d918f004e47e201cc02100660c94041947501860a64106820b007605041d0839f0dc2182a019c03b000a0084a3a90ab0b6616ec8df80c709de13cc796823b053200cc37386e11caa471c1cf803880771ba40194005800a16cc0098021242600ec175858d036e012437486e10f3a1842024c1b700421834a9786f68077484cb378c5e800b0084002860a80670084305400580461b9c37486e10bbe176c00283bf077a0b0c019803b23f206dc0d88251027256ec024805b06022ee425f405b9a9600ee01986e9000a0ef416185db0bbe1b8437382510076012613b813900260db44b1403b804251d4bc480830872016c8a0839f2b6e0e84024955b09ad00ce374800505f20efa002c005004251d401d803310c24f22019c021006500ee37380230b0e0014a4f80c5078e1ba42ed802100762f2c27184c123f21b2c19c807104b2335c0d581030a6e0ad2038c5db12c6020cadb84b107ce1f7c8138b34807713d42828524800b1ba42ed86e10dce008c01094750eae557c2c3803b1fe21b2c00283d72b7611ca002c277000900ee3ab80b707b2053c002c29f000900d66a2868f1ad9008601082fb00fa01c41c882590cc200d423b806501060404a81803b0f861efc42b87e1015202ec10c80ad1a8902ee5738f0d1ad902a669882191a1500ee37a910f1a62299c685403585f60e44010807d00e2096433386610c8a00d44e985b3007602a47068fcf1fba02ec032808301a203a425692b48177019407b403b806a0bec1c8802100fa09643338661007610ec05d85732cc216cc054845300ca1132054c0652b6d00ee33393c907220e9c1398c99050648d201ac66718b5008603e83910c1209cc13a86670cc202a40108363248a06ec01a838722820ff420240358722))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4041823f10f61f9c14d408b80e202ec00b80bb011601c4041823f10e21bbc0aa975501420384067885d047607a400585491bc907a604180bb019e357411f887b0fce141ca638a8d0e120f1c5b640e181765d545fc85ed0106152c141408b80e2020c05d80e1011607a41b1829f019e0ab411d80ad078e459c44742ad810602ec0678363047e21c403686ef0c6621745ec9747054f0f1c056429f802e02ea14dcd611a462ff4b0d8b6e83d3022c038808303d22ef43e48c3883d3020c05d808b021601c437c829b11e22eb45fd81e917110a6e04180cf0115038653780ba814b21c43df8bf91aba348463a95c9221e0d5c0c4408b817629bc385808280e3020c070870b017601c407080830216022c14d80eb014a3582075c09f0246259408c912500162bd4be284c50cd203ac3608460814b02ec6918b0328b9022e0708083047e022c052829f10e218cc6dd40a58116020c11f886f204e1abc68297391b59022e0418d3f0d26458419e407181065c3c05d8071014a022c14dc0b906c60e6cb0b40a580e20384041823f10e20a6c150829f1b760294a2e42a1984e34149218d0e853f126c041806d0df20b2c33e962c8537020c2ae8dd280e30384038829a825f0f2cacf83b10db60d841af819f0efa4354418812f01661a9402b862280e302ec041823f10e21f4c3df806d0dde443c88a825902263b1414f807300e10a7e04180bb053e35743498d3e853f08fc43887d30f7e01b4039429b81c2020c11f886f204e21c43e9883d00da02ec63a8c3928ba31841e58739146617fc62a40e1810608fc437902710e21efc05d8eb1017e258c5358259050a038414d94df184d0a6e3df910f0117022c04141f586c649520ced11b10f61f9c437902710e21f4cb0f8d2d2f264ccc894806f03ea0c7406d84df2205038661c910f19d902969218dd68003020c05d80011bf6446ca4090af10e2044c12c87d3014a36dc9ed868f2831020e63d80831bfa0674070427b8d2643ec20482cc81c309ec0708dbd010637f43498c7b053652dc66c429b98f603846de80831bfa1a4c13d92b51a4a0a6c70180831bfa09ec63d80e11b7a1a4c6a48a37022614dc6ec429b853609ec0708dbd010637f434986f10596126cb1687a711c2358a14dc27b18f603846de80831bfa1a4c05d8bff04d61d3436d90fb081e376446f884a84f7038442c4083810609ec142d531000909ee63d808301c236f4692827b0d1e380c0108d63187e2abc9d4427b9a4a31ec04180e110b200e46b1408381760234070885905b6349413d80832986096495a8c7a84f7358c6928bff01c2216405d83cb017e29bc6ec86f3216e488470140e181c234946b183cb017609ec5ff8add18f509ee63d80e11a4a358c1e595df16e1038605d8eb11bfa0a6c05c8bff0d2a31ec135828501c237642ad800b04f6142414740e181763ac46fe829b01722ffc34a8c7b04d60a141b180ad07b20f5c5848a8d298e413ca6985eb2bc21a1494980830d3237ac04a80e1224a002a142cc7b050a358a14dc0bb002e0a66bd38017013e076c00e93350d92140c58492d5034e1004a2d81e320ae14bc616428599b24ef4142835505cd0a3e1b19545077a0efc16881a7019109ee2808b2280f701ec1784265881a002a0c4c87b0fce21c43e995eb22525b64acf4173aa4e009400d951b15da0b1c25e89b907e903fe322974a81ab062407f40bb817627dc6b140bb81aa02ec1329221295502ee06a826515b602ec69289ad2c9e380c0028bff0d2209ea06ad64f04ca2b6c1478dfd1c061a3473d89ad01aa0c5419c80bb1a4a5164b278adb0d1a39ec1e38c7b27ba20cc38b87c70f12174c110899f05be05cc15c91ef27e24ef41e8871b097617340ca920323b60474bc1428f84ca37f405d8d25051e2ffc56d829919b226246f5429986c62e846f5428f84ca26b456d964f0d2a09eeaf980d484cb02ec032827504f6099411f886f204e0a3c56a80cf149a58b491f8aca851f08fc43d87e721320f1cb168551050737940678bee84f7154468b427580ca09ce2ee921f00e909be00285e7068a26d409a9718817702ec5308c7b044209bc139826500da5e4a139d793056601b460b426f84420004bc940bb8176096488787bf0fc209cc88787bf0fc21ef481396ca817709bc88787c710f609d411f827704ca4c8ca46979f017509d6137910f0f7e1f84139cf0d15b509be1378adb04420c7c6f5426f84de352c03a426f84ca28d43e8823e84cb08b40d98cd482e70ef41e08353032a05cc1b8425d8cce352c283921f2592177451384c8847b19ac00080b50d1e2f6468280051b6d04ee335813a846f019411b815706c658b490583d9047108ee8b483310d2a2f62116c379036608b4824422f8bd60094169836901525c6c4bf422d86f208b4bb3837903664fac4d49436845b06cc98742298df23cc4b6091131ebe137c11e87dc84330c64570420b881e43ea0f8c40f082507ae278917c837f09a459841bb84d24d120d8c8010289068e4f380cf138d06461e590ec80a301446c041718c8a03920b6c519123d05961e585a90e2e40ec993835d0fb211dc36b8699075a472c0b8407b822601ea07dc6f30b5203ea07fc85d0e2e224c0ba40fb8a2a4a72003c2690e020c9c1448355079a03ec53f946b000e112484e86a30d42059407f816c81f7) (q (ReplayFast.packedGroup 6 0xeba0b5c02524fd045e57081211bbe044c38a89a30442045c3de87c50f7e423441b87e107d20fb418a921b000237c42d3901d225e153c2e684cd0332037c254816a822f2b840908ddf0226486c57082210002045c695819b221e09646f8963f0b4e145c41792f10fce1f6404083ed060e478a08bcae10242377c08b8a1d0b0605ca10dd7a50136002c2a78df084331c5417782ec83d70d8c1c7920b029e00040ca97c30432204a0ecc0a11be2444444d87e703b2428c50e41d9814237c4888889b0fce224c3e98c8107d208440ec8d2b030a587a0ecc0a11be2444444d87e707d208440ec80012906043e6f8958d032a425c08741d9814237c40ec83d9035e29d408741d986c64d241df80012906366a050c3c7194a0f3466f836326920efc1de8001290606540ec947d1be225ac8978699105e20b43f3888707da556405097a52b36084450e82d3271a477c82e41d983d651f40ec8881211a5afc6f841d983b2028665283cd19be0d8c0f380a11ea908663f087df104e409ca4e902a83ef16442d4932711021b54846902a83df1bd444041eb8b5637c20f4d12b16ed079e1e383cd2c5a337a0f2d4a71be10766aca8c04830b34ac3df92592229058e6c0938682bf395c236800a826b2b3400040c5818a01d46ad412d90e208fc07640c59ab603144f7813511be04d46ad812d1aaa04dc61b9387284e446c5dd8871107a1efc3e98853248634f412f8d5900fe02e4675407fa21e445412c807e826b356c0968d55026e30dc54b81b3047e21c43df8819026a026c9c38297050e02d209acd5b025a35540d9823f10e21efc41e8c37026e34f40ab869304b25d0a096cd5b018a28344f740c5818a04b46aa40c5826a29bc062413582c61532096cc371ab603140b180cf01da2eec11f88710f7e04d46ac812d0c82443c0898ceb0596053c64a8308826b356c076823f10e220f403681351c8d04de03680ec826b04b461b40c582c615340628074825b09a459c40c5952e026c0ab80c5036609dc9108d54818b096411f88710f7e403461b409b937e031404d80ed026a1b6204dc135001a04dc04d89a90002154c0964135826a14dc09b80c5224a439c86b90bf02bd04d628380c51352549cb4e813528fa14bc28881370136130423b81852f8a07640dfc0ed037d07661ed85b3000226b4ac7821920763fb42fb86b71fe5061626080c51352549cb4e81350b6614dca8d809b094641b465b846d030a09dcac78fc2826f29ac4d4809b018a237c2d9813507b604da09ac1352b6d04de1d2898d1f8504d607693ea813726a409a81370a12031429a930d0dce147404d927f03b2027c00b87090152079c4f641d983ca528438482d30ac1026e28488df013656240f181a7046904de09a89a915ea04dc062802903b2528416983f10151076604f81d90152005a09ac9a90b66000406281e9135a56dc0f581ef0a6e04d4a93852f13a21444b8c84770aea20b40fb947d110d07de117959a83df0e9423d82311e8d07ae06280e904b907a606280ed04ee48840dfc22d1409067e5b580ed16c9031628380c4825b31cc569821b1a3d031626480c522e6285c3328474818b237c29b812d0a5e04d437186eb018a294c28384c90982067c167867f0592439c85f93c1035a285a0cfc0c50a0e132429b81352a3604b446f8d75033e439c23681eb08e9067e0628537025a04d46ba86990a0e130423b84c90a5e1b8c37585110226546c4d488df15da2becaf08a17086a06146af88890c8a0e6472f9785078e193412481e9033e3ae40df891d070906fe88a83dd037e08620f4cab9135a4afcb578396833f00043de87c7211a21ec2ba823f2b6d031628380c511be449420c8bd0818b237c297951b0a6e26a4576819f0a0e130450b84a3030a357c06380c503ed067e4d495270a5e1bac37386e3052638f48b2415b8e92056c28e8534827b58b416582091fd2397209dcddd1cc504be97b88a081c344a4170959e80c30f3403095c31a39035655d81d48177053cbe140a583c25874184408385960ef486e949f066e4b8a038c6f501a9003e0a78e328003003c05d8083000209dcbaa870a80df0964a70400f810603b4000c0830002033c0078001010602ec09d84fd0002003c03782bb010601b46ae8d2d18e901be00780010d220b7c335808301760cf400b84fd1a4100060078083017601c405280011a423ac4af3823c8003029405d806f001e19ac041823f10e21efc070910f222a09640898ec512c60002070c083047e21bc813806d18725e4c2e29332814b003c041823f10e2214c41e806d00de02ec12f80710cd6029422882a0814b003c3468083047e21c4429883d00da01bc05d825f067a4584041833d0a5208fa038c06f0176003c335808307520d8c00280710e2a1a3411e80a18736022e04f81db06c6580c4c192d5098a069c1ec96fc80e30d8c041823f10de409c43888530176003c92b883d00da01c46fc825f153e0cf2038c0830e16003c33580830176042c0aa834880df003c33580bb00de005c5d6406f977a020c11f886f204e459c999400f810608fc43d87e710de409c43b884910e21f4c03683790df202ec0e18071011602845de88f1175a5e4c894806f266607bc18b80db09be04bc09e91030eee003c121819f2c1d0286041823f00e2022c05d80a12eaa033c05240a18116) (ReplayFast.packedGroup 6 0xdc468083532c5a0b2c1e38c4b1e562acc07bc38f0001034e03a815500da02d4016823f10de409c349868d01a604b461980ebae72314a069c0ad005a08fc0ab80f70d1a1a4c2b780eb05be052c069810b049e5172069c0ad270e350c0698ce682972d4c1c78b26821702b40168157047e21ec3f388710f7e09a4b5c837102260d4c31a95af164a054c085915d2f8a3e646ea40f7805a08fc43985ed0dde00040d28ebf0d1a03dc377823f10e63afc0168ef9005a2724096c23f10e21efc887967106ae06249cd410b9a125174b388b5281ef1a340568157047e0d8c00785a9252236a2075c02d02aa01b40758311120103ae1d38155015a00b411f887310e201b437780eb0cca1b14186830522e64a6419040eb9eea1cbc31985fd18a20ca45a640cd8872416cb3440c781820b2c104813d1cce10dc04bc48b0d52140c27a402d80ea05cc075802d047e21c43df8507012e41ec1b886dd000208fc43888270199025e0b9866b015a449404e80f7013603ac016823f10f61f9c43888190f7e01b412c8269012e0bfc73395e102aa409409681dd029628ac0008cb50216031a04bc02d015a44940b98259270a027407b8179012e00020bcc09b02aa03ac13480f7005a08fc43d87e702964e1c59b9099146105ce0b980f7013603ac016823f10e21efc41e806d1c8e10bc8878641151e0dc400986dd000200b41b1823f20ea03dc04d80eb005a08fc43888190f7e01b446681dd287d05ce07b809b01d600b411f887110e61bbc13481730d1a0554397417396be0af451d40978216025a0a5c6ef005a08fc43880f701d621742fe868d04d221bc8138827015a0af40a5851516fa28ea096c87b0fce28c49c387d10259052e12c887b0fce21c440c87bf057a52d45158a3b06de062465a8a28825b4e1c5948cb516bd03de93380ac812f025c06340eb81d6052c01680ad01ee1244009810b2cd22b7c063c791246e483c9028a990656471c85586e1018e09441cf40f7805a052c056823f10de409c07b83c72c5a04b4005809b1b91042e1648e3481d702b40a5802d00da03dc1e3962d01d615749c38739184503ae05685ed021603aa0a8d12f0001052e016823f10e25174346814b0856489a0a5c23f10e6000437791a682834574491412d825a537c2aa8c24825b155406240f7847e21bc813806d197642c4795869902e5033e2c3800081634e5c00040ad8162064c05881b3047e21c440c87bf019e01b405686ef02aa2174346814101ee29040ee8b7e81ef02c40d980cf015a08fc43886ef02aa2174346814110f61f9c07b8b811e1a28fa07bc0b1036608fc43887bf019e0d5c8879671057a062452140b1815a17b409687bf01da01b411f886f016203dc067814b03461a340a881791761068e07b8a00829702b43779759174a2e045e0938710ba1be40a540f7819e042c05880ed047e21bc8138873025a02b42f680f716fe2e040a8841b244d03de37780f71352469c00040f7815a17b4346863714f223e407b8bb081630794067812d015a02c43198ba681630794058866b01da08fc4379027025a068c3779543083621720f2c0ed03ca026c05680cf0cd615740a041e5819e02b40f285511755079697785ed0cd603b411f812d0f7e0d5c88796710312171a0d1c7bf02f30d5c8879189031102c607680cf047e05e45db40ad815a033c0f281a302aa166c2c8859d000213fc0588a46834717b405680ed019e07a410c81a300021a4c00989c50aa62f5a0d1c56f03461594005809b046d08660f48219000203b40f2836300da02b42f68569138a0a9c7954219815a17b435a8569138907a619e80ec83cb03b411f8871019e02b437781e51d4a15a44e641e5802e033c0f28ab4815b157405680cf245d02b605681938326079e0ab809b00e907962f6824a815b02b42ae85ed01da033c0aa806d047e0d8c05a90130d6a00045088be2815b04cc076801724360d8c2d995d503ca4c3405683d71612531c82794d3004a470c7f5848b012a3aea0f2c0ed047e21cc0008363019e1bbc8d387150d2628445eb41dd850e1684a9c41d98aa203120baccdb18fa05d46b241a5800208fc43986ef2bc60cf45998c850b265abc5a6418583fe3fd44ea4173952a00020a0d38700da2e1c47681410449028e18480a303b902860508d68822f40ec8a28984814332040508ae1030a377c0908117180a05cc000859726961e0a0c2c117180a05cc00080a115c21bd49a5821b254e076208bc0a103ca045c0c281a505962b840b980010cde4d2cbb39431104a337a0f2c185034a079c0b9800101422b842cb86f503c906966f881730002381c37a866f0a2e40f46e085471bbe066604d810f8a9e002a050c173000237c4337870301421c8444d87e707d20844a41810f214600320c2c1731a5632941ab8df10cde1c0cbb087210672224c3df87d3221e567c12c82b905c20c146024173830a0ea40b98ae113464d2ca848199078e0f341e883cf19be0d8c6f88c81034a07a400981172f4906962d587030ade1bd49ee909b130a1c5c3f0943709a61f1c1f6921b022a037c08980b3034a480a0f4c17315c208640098c91180907663f081e8833305cc9a583e90fbe409c129418582e634ac6f8934b063d05ce6f88d69190202840ec91110b56337c44983552cba1efc3e982112576044c74f8d2b030a))) (q (ReplayFast.packedGroup 6 0x329a0cbc0191785064e00c8c0a8313006469841758032342a0b9c0191765056e00c8c9682af006468a415380322e8a0a6c019154104de00c8a90826b0064598412f80322d52096c01917ed04a600c8b6a821700645c840ed803229a206ac019161902d600c8b2080eb0064569407380322d82036c0191315019600c8b7a80c754fc000405d8a32000200cc2750031013e16286ab25c5006602e801903b100b62d580c4803300b4a2883cb016a0d5c00c87cb0fc221c411f90a1026d00661e580d500320b7c03180650cd602d401687bf0fa6443c03982af00da193c1148cda803303b403a801900c602d4016804f0216349c63e835707a649346b2410b809e03b403a8019016a00b4ab88f6910e23e84614404f80ea013c00c8063016a00b460c8c930252336c32790ae81db01d4027801900c602d40168607180101d602780ed01a9013e06a80652eaa08fc43887bf016a0174027810a80bb00b400c8a24809f08fc43d87e710e21efc03680650cd602d4016961b171623d40b9401980ca09cc027801900c602d4016805d04f20e8403a92991ece002488d886f10f6409c2a881750512333203ac075009e017400c806501aa0e8413c8063016a04b437586e50dd2258434286b724a104b61de90dd07860a74a4f8337035606bc152931f24a24b8c23484f880bb019406a8019009e433c02e82d106a25bbc7158e27016a0e843628e3880bb006402790cf201e0d440328e2701aa02d41de83c104f21ba40d786850d124a4c2dc86bb0d825bec07782a2809f006403a80d500ca0b2c027834d21ba0e3c05c86e92e3e47a42db86bb0d8211aa027c2cb25aa4e1403b838f09b5006611f8871104e03541b1806500ea018c05a802d025a04bc94c82d305a200640d78bf51c8a0f1c1ec888f0b4a29942c5805d21ca125c8dc8fef009e44d498f40198032018c016806501aa01d411f8871104e04b4097929906c64fac44783c7077e06540d3813523f64db446f815a803300b4032806301aa01d411f8871104e04b400c812f05a64a641b193eb111e0f1c1df8195034e04d414a953c803300b403280d50032009c38493eb078e223a097c23f10f61f9c4388827005a01941b180d5016a0f0c1de8195035606bc1e3800119761a6434286871aea1b9c23b91fb23ae2f9ca1e9386825b0d8c1c782cb029e482c0009505278e5f0c0ca8ff10d521a1c553847727b647fa06ac06504e606fc0a9814d047e00b406a812d0a963462096c23f01aa21c43df812f005a575c0968a9a82a706fc11f88710f7e00b4097814d02a633bc887825902ae05e604d886882a708fc0a9812e825b08fc43887bf00da04bc09682df00ca19ac05a802d118a2a2c0b9d10f04b606720a9c86f204e00b40cb802d04e1053603281bf025a58b41e382cb047e21ec3f3802d19761a64be287a706720f9c824413780c602d4016957119b504be016945100ca04b403ec07d235504b60968275026d04b613a827903cd018e097806300ea019405a814d025a055c1d095e10c7a19941268b0b2ed241ba096c12d298a09e20a6d4c5026f00b4a1b4135800205549f585772d7e372a096c07500ca04b431e812fa98a00b403a809b286d04b603286a7298a00b403180652f8a04b4116848f0e4504b60168a0481ab00b49c38c63026e2b0a031d4c5047e21c43df813506c6018c03286a72f4200041a986eb10de409c01680d506e630ec61485a92665035601681130a6a50da031c13506c608fc43d87e710e21f4c3df806d298a02d401686ef01aa018c13c815710ba04b4a51406380ca04d4031812f06c65784162953b0d4e1c34036814d260e3f9c7e287a50e363f8a0a6c66500e904be03296690d4e04d438685e307020532031c065026a59a4353836506c60d4c375823f10f61f9c43887bf0e1a53140b98157025e0e049a180630d8a241c04c830c825f1c340a9812e82e700b412c827d06e23b4461d8c2914c657aa097c0652cd21a9c09a836706ca055c1868093013240946ea83fb092a18f4287812f0015054e03295e10d4e531469d86c505fe055c983973303c206a47f8414da686190c332905a81ab04d41b1823f10de409ca6280d4826b0194a62802d026a1c8c2f1870d0dda144411f8871104e00b40a6800127b659a423b93eb0ae904d609a806482970b2414582e8826b178c38686ed0a2208fc6d98134826f1f44688412d805a042c039961b1715042e0168bbf2b9230ea06ac02d0b362d5c20d8d40816b04dc09680b502160354002410b826e02d40968005000216a4bd6869902a651ea05ac0b5021604dc2ae85650016026c7588a30816b04dc096808d021604dc5558a23145e1a5c05a410b80ea052c0858137289227d42ae94408217070c085813682a719148d5414b826e167405ad315016904de0169084825b00b413a8b2d025a21bc8138b652e722cea096c23f0aa2067a085c25d00e903b6baa8276805b03b411f88710c6600b2075d265120d034e08980ada4360002016c0ad005a154469e40ad826e00b488d886f204e019433580ad01d6446cb388357031242ba056c0ad005a2c4a056c065026e00b406980ad01da58b41e383dd0d325f140858f2b0001042e1b184ff006253440ab40d381da1574036823f10e220f406982591c8e02b401693870c6608fc43887bf10f601b46288da9221e) (q (ReplayFast.packedGroup 6 0x38c0c283092f86096415c8065000a00642e9868d28fa01647d591ef0c8a47b202cc01d02a900be0a3801503fe016405d82352afe038cbe18309076a0a1402f806b2f8e01940e180232a4600040bb843f05063f747ef8e511d2611fc23e802f01e502ee82b949f017600540ff822b050a415ca4f836300d60164032805f02a205bc9ea800105063f7423e804882ef002c09f8fcd08be392a0b7c0190b4a3fa427786cb0c8a05b4450800a82db06b48ba820e82a3464c38c406b81720e6cad3405983fe1e6482b82850032060400a8537279201ac02c81510cca083c35b976b03ae46a48db929900121eec0dd81c682a311ac02cc46702f500560ff80f1046a08cc00a80590302051cadd9218828f0a140a3405983fe03c41198015050a01640a3c32f03b60c1403b81d7236d01660ff95bb161203c48bc8e4d0015005600a81ff04220f7c8fe8333060a0964361893b2dce0354ada8134802b07fc0788233239a0f7c8fe87cf06664b54182887f209601642328015041d0436ba292b50c9604d203cc079025d007600e85a52f7e0a0a00ec065134e51f400c868d00be01bc09c824d10ce215c2e989a9000251a42d9810d03fa11f481e801b003a0ae47ee8511246a14cc62c83a48273093442e8893110e20dc38b87e703d20ad410c822522b644442d583ed0d3a0f442a781390b990436032824d10ba224c443882d00020a0c0b7810d044a031403a81fd27c239ec15c8243078e4f1c265410d80020194443882d0e5e145c957954102ee08c2037c05f002616cc01184c7013a13043649003004a00a4123810c80bf017c03780ff80260a62037c05f134e019400c947d00de01ee04d800b00ca01ec2a7823e80f7027c03d823d07963ba418f97390672084444987d3014901ee346807b04b24ad42c8807f93520002037c5d30d1a077411d80c50e0616ac037827100fe224c2d7820f01fe443c1d5911481ff027c3de907f0afe469c288800123f65a941009515074501fe3df87d300fd01be1ab85ab0e064444a22929d112a0ae42888ce52a1d017e03289a700321a34a3e80ff00be01bc0a3819d047603142cd94a8828f01bc0a3823d02a208fa0a3c06f0366051c0ad97390c66224a0a3c59b00e101be1388229043205d411282310b5655ec774806f2889017e07f8065134e0064346814702da08a411282310b560f341aa80712cba017c1288211001a06bc84b416d828e03fc4d3801928fa0194346859b02da08f4038824282db05b4bb48553001905b60328001050645620a3c0ff130e01944d380190ba651f410c81dd033a03142cd835502da051c00082970c05051e67881af277e5da410080e7235a00341d283c1028e0c0476c416d818a16ac32286c522ea083c332886881ff01944d380190ba61a34a3e80ff02da064c4d3947d00ca006434685d301fe068c0d981a90e061914032868d0b3616ac1a182ad21ed064e4d3947d00ca006434685d301fe064c0d181a50367076411487030b3616ac97241a580ca269c00c947d0d1a174c07f8193034606940d4c17507965ce4542831e834b166c03289a7003251f434685d301fe064c0d18039110e0af44168347255e1a6420b800104465da400641a38d1a08640ee823b0b364c2c3eb4193934e51f403280190d1a174c07f816d86c605b4000828304a205dc0c4c00100ca05bc114882b105a1c0c23e885711321c8492a867882ef07bc813908d2222032c89740ff80ca089411e80c50b36219c0f78857211a00e411f836302da0004141825f03fa48ac2bc406581fe01940d9817715a208840d1831f000a06220bbc0ff14de50b207fd42d01fe064c10d40ff803201940d9869328ba03fc0c481518796166c58e40ff81fe2b440d981a30e061a4c37882a30b3643dc0f78071078e42340d49313269206540a840ff8de21a4c0d985a310ba20cc16687e70346019416f81a50546088473d83470b9a0fb41e8869909ee05dc19c80ff0d950196a1680650327026ca3f4065a8ba06cc16d8ad10326088412986f527ba1f84895806485b7064c0d9801703120f2c0d9945d2bbe0192168c701285e0cb444942cf84421e0a050c8930e41006600c80a0859300641d942c580325ef2161c01927150b0600c93708077006401d405b8032016a080c01902010af600c9592820f0064083412580320492006c01900190aee00c84888087006402142b5803213720b7c01902dd070600c81c0837b00640de40d1803203420acc01902b1007e00c801e814f006405342b380323432157c0190fa90ab600c8e8c854f0064ae842a580322e62151c0191f3d0a8600c9506853f0064b4b429b80323d5214bc01927bd0a5600c93aa85270064772413f803204fa144c01919e50a1e00c899885070064adb42778032566a13ac0192f4909ce00c96dc84e30064ac7425f803248ea12ec0192b8d096e00c95b2823f006408f4253803252b2128c01910b1093e00c89ac849b0064a81424b80322552124c0191ba1090e00c8cd2847f006468f423d803231ca11dc01919e908de00c8daa8463006465f422d80322f82114c01918b9089600c8db4843700646e34219803235120f4c01912e9079e00c8abc83cb006452841dd803231020ecc019185d06fe00c8c1a836700646b641a98032338a0d2c0191355068e00c8df6833f006432e419d8032) (ReplayFast.packedGroup 6 0xe52004d5e1041e004c04d80090016011c063825901d200642e886490172093c7d54007801e009c003809b1cce011c00480c701d202e4117801503b6437437584b4802b08bc04e802b24fe040c0434009869e4982003c3c7000e0d8ca9880190d26086411285ab174207ac0f34007804e578410783a1053a002402a82c901d200643498219025e001c118400f804e0f1c034801500f25784b82820f0032020c349821903d208dc114812f016a001c00782308107009c03c95e1041e0054b82830506724ffc0348155078e024c044838f0105022600c93ff02aa010c32582bf00b1020e01380792bc2083c00a970500321744182834d078e003c04190dc80f30014034829b004e0054182830b01020d341a78339011201e486e80e70dd60edc011858e80f3551403c82eb01ad022603280050032174c034829b004e0054182830b01020d3419c83c70106437403c8289000205541418027078e001403480650032174c04183c3032a15dc4168899002a0c141a690dd0b6651a418580a301321afc362936b07060e1c78e8b3481074ffc1a98363011101ae27d800a802b01a401383c7002a01f4af0820f003217440358693043208dc1148701016a0e3c00080fb0b520d4c0f58082816b086415a86df03cd01aeaf0820f0032174412c93ff02aa02d4035821904164e1a05ac5d102aa0a7c87d406babc2083c38085d104b205540f78fab0e2e40a48138699285e47a400086e9071e312c51c4015878e01a412c8065000a0a6c0268015035e41dc7bd827c802b0054102806a812740fc10c4015878e01a412c8065000a0a6c0268027002a0f0c04980991981028e1b58a7a809b00649ff8155009a28dc02c4093800a0da413e408980020a0c08f8987253901ae0008065000a00642e98069053609640aa802707860654141811f00d615dc81c818880d70004141822503e20922034c013004e0054034945b25aa0814364806a80d34f2428380690112001400993b1120a091c0be802b013a130a044c06900ca001400c85d30d1a4ffc009800102aa009c1e3830506160ce404080590a2a01e40448353207e40dc382819c81130d3486e4079a7fe05541e3836307861c5c81f81950f12053413981d080d3009c0348393085a0f640a0820880d34f240138e67002a01a437586e50dd20d8c1b581050d0a5f2c95c8f9d066e46d403bc3a1020d01a69108013137208e41e140478726031c2164027808e009c17f82cb076a0e6cb01404f843239ec0f34047804e0bfc1dc801503c20b2c002829b004e0ce41e3947d049a217481f8893008b44440624027859601941dc82b9078e009c0058069000a0064a3e829b0ba601140008047049a01342058e2327e24e4434c84770c8a1b2c5ee9608808f011400080690772005402781e0808b0b2c0348005053651f400c80270016019416382b9002a0f1c2b7825100ee006403282b9008e0c34040804500f208a203bc56f04a25b1c0264069804e002c16583b9002a0f1ca2d8065000a01bc00c868d28fa156c02cd3871cf653aa027c2cb076a0b1c1dc832f1c2a33c4049809916ba12f4922820d019213ac2778404809b0ad48768218808b174c346847d03fa102c405402785960ed4013850707361302013c2cb00ca001400c85d30d1a51f41dc832f0572009c022824d00ca0f1c8f792150d321b2c28688af16ba000414b847d056a43b2022c0270596019400280190ba61a34a3e82c7065e0ae400a804700be055402283d92b7601a4365404582c20e84928802f808a0352013c2cb000a0b1c00a8027005e011e180827d009a028a017c0270cca4a6410782cb00ca001400c868d058e0ee4197805f02aa00bc1ec832507420024164804504d24c7c23387ba808b02d403896e6805f0c3404c8645000a00640718064804f1994107864505960014a3e801905720f1c12680650d1a010c0228bcf04d22f6a00ac1ff002a403c01781ff002a0d341a78027019208441e39303050a011c00c947d03ba019402f868d040d00be0ff8015069a0d3c01380c906720f1c981802f008f0d8c165915d24165f2c007868703563bb402384e109d2057a017c2850032019402f868d02aa0aac02d4027ac2a00560ff801500ee005401381ff005e02ec3228019226647f496a83050f4e0964be2829b00be118a017c015004e006437881ff239a1b0c8fe83db19624b5418281d704b21e9c4828d372f8a52ec107829b00be582406881550219005600a83a7002a013c18483b9005e060c0f1404f809e0f5c00a802f004e00640ff80931fde053c0eb8099013e08d4032805f2352061c1638059011211d432280e38d6e05b42d2906b050502260aa8019001604fc268846080b356ec271845b0015013e1d08014805f07fc7488233141603c402c4027850a008400a81ff017603c411a8233030605fc75891cd017e0f7c1ed87cf196247e419992df070e075c0138cf1022200cc31d843d05063e5c107401583fe005401780bb004207fc017804f00ef3a441ef404f81c6013c0ff802f19620f7cae2805f00ee3cbc0b5808881c700bc0ff83df23fa4b54748404f805e013c03bc1ff07be47f403b8e90809f055400c81ff002a00bc1ed80bb0c8a57c41ef91fd2b8a1f3c748830504b24cbc03280891582013a05dd1330d9500be00a81ff005e3a441198a0b00b3)))) (q (q (ReplayFast.packedGroup 6 0x1b2c1d2802f203e18bc938402fa63e00ba064c0c9232607fca0880008117022c05c80d082db4074062416b813a017406880a923f602e482740ff8ba61a34378872f27e211f41188a59044903de07f8285003203dc03285d302d602743788287000e0efc02f86eb02aa034423b908a81ef03dc0b5c16b02da0b2c00383c082db03fc2c8816b050a00640328287000e4c4c002816d08fa0864038823082db174c378908a82d70654142801901fe05ac2d4816d050e017ca5e823682db16a400380c11dea589c10784770d321c0433d93e282d70a1400c86930b22001c0b580652c4e001434c871d03dd05ae14280190d2616440b5908d03de00120b5c47d27c5035e04e80d681ff001c1dd80fe82cf001c1dd806e82cb4824032416184ca00620afc9051d6d054631c820e829f0154433814f101e12dc004414f80aa1bc44338147101e08a408582a901d9051e3788414828300641348005055d024623b9669041d018606a80610032199ca4d4061800a042c0ee833f00221bc41338141276e1804963820f0b9e1a9caf0866500c20ae401881bf1a3a40bc11483c7079601549c682d903b21c24048828e82830014085826703ba0cfc00888430fce1eccb0d9721287a0bd40ec81f5037d04fe60880d4827b031c06b40a38fc2028a097c43f0851047e21f8426823710fc0cf400b8842002a088c42300150436220800a820f112c005410588aa002a080c45d001503ee227800a81eb195c00540f3888a002a074c4430015039e22b800a81c7109400540018b12000206bc58b000103462c680008197163c00040c78922000205ec497000102ee0da80008173126400040b5836e000204ec1af0001022e28f800080a310440c740138b224af2002c0130d32013400280072c4d01360ee808b28fa0764026809d0002014402a859b112208a2028c08b28fa07740ec94290796004402890f6813b0f2c0088591264e1b5405a404d83b20134045947d0022217444981dd0796444411e4013802600042c881dd011651f4008835d11020f1c1e683cb0e3a06fc51681d88027022ca3e8011013a0194a1480130452014444880551309004e2cd809d00ca50a40ee808b28fa00640088633002502760ee808b28fa0044335800503b20f2c02694292051013616f8055009a0552009c0132051022e04595310009022e04593ff013a00440ee81b30479022e0ec81dd14de03b4110808a816b0594451409d816a3ac407680550022269c00281dd27fe076411081908023004404e810b0d2a006405ad2212935028e89580d4813b07740088051013a5d9c0df80a3000e58b2051c09d04420764045c31f0479004604e81c300ca1a44346810b0032001400880210116072c080852106ce44c4107409d81da028c04e806481471a3c34682291d62006204ec1dd01da027400c86950d26042c11481230172027c44881d912ca000402880a3289e0464006831b0479028e04f87150a2a4f940449057291d0276076809994de071a045c0010e2a07640ee83cb01ea08f2044c577105e20b43ec889918f101462d5823c809f1bd4a6282bd04b6228c4c2404d80be042a009c893011100160328005003251f434685d300a201544338857009a0ae4009800103fa08a403781c68027014402a80050032019402682b91c461a64a3e868d10ce210407681dd0026013c00e8221289e4ba43228416809b51f400c868d00aa221c3c3885d112603b40ee800707820ef40ca8363037e1c141e693e10b4a1c64993800123ee004c0268259282e476a028c1dd000e0074a278099017a000402883c1077a06541b19533037d01460038099017a00040ee801d289e11e403280050032174c15c899100a206fc38283cd01f6565c1a981952df901460038099017a000400e944f00ca001400c85d32626022c0ca805104510266003847900ca001400c85d30d1a11dc0be802308060fec2d29337283e0efc1e09313041e1b944c881bf24e21c1487e4093a2b608f2044c3c70796508c0ec962d037d021e2ca86d08107480c0658e7a80f308a40f3805504320ad43c1404f8452079c027823104322624112404f8432079c02a82b5009e08b43c181130242486c11b4069a25604ba027c04f0032075401a404f86c617b403c81e70dea0ad403482370236065498983c7009d01a61b185ed00f21bd402a85190e5e01a45c64079853609d400391e480d309a4097405580aa093c126815505ae019428c853502261c5400994c505260ac41078477113a215483f911505410156126824f002600641268155049e0a4c15282a10136002c32b8f0303be0192025c1e50442065a023c62d02cd00c6205800a804f0abc87d401580161b2c7b881f9054e18bc98f400fabc2083a004c22904d608b2003c00f003a009c007800700125784107801507b20d8c1e19531032a00642e880312f8638cc1a78ff1252e096409e929322ba17a434393ef08ee125c0008251050615e47cb88290c8a4eea018c027001e001c004801506c654c400c86f107860f5c1ec83c7029e51bc8e483030096011c0db8031229635d4122971d0d6e24ec0214047801e009c0038009002a053ca37953107ae0f64a8e4015804e003c0038009293e4ae40738015008e0e3c15b8430808f53c4a374015801e527c01380070012076c71990dd0dd20edc344939701d2) (q (ReplayFast.packedGroup 6 0x1948fc93232412462c09583010d521aac75d40778a2a1c4c01094c505a2083a013c19b004d01be0ca85a50b5204f201bc03700321a54161806f000e0a52037c00700ee0314041806f0021020e581801080ef001c2a3938704ba0c7cb9c8ee904220884449833929d61f4c04f80a480db257417296c0806f3ac401b801100da01be11f807504924384062406d8a8e53ac0ab8241270d00de01b80650d22001c16140598a8e04b201bd221279100a609082ce804700a4000401d844204da000c0d110b60002003c08d050a01dc032800701ee0154002801d0dd60efc0ca8ecd00321a3437887170f1200dc1249495018900761428077003a023407b80231d9901062a38074804703dc02a801900ca00dc06280650d1a1bc407b80550e2e1e2400285d300e2088402085a50046032c0ca975b0491010611080f700aa0014003909b0082048404182c08083088407b80550e2e1e243f3800505be01b4a4283632626020c1f690ed077a065408e831507a20ae40e79783242900de00c868d0de21c5c3f38881204e16ac8ad85af0d32083c02d93c9044219941be401d806e059c00e4037803a001c0448363077a0ae407b8055050a006403b80650d1a01bc0ca8e230d3e1bc444388370e2e1e24440908d094a0b7c0b1804129d601b4047805923b608841e880372726414a020c0f700aa0a1400c807700ca1a3403781950de222048468d80803b001c0448363077a0ae40378195050a006403b80650d1a1bc407b805505be021c10c87170e5e388c3c4881b0d3a1a7c002801d03d2079c02a803b046e0b8c0e681d11a920104109821d10f9021e3468086811f53ac9019386811301bc0ca8285003201dc032868d0de203dc02a8005011a022438b85a90f8e4fd4633408d80ee0072037c07700ca001c142801901ee015498983c1000a0ae4046806f01fd023607b8055050a006403b80650d1a001c9898005077e0d4c37887170f8e0dcc044c055024a01c41394077800e0a1407b82cb2c5a3bd4b1391e507821aa437586e506d60234047808903f6080c05d815f1cce3e7403b4089ac4e1aa48ae8ff101125f0a047c2cb2a2d0236060820f000e58b438091e506d6589c34c80f7000a3bd4046842d2595023608986e506a61bac12c90a906ea02e43de85a9248d022616583bd06d60f0477a80b7011e591c05c900880d7019485b820e807708dc09081e6805f0634032402982064ca4a2a8142804f16442d480892f32009636a80a0803703dc0468014802f1bd438b8cc718cd00560128af101ee005400d806b002e00ec00c8695005e024c01386950de200a2049c02f0036006406b829e8053221c41680c8804b03dc00b80290036005401280930dca0d8c80485e32bc259a4353899107f649c2049c0f70076006434a8017003601ac0148015004a09fc42285a900321bc415796691ee611dc1d0903b0a2203aa014c20f003601ac07b80170076006434a86f1002a221c4168025012600bc28a8701258a36041a98108804b009401485eb0139024e00d806b003200ec07b8017209e17a40498fb71eb1024e00d806b003200ec07b80152836224c34a86f1110e20b400b80930b521a643418477203208f200dc0150b52006c017851502aa03dc00b803b00321a54378809516ea59a204ac20f003600bc0aa8019007611c405e80d48037026c00a80f7002e21140788c15012e026c07b801715ea006c2f580a905a6069c1f895052526025408cc1190acd03c607b80172bc20b4c57a406b82aa03dc00b859100d503be114800906e1027601582d31aea1a242768eb681171a54378826b0012555c11e406b80ba47ec04e808b015246c4aaa403b81ee005cbaa8019007601ac078802e80d703bc07b803b045a01ac00b816b1c9e13dcbaa8019002a16440a982d302160b74ba5415382a60d8c07b80172eaa00643788015077a0f0c1e3819503ed00ee07b8e4f02a60d8c07784f7002e5d5400c816f298e2a3404d904f29a603d42f5828b2bc200ec13c825682df03dc161415381de03dc00a85a9032e054c2e5965c81df03dc00b9755003200542d4819701de09d40b7815327c2225444c8847106e414c1088223001a477c52f8eed14e21a64353820f2a56393a0b7c0f7002e5d54077827502ee00542d4816e82ef142c281828e82df03dc13c82af002a21147bc40ef81ee005cbaa80190de200542c880ef06c6042c43388811082409c846816f2cd21c342f184770dda144496b416f86c616a42c880f7041e50bc05783c7077e0654b5f8af281df03dcbaa801901de065a0b5c0f72eaa09d2078c0d7021503be0a980710215035e07b85ed04ea00542c980bd045a103c15781468193173c3698a44817b1a5400a859304d6051c2958d48805f03dc9d98073002e5d540178155003211c4107402f81ee4ecc00a80172eaa59a40aa801919ba11dc2d48695289e09ac38b8cc72075005604e80f7002e00bc00a80bd01ae034427997b8805f26441e183c10dd25a6a00ac0f7002e022c05480151efa4174804802b0786018cbe38796802b00543d280d6802b03dc00b816b20ae022c05480c7019203bc0788015201200ac7708062802b02dc0aa80f7002e43947bd9705003209d401791a90cfe1b2c3228015041e17441578faa802b06b41d382af002900be05483c1077e19fc34086e506c6) (ReplayFast.packedGroup 6 0x1bc4433872f015626146338117206e1ec483f84770d3201942e783750d16072457b40038006001c012805500321bc40028017029a086411d869306ae008406290910502034a00bc003000a001c01280550032005c0f381370d2600e200bc003000a009402a8017003200be148889b059a5ce4112401780060014003802500aa107c00c86f1004208fc0ba869324661cbc4408071108242340ad8135015e0504ba5820f00821914ac5807300c9004e38b87d90e5e41fc0e290ec8007011401282750032000c0cb83cf07a21bc402a87170fce1cbc83f81e5045a065c02b810b022a003c1318013002e012c1f64017821609a4116805500ae1bc400b92db029e1354255401780ae133c061401380aa1bc401a804b00a2426a007c6f100aa2204846872f004204b40a380412036129c025801280070114012827500aa00643788021000601d40f388670e5e22043d8907f211a03b4135804106e2003c80d85b12b160d6c1ac84af002e1dec9e2400f84d609ea001c02504ea015400c86f10006086438b87e7056a01a2001c045004a09d402a805700321bc40108085000600c420388670e2e2204420880f0fce1e24846802f0972133c00781cf03a607cc08980ad203605b4b7b83cf07da0d040d8402f80321bc402a802504ea0084001885d10661c5c3c488671082101c0188085008a1354253800f03a6044c82980ac801f015c37881ed05764edc133812f1cea40b410f87fb2f69000e022802504ea015402b80190de201b40f68867005e4b744868841099e03741fb800305ee0ae4b7587fb109a020c9e89341001e0192041c4cf020e047c08d8615068d01b6022802504ea015400c808500ae1bc438b802f25ba24343f38789099e0fdc0e781d303e603e4036826d04c204c404183ed2dcd020e18a80df1cb101b6378886710824b7473a902d21f649dc06f85d70f4101160128043808609d402a80190de22204813804500c7015413a80190de2525c094805500321bc4a53404384ea00643788082804b01b403180190de2009413b80430107065c73d81e48087018c036802504ee019400c85d30042026c02a86f1008603d41bf4081a8365292012c0210136015400c808100fa009410780e3276e04a2012c0190d2a1bc4b348477018e16a4a0d80252075020641f805500321bc4302807d8042026c037c10f025901b603680630042026c0748055083e00649e8806500de083c07191510d2a04b2037c0210136578435385672a4e0b4ca94827080db008404d80fa80c7008404d80fb00da018c03e80050042026c20f80190d861adc362808100de54a43d382b9230a51143e980c51dba01d2037c0210136015410788a301c6029c0628291163a088444d868d03161c8403780648103001c1ed83a11f8204347dd407d80da008404d83cb018a0534071820f0042031400280192dce0504781910f00ca1ef4846963f00b101de087823e80c7018c03640738e1a3b22036c0070042066411f406b8042017437880b101a2169406390f700cf1a340324063883e018c107800500ce0534035800500320084b7381411e064404032819b00b101ae003801904e21c3403596e680cf107c0038063041e001403382710e1a0ab400c806b9e0601aa033c41f00aa018c107800700ce1c340028019163a1a34035cec900c9019e1ed83a11f89018e00380210136015407180a7047e08f401080c50796184c00c86f10522226c38b8b350d1a169403285a90055016e2cd817480b30b6401d404da07a0192024c10f0449010602e8b8c807701740638c5f0057031c02e80ce800300ac05a80008047017401140358b5604b2010c1c700b6008401d93ff006a055444090ff28321f841ab92b5008203849d9404182aa00d495a93ff110243fca0c87e106ae151c070812c8043008400d8294804300ec02d815500424ffc01a8159008253ac9ee80628083019c020403b807601340038048809b00d402d8155007100ee003805b0076055a019c13f045100a67ed80648043016c014801b0042055ca278357079600ec01993b280770f2c01a8155163900ce9268072804300a400d93ff006a00840ec804d0796042c019803b0b3e525c06a403b8036013408581d907964ffc01d8019298a5d540aa806a807708a428384c90102006c026810b03b20f2c06a943d2b3a4b4a019c265017e0062010c029003600d401d815503de21440368059081e006401094c50c2246ac1078d5100ca096c113803280db3ac4933816080b300e40ba403b805200d400d859900764ad4024403b84b238941574029a7fe00d401d806d00ee016402a8029008101de076810b27ba0884051406d807601549ff93b329d600d442e80638fc208848958072807701549ff8035000e001401d815702ba53aa01dc007007601262a3823e8077001402a8035007100de1348134805b06740169774805f099c238890d012200ba01ac035006e1a5c1614037806e00d412982750bba08b4008803b00364c74159821904b201b201dc011006e00d4116803b00f100d601b807700920a6c019c033006a018c7cd4049806e0124349807d003101de003829500ee00dc003823704ba1a4c347801900ca004401094c52752083c12c9095285d01de01b801100ee006434994ca80ef157c0069081004201dc1e383cb037208640a6868f017e))) (q (ReplayFast.packedGroup 6 0x1a440329705298a29bc42285a9041e155c0078017014d003e0018021013646ac09d8ff71cc204143619006801b001403e80098006094c91080490d2e01ba003c0030b2216a40038881211a406423b90272772002434c813902c900260068012800f000c37a823d045253140094005800a001c004800f0042006c00a823d00ea005e98582ce802b001400d8007001200340108013261601e2009c5a9041e004ca8880648027000c910810e801f006c02a400da98a000a004c003025a042c11685170dea16542d88703130a40ec81e869908ee0592003c00500360154001802104de46acb82864504b20364030400580061644002823f03b21c0c28b85b10dea261481d869908ee48240274005800600841e58005047a1bd40098a6f00e900161e59439116e1bd407680990007006400e8017004a0014003801500061654004822d02ea00c41144003804a00342d885170e0600140038015005e005c00180190de21c5c44094a7116e40ec63387c7103e0f341e8801f03b20b141bb854501f2009a006c005000e00540178025002e007400c8225005a04b411f823d0b2a022c95a4007800a0064017801d000e08b408582af001d001e01280190de20154017800d0b62005c28b8c671102207c38180030a8a03f48469019000e0f441e687170f660074013803301d9009e02986f10e2e1f1c1358919028e0dc40b4803f07e60d640238148801b005c00280190de200bc02a87170f66007409681c125a604a2003c00500aa00bc00b801d00321bc4a538063025900160028007001a015401780190de200a4a538027047d00a600c86f1000e0034017801700aa219c4208881211a409c012802d005216c49dc9019255e1a6423b80652396083c05782ac801b001c01780250042164446f802b001900be0128017003a0064010869304ea0894003802902ea50e40f388df06360032015c0170056154c016402b802e006437891168053005c00e83cb02e9009e02a8017003a0064017804303ce1a4c58e4017818a16ac00e82190b36005c003823b00321a4c38186f103ba0b3487b87c7221e09a415640178032007410c8197002e005411d859b059a1f1c96181dc802f006400e8219029a01540cb8693018a1bc41a38699002e13dc0ee826b205a0ce40b886ca802f053402a819703ba1a4c06285ab0de2426c10a824b043e0d1c38190f70646021444388110972136405987db028a202496e8407059a1ecc94a84850a2e0a0400b835507a90076010809b10d200740148027006a0792013c01d005200dc010802b0b52015404d8019021e009a01ac029006e008402a809b00321a5413580e501ce051a013c6f1025a1a5407282210202426a00ec007003a002c013802d879608fa013c19900410076003802b00520074062814d287208ea00ec007004200ac04d801d021e009c11f401d803a001c0148037005616a400c86f100ea04dc28b870306ae5ce494e88930be617bc2fa9694803b001c01480370056015400c86f1005a43b401a801d116e01d2015c029004200ac046803700ba015404d8019021e3d6409640378042026ca4d402b8042026ca4d8021013601dc010809b00560f2c434402b8052015400c86f1004200ac38188a3018a01d402c80671cf500ae378802100d60654b1c87d911361c5c390868d0b4a00ac032403580aa43b4009801c805b006437880c5029a0a0411d40298042026ca4d802d00520054010803500761aa412a40358042026c0148015005a0b540668003108a16a42b391f30dc617c41c58669201500b601480210136027c0918965023100a600580210136019402f8019002a01dc34686f107960094ade96650259009603f8020801705e40104003804200b404d88690006002c0128029160600b600180250042139c02f40298006009400a8019005a00a4010823f041e038c04d81750d261bc41a384e704b500b600180150476008411f80250016006413883db02b600b409982bd222255ec44982590c663b140ba402d874a06f41464029800600540058019006e000c00a823b004a008400c802902ea01ec00c8003002a002c010802902ea026c01680350b220162016c0250006008404d841f00321a34032814b15e900a60018015004208fc012800b00321bc4252802900822e342d88517073a0132014c693094a1bc402d872e804b006400180150016009434a826b005208ec0168035004208fc071820f057a55ec0ad859100ba2d4201ad74501e6051a016c021047e09ac34a841f0de2026c0ba805b03420d1cba286e30dce1a6430a864502a100a60058019004a09ac88787bd204e0d5c0108029004a00d4005801904d6443c3de902706ae1a540018015018a038c107803901e60d2c03295e10d4e00b481a841c80734d3c07a96e6806b002c00c826b0d2a008404d80310432166c95a40318042443c3de902706ae00a61e5889f249a065409487030e4216942d880b0804b000c00a800b0386006400f819702e604b41ab80570042148c18f8ee92e72511418d821701b6224c3df87d30c66443c88a963901de00f407c809b024e04443b097b48017002c002810a8017000c00a81d903ba0f2c010823d00321a5402b86f1010206cc2cd8591063e3ba4888809b01b6085c19d889301c60444005814510a6083c4048059090200a200bc26b0d2a) (q (ReplayFast.packedGroup 1 0x140cb8021018a000c252869714de001c087802100ba000c90f92211a9617842ef935d299a00040114005804a000c01080050012026c0088715001a) (ReplayFast.packedGroup 0 0x10006269c0104001800a000400582188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40347 : (runProg 6 (evenMask 217) (s40347,get4 s40347 0) p40347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h63 h64 h69 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7810 u98 98),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z4849,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z5830 u124 124),Z2582,Z2582⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R (R Z916 u84 84) u90 90),Z4967,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5406 u90 90) u124 124),Z1893,Z1893⟩,⟨Z2764,(R Z6949 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4265 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1108,Z1108⟩,⟨Z2057,Z5532,Z2057,Z2057⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7312 u98 98),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z583,Z4567,Z583,Z583⟩,⟨Z1369,(R (R Z5195 u90 90) u96 96),Z1369,Z1369⟩,⟨Z2334,Z5667,Z2334,Z2334⟩,⟨Z3452,(R Z7578 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z774 48),(R Z4899 u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1767,(R Z5329 u90 90),Z1767,Z1767⟩,⟨Z2635,Z6778,Z2635,Z2635⟩⟩,⟨⟨(R Z294 u69 69),(R Z3986 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z971,(R (R Z4989 u96 96) u124 124),Z971,Z971⟩,⟨(R Z1922 u69 69),(R Z5435 u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u63 Z2842 63),(R Z7072 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z459,(R (R Z4307 u90 90) u124 124),Z459,Z459⟩,⟨(R u7 Z1148 7),(R (R Z5100 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5560,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7382,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R Z4643 u124 124),Z623,Z623⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5216,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2367 62),(R Z5708 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7649 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z4923,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1819,Z1819⟩,⟨Z2664,Z6816,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,Z5013,Z1049,Z1049⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5464 u107 107),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u120 Z2914 120),Z7164,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4386 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1196,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1196,Z1196⟩,⟨Z2204,(R Z5602 u96 96),Z2204,Z2204⟩,⟨Z3355,(R Z7446 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4766 u84 84) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5243 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u48 Z2458 48),(R Z5741 u124 124),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3566,(R Z7736 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z871,(R Z4944 u90 90),Z871,Z871⟩,⟨(R u44 Z1838 44),(R Z5374 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2693 120),Z6866,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4190 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z5045 u124 124),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5501 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z7245,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4478 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1254 57),(R (R Z5155 u84 84) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2256 44),(R Z5628 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3415,Z7498,Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4811 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5266 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),(R Z5781 u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7761 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7826,(R u1 Z9 1)⟩,⟨(R u71 Z748 71),(R Z4859 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z5305 u124 124),Z1723,Z1723⟩,⟨Z2590,(R Z5864 u124 124),Z2590,Z2590⟩⟩,⟨⟨Z269,Z3877,Z269,Z269⟩,⟨Z926,Z4971,Z926,Z926⟩,⟨Z1899,Z5419,Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6992 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4270 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5080 u84 84) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2069,Z5538,Z2069,Z2069⟩,⟨(R u57 Z3033 57),Z7327,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z593,Z4575,Z593,Z593⟩,⟨Z1376,(R Z5200 u90 90),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5674 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3458,(R (R Z7589 u28 28) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,(R Z4907 u84 84),Z785,Z785⟩,⟨Z1788,(R Z5334 u90 90),Z1788,Z1788⟩,⟨Z2645,(R Z6783 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u69 69),Z4003,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z977,Z4994,Z977,Z977⟩,⟨Z1927,Z5444,Z1927,Z1927⟩,⟨(R u120 Z2854 120),Z7080,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z464,Z4322,Z464,Z464⟩,⟨(R u71 Z1163 71),(R Z5105 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2149 44),Z5573,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3319,(R Z7401 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z629,(R Z4703 u124 124),Z629,Z629⟩,⟨Z1447,Z5225,Z1447,Z1447⟩,⟨(R u63 (R u48 Z2404 48) 63),Z5713,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3525,(R Z7688 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4927,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1823 44),(R Z5355 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2669,(R Z6839 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4114 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1056,(R Z5019 u124 124),Z1056,Z1056⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5471 u124 124),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7176,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨Z514,Z4407,Z514,Z514⟩,⟨(R Z1206 u56 56),(R Z5133 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2244 44),(R Z5609 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3373,(R Z7451 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4775 u107 107),Z657,Z657⟩,⟨Z1554,(R Z5249 u107 107),Z1554,Z1554⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z5753 u107 107),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3572,(R (R Z7741 u28 28) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3835,Z165,Z165⟩,⟨Z879,(R (R Z4950 u90 90) u124 124),Z879,Z879⟩,⟨Z1863,(R (R Z5380 u90 90) u124 124),Z1863,Z1863⟩,⟨(R (R Z2716 u84 84) u124 124),Z6881,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),Z4207,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1083,(R (R Z5057 u84 84) u90 90),Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R Z5511 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7255 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4506 u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u121 Z1279 121),(R (R Z5161 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R (R Z5641 u96 96) u124 124),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4824 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z5792 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7769 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7852,(R u1 Z16 1)⟩,⟨Z758,(R Z4868 u107 107),Z758,Z758⟩,⟨Z1731,(R Z5316 u90 90),Z1731,Z1731⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6733,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨Z956,(R Z4977 u124 124),Z956,Z956⟩,⟨Z1905,Z5423,Z1905,Z1905⟩,⟨(R u62 Z2781 62),(R Z6996 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z436,(R (R Z4278 u90 90) u107 107),Z436,Z436⟩,⟨(R u7 Z1132 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z7337,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4590 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1385,(R (R Z5206 u90 90) u124 124),Z1385,Z1385⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5681,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3498,(R Z7594 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4911 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1794,(R (R Z5340 u90 90) u96 96),Z1794,Z1794⟩,⟨Z2651,(R Z6796 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),(R Z4042 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z986,(R Z5000 u124 124),Z986,Z986⟩,⟨Z1937,Z5449,Z1937,Z1937⟩,⟨Z2863,(R Z7128 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z477,(R Z4334 u107 107),Z477,Z477⟩,⟨(R u71 Z1171 71),(R (R Z5113 u84 84) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5582 u124 124),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3326,Z7412,Z3326,Z3326⟩⟩,⟨⟨Z637,(R Z4733 u84 84),Z637,Z637⟩,⟨(R (R Z1471 u30 30) u61 61),Z5231,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),(R Z5720 u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,(R Z7694 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R Z4935 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1827 44),(R Z5363 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2676,(R Z6845 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z337 7),(R Z4131 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1064,(R Z5025 u107 107),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z5477 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),(R Z7192 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z519,(R (R Z4434 u96 96) u107 107),Z519,Z519⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5142 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z5615 u96 96) u124 124),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3382,(R Z7465 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4786 u90 90) u96 96),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u63 Z1563 63),Z5254,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2509 57),(R (R Z5759 u107 107) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R (R Z7747 u28 28) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,⟨Z887,Z4955,Z887,Z887⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5386 u90 90) u107 107),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),Z4221,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1095,(R Z5063 u84 84),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z5516 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7275,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z557,Z4523,Z557,Z557⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5170 u84 84) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2304,(R Z5654 u107 107),Z2304,Z2304⟩,⟨Z3428,(R Z7526 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4836 u96 96) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5279 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,(R (R Z5805 u107 107) u124 124),Z2564,Z2564⟩,⟨Z3637,Z7781,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,(R (R Z4874 u107 107) u124 124),Z770,Z770⟩,⟨Z1736,(R Z5321 u90 90),Z1736,Z1736⟩,⟨Z2623,Z6767,Z2623,Z2623⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨(R Z966 u84 84),(R Z4983 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1914,(R Z5431 u96 96),Z1914,Z1914⟩,⟨Z2825,(R Z7043 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z453,(R Z4290 u90 90),Z453,Z453⟩,⟨(R u7 Z1141 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5553 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z3228 63),Z7352,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z603,(R (R Z4614 u107 107) u124 124),Z603,Z603⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R u62 (R u48 Z2360 48) 62),Z5694,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3506,Z7625,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨(R Z1815 u107 107),(R (R Z5344 u90 90) u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2660,Z6807,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),Z4067,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5006,Z1023,Z1023⟩,⟨Z1948,Z5456,Z1948,Z1948⟩,⟨(R u120 Z2910 120),(R Z7145 u98 98),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4363 u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1182,(R (R (R Z5118 u84 84) u96 96) u107 107),Z1182,Z1182⟩,⟨(R u44 Z2194 44),(R (R Z5596 u96 96) u124 124),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3341,Z7442,Z3341,Z3341⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4755 u84 84) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1487,(R Z5237 u96 96),Z1487,Z1487⟩,⟨(R (R Z2451 u112 112) u127 127),Z5727,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3547,Z7717,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4940 u90 90),Z864,Z864⟩,⟨(R u44 Z1833 44),(R Z5368 u90 90),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2686,(R Z6858 u98 98),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z341 7),(R Z4151 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1073 u69 69),Z5032,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),(R Z5486 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7205 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z540,(R (R Z4463 u96 96) u124 124),Z540,Z540⟩,⟨(R u57 Z1244 57),(R Z5149 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u44 Z2252 44),(R (R Z5621 u96 96) u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3388,Z7487,Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4800 u96 96),Z683,Z683⟩,⟨Z1591,Z5260,Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z5766 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7753 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4960,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1873,(R Z5393 u90 90),Z1873,Z1873⟩,⟨(R Z2744 u61 61),Z6926,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1101 u30 30),(R Z5068 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2032 48),(R Z5523 u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7295,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z573,(R Z4554 u107 107),Z573,Z573⟩,⟨Z1341,(R (R Z5185 u84 84) u124 124),Z1341,Z1341⟩,⟨(R Z2319 u61 61),(R Z5661 u124 124),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3445,Z7558,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4841,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z5286,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2573,Z5823,Z2573,Z2573⟩,⟨Z3644,(R Z7801 u98 98),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7811 u98 98),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4850 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5299,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2584,(R Z5833 u124 124),Z2584,Z2584⟩⟩,⟨⟨Z265,Z3874,Z265,Z265⟩,⟨Z917,Z4968,Z917,Z917⟩,⟨Z1894,(R (R Z5410 u90 90) u124 124),Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R (R Z5076 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u120 Z2059 120),(R Z5533 u107 107),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7320,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z584,Z4570,Z584,Z584⟩,⟨Z1372,(R Z5196 u90 90),Z1372,Z1372⟩,⟨Z2336,Z5668,Z2336,Z2336⟩,⟨Z3454,Z7585,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z777 48),(R Z4904 u84 84),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1770,(R Z5330 u90 90),Z1770,Z1770⟩,⟨Z2637,Z6779,Z2637,Z2637⟩⟩,⟨⟨(R Z295 u69 69),(R Z3998 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z973,Z4991,Z973,Z973⟩,⟨(R Z1923 u69 69),(R Z5437 u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z2843 63),Z7075,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z460,Z4313,Z460,Z460⟩,⟨(R u7 Z1149 7),(R (R Z5102 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z5562,Z2136,Z2136⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7391,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z624,(R Z4685 u124 124),Z624,Z624⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5220 u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2368 62),Z5709,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3521,(R Z7660 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z828 1),(R Z4924 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1820 44),(R Z5352 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,(R Z6829 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1051,Z5015,Z1051,Z1051⟩,⟨(R (R Z1973 u98 98) u118 118),Z5465,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7166,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4387 u107 107),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1199,(R Z5128 u84 84),Z1199,Z1199⟩,⟨Z2207,(R Z5604 u96 96),Z2207,Z2207⟩,⟨Z3357,(R Z7447 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z652,Z4772,Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5245 u96 96) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z5743,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3568,(R Z7738 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z162,Z3825,Z162,Z162⟩,⟨Z873,(R Z4946 u90 90),Z873,Z873⟩,⟨Z1850,(R Z5376 u90 90),Z1850,Z1850⟩,⟨Z2695,Z6867,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z362 71),(R Z4191 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,Z5047,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5504 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7248 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,Z4494,Z546,Z546⟩,⟨(R u121 Z1274 121),(R (R Z5157 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2258 44),(R (R Z5630 u96 96) u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3417,Z7499,Z3417,Z3417⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4814,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z5268 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),(R Z5784 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7766 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7830,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4862,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R Z5308 u124 124),Z1724,Z1724⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6409 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z938,Z4973,Z938,Z938⟩,⟨Z1900,Z5420,Z1900,Z1900⟩,⟨(R Z2771 u125 125),(R (R Z6993 u28 28) u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4271 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5082 u84 84) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 Z2072 120),(R Z5540 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3034 57),Z7329,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4581 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1378,(R Z5202 u90 90),Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5675 u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3738,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,(R (R Z4908 u84 84) u96 96),Z795,Z795⟩,⟨Z1789,(R Z5335 u90 90),Z1789,Z1789⟩,⟨Z2646,Z6791,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z980,Z4996,Z980,Z980⟩,⟨Z1928,(R Z5445 u107 107),Z1928,Z1928⟩,⟨(R u120 Z2855 120),Z7092,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z467,Z4323,Z467,Z467⟩,⟨(R u71 Z1165 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2151 44),(R Z5575 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,Z7402,Z3321,Z3321⟩⟩,⟨⟨Z631,(R Z4713 u124 124),Z631,Z631⟩,⟨Z1461,(R Z5226 u107 107),Z1461,Z1461⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z5715 u124 124),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3527,(R (R Z7689 u28 28) u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R Z4928 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5357 u90 90),Z1824,Z1824⟩,⟨Z2670,(R (R Z6840 u28 28) u98 98),Z2670,Z2670⟩⟩,⟨⟨Z334,(R Z4115 u124 124),Z334,Z334⟩,⟨Z1058,(R Z5021 u107 107),Z1058,Z1058⟩,⟨Z1977,(R Z5473 u107 107),Z1977,Z1977⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7181,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨Z515,(R Z4415 u124 124),Z515,Z515⟩,⟨(R Z1207 u56 56),(R (R Z5136 u84 84) u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 Z2245 44),(R Z5611 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3375,Z7454,Z3375,Z3375⟩⟩,⟨⟨Z663,Z4778,Z663,Z663⟩,⟨(R u63 Z1557 63),Z5250,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u48 (R u44 Z2472 44) 48),(R Z5755 u107 107),(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3574,(R (R Z7742 u28 28) u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z182,Z3837,Z182,Z182⟩,⟨Z882,Z4952,Z882,Z882⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5382 u90 90) u107 107),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2719,Z6886,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1088,(R Z5058 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z5512 u96 96) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7257 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4514,Z551,Z551⟩,⟨(R u121 Z1280 121),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2262 44),(R (R Z5645 u96 96) u124 124),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3424,(R Z7522 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4826 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5273,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R (R Z5794 u107 107) u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,(R Z7770 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,(R Z4870 u107 107),Z761,Z761⟩,⟨Z1732,(R Z5317 u90 90),Z1732,Z1732⟩,⟨Z2613,(R Z6738 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨Z958,(R Z4980 u96 96),Z958,Z958⟩,⟨Z1908,Z5425,Z1908,Z1908⟩,⟨(R u62 Z2789 62),(R Z6998 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z440,(R (R Z4279 u90 90) u107 107),Z440,Z440⟩,⟨(R u7 Z1135 7),(R Z5090 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5547,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3188 62),(R Z7343 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4599 u107 107),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1386,Z5208,Z1386,Z1386⟩,⟨(R u62 Z2354 62),Z5682,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3500,(R Z7595 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4912 u84 84) u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1797,(R (R Z5341 u90 90) u96 96),Z1797,Z1797⟩,⟨Z2652,Z6801,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),(R Z4043 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨Z1942,(R Z5452 u124 124),Z1942,Z1942⟩,⟨Z2864,(R Z7134 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z479,(R Z4335 u107 107),Z479,Z479⟩,⟨(R u71 Z1172 71),(R (R Z5115 u84 84) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5588 u96 96),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3328,(R Z7413 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z638,Z4739,Z638,Z638⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5233 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z5721 u107 107),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3534,(R Z7695 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z4937 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1829 44),(R (R Z5364 u90 90) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2680,(R Z6846 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z338 7),(R Z4135 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1067,(R (R Z5027 u107 107) u124 124),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R (R Z5479 u107 107) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7193,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z522,(R (R Z4435 u96 96) u107 107),Z522,Z522⟩,⟨Z1235,(R Z5144 u84 84),Z1235,Z1235⟩,⟨(R u48 (R u44 Z2249 44) 48),(R (R Z5617 u96 96) u107 107),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3384,(R Z7467 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R Z678 u30 30),(R Z4789 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u63 Z1566 63),(R Z5256 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2512 57),Z5762,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7749 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3860,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z897,Z4956,Z897,Z897⟩,⟨(R Z1869 u108 108),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2740 u61 61),(R Z6922 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1097 u30 30),(R (R Z5064 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5517 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7290,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u44 Z559 44),Z4531,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5178 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,Z5655,Z2313,Z2313⟩,⟨Z3430,(R Z7528 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4838,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5280 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R Z5807 u107 107),Z2566,Z2566⟩,⟨Z3639,Z7794,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z771 48),(R Z4881 u124 124),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1737,(R (R Z5325 u90 90) u124 124),Z1737,Z1737⟩,⟨Z2630,(R Z6769 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨(R Z967 u84 84),(R Z4985 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u69 69),(R Z5432 u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u63 Z2836 63),Z7044,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z456,(R Z4291 u90 90),Z456,Z456⟩,⟨(R u7 Z1143 7),(R Z5096 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5554 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),(R Z7353 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z609,(R (R Z4615 u107 107) u124 124),Z609,Z609⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z5696 u124 124),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3512,Z7630,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z4917 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R (R Z5346 u90 90) u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2661,(R Z6808 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z5008,Z1032,Z1032⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨(R u120 Z2911 120),Z7155,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z488,Z4374,Z488,Z488⟩,⟨Z1184,(R (R Z5121 u84 84) u96 96),Z1184,Z1184⟩,⟨(R u44 Z2196 44),(R Z5598 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3351,Z7443,Z3351,Z3351⟩⟩,⟨⟨(R Z647 u69 69),(R Z4758 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1490,(R (R Z5238 u96 96) u107 107),Z1490,Z1490⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z5728,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3550,(R (R Z7733 u28 28) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3809,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,(R Z4941 u90 90),Z866,Z866⟩,⟨Z1834,(R Z5369 u90 90),Z1834,Z1834⟩,⟨(R Z2689 u56 56),(R Z6860 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4159 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1074 u69 69),(R Z5034 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7217 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4473,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1245 57),(R Z5151 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 (R u44 Z2253 44) 48),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3390,Z7490,Z3390,Z3390⟩⟩,⟨⟨Z689,Z4801,Z689,Z689⟩,⟨(R (R Z1601 u96 96) u127 127),Z5262,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z5774,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7754 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z913 u84 84),Z4961,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1874,(R (R Z5395 u90 90) u124 124),Z1874,Z1874⟩,⟨(R Z2745 u61 61),Z6929,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4247 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1102 u30 30),(R Z5069 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 Z2041 48),Z5524,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3020 57),(R Z7297 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4559,Z574,Z574⟩,⟨Z1358,(R (R Z5188 u84 84) u124 124),Z1358,Z1358⟩,⟨(R Z2320 u61 61),(R Z5663 u107 107),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3446,Z7559,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4844,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5287,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z5824,Z2576,Z2576⟩,⟨Z3645,(R Z7802 u98 98),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7822,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1706 u98 98),(R Z5301 u124 124),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2585,(R Z5855 u124 124),Z2585,Z2585⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z921,Z4969,Z921,Z921⟩,⟨Z1897,(R (R Z5413 u90 90) u124 124),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),Z6979,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4267 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5077 u84 84) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u120 Z2062 120),Z5534,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z586,Z4573,Z586,Z586⟩,⟨Z1373,(R Z5197 u90 90),Z1373,Z1373⟩,⟨Z2339,(R Z5670 u124 124),Z2339,Z2339⟩,⟨Z3455,Z7586,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u48 Z778 48),(R (R Z4905 u84 84) u90 90),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1773,(R (R Z5331 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2642,Z6780,Z2642,Z2642⟩⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z974,Z4992,Z974,Z974⟩,⟨Z1924,(R Z5438 u96 96),Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z7077,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z461,Z4315,Z461,Z461⟩,⟨(R u71 Z1158 71),(R Z5103 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2141,(R Z5564 u124 124),Z2141,Z2141⟩,⟨Z3317,Z7396,Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4687 u124 124),Z625,Z625⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5222 u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2401,Z5711,Z2401,Z2401⟩,⟨Z3522,(R Z7666 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z5353 u90 90),Z1821,Z1821⟩,⟨Z2666,Z6836,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z331 71),Z4097,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,Z5016,Z1053,Z1053⟩,⟨(R (R Z1974 u110 110) u118 118),Z5467,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7171,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨Z493,Z4391,Z493,Z493⟩,⟨Z1203,(R (R Z5129 u84 84) u107 107),Z1203,Z1203⟩,⟨Z2215,(R (R Z5606 u96 96) u124 124),Z2215,Z2215⟩,⟨Z3359,(R Z7448 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z653,Z4773,Z653,Z653⟩,⟨(R Z1499 u125 125),Z5247,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z5745 u124 124),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3569,(R Z7739 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z875,(R Z4947 u90 90),Z875,Z875⟩,⟨Z1851,(R Z5377 u90 90),Z1851,Z1851⟩,⟨(R u120 Z2698 120),Z6875,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1080,(R Z5049 u124 124),Z1080,Z1080⟩,⟨(R u71 Z2012 71),(R Z5509 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R (R Z7249 u28 28) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,Z4498,Z547,Z547⟩,⟨(R u121 Z1276 121),(R (R Z5159 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z5638 u96 96),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3418,(R Z7502 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4817 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1614,Z5269,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z5790 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7767 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,Z7831,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4864,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R (R Z5314 u90 90) u96 96),Z1726,Z1726⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6557 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z272,Z3879,Z272,Z272⟩,⟨Z940,Z4974,Z940,Z940⟩,⟨Z1902,Z5421,Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z6994 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4274 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u120 Z2075 120),(R Z5542 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3059 121),Z7332,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4582 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1379,(R Z5203 u90 90),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5676 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R Z805 u96 96),(R Z4909 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1790,(R Z5336 u90 90),Z1790,Z1790⟩,⟨Z2647,Z6793,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),(R Z4014 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z982,Z4997,Z982,Z982⟩,⟨Z1930,Z5446,Z1930,Z1930⟩,⟨(R u120 Z2857 120),(R Z7097 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z470,Z4329,Z470,Z470⟩,⟨(R u71 Z1167 71),(R Z5109 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z5577,Z2161,Z2161⟩,⟨Z3323,Z7408,Z3323,Z3323⟩⟩,⟨⟨Z632,(R Z4714 u124 124),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),Z5227,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z5717 u107 107),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3528,(R Z7690 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4929,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5358 u90 90),Z1825,Z1825⟩,⟨Z2674,(R Z6841 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4125 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1060,(R Z5023 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z5475 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),Z7182,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z517,(R Z4422 u96 96),Z517,Z517⟩,⟨(R u120 Z1212 120),(R Z5138 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2246 44),(R Z5612 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3378,(R Z7461 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z675 u30 30),Z4780,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u63 Z1560 63),Z5252,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z5756 u107 107),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3575,(R (R Z7743 u28 28) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨Z883,(R Z4953 u96 96),Z883,Z883⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5384 u90 90) u107 107),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2722,(R Z6891 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z367 71),Z4213,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1089,(R (R Z5060 u84 84) u96 96),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z5513 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7262,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u44 Z553 44),Z4515,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1282 u90 90),(R Z5166 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2266 44),(R (R Z5648 u96 96) u124 124),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3425,(R Z7524 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4828 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5275 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z5802 u107 107),Z2560,Z2560⟩,⟨Z3633,(R Z7773 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z762 48),(R Z4871 u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1734,(R (R Z5318 u90 90) u107 107),Z1734,Z1734⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨Z961,(R Z4981 u96 96),Z961,Z961⟩,⟨Z1909,Z5426,Z1909,Z1909⟩,⟨(R u62 Z2790 62),(R Z6999 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z446,(R Z4282 u90 90),Z446,Z446⟩,⟨(R u7 Z1137 7),(R Z5091 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5549 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),Z7346,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4603 u107 107),Z599,Z599⟩,⟨Z1388,(R Z5209 u96 96),Z1388,Z1388⟩,⟨(R u62 Z2356 62),(R Z5685 u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4913 u84 84),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1813 u107 107),(R (R Z5342 u90 90) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,Z6803,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z992 u28 28),(R Z5003 u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1943,Z5454,Z1943,Z1943⟩,⟨(R Z2877 u127 127),(R Z7136 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z481,Z4339,Z481,Z481⟩,⟨(R u71 Z1174 71),(R (R Z5116 u84 84) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z5589 u96 96) u107 107),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨Z641,Z4741,Z641,Z641⟩,⟨Z1484,(R Z5235 u96 96),Z1484,Z1484⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5723 u107 107) u124 124),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3545,(R Z7705 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4938 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5365 u90 90),Z1831,Z1831⟩,⟨Z2681,(R Z6847 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1070 u69 69),Z5030,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z5482,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7199,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z525,(R (R Z4461 u96 96) u124 124),Z525,Z525⟩,⟨(R u57 Z1239 57),(R (R Z5146 u84 84) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2250 44),(R (R Z5619 u96 96) u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3385,Z7471,Z3385,Z3385⟩⟩,⟨⟨Z679,(R (R Z4790 u90 90) u107 107),Z679,Z679⟩,⟨Z1574,Z5258,Z1574,Z1574⟩,⟨(R u57 Z2515 57),Z5763,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7751 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3861,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z909,(R Z4957 u107 107),Z909,Z909⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5391 u90 90),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2741 u61 61),Z6923,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z387,Z4229,Z387,Z387⟩,⟨(R Z1098 u30 30),(R Z5065 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R (R Z5519 u96 96) u124 124),Z2024,Z2024⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7291,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4545 u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1312 u28 28),(R Z5179 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u61 61),Z5657,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3441,(R Z7529 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4839,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R Z5281 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2567,(R (R Z5809 u107 107) u124 124),Z2567,Z2567⟩,⟨Z3641,(R Z7798 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,(R Z4892 u124 124),Z772,Z772⟩,⟨Z1738,(R (R Z5327 u90 90) u96 96),Z1738,Z1738⟩,⟨Z2632,Z6772,Z2632,Z2632⟩⟩,⟨⟨Z292,Z3974,Z292,Z292⟩,⟨(R Z968 u84 84),(R Z4986 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1920 u69 69),(R Z5433 u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u63 Z2839 63),(R Z7058 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z457,(R Z4294 u90 90),Z457,Z457⟩,⟨(R u7 Z1145 7),(R Z5097 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5555 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7359 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4627,Z620,Z620⟩,⟨Z1392,(R Z5213 u107 107),Z1392,Z1392⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z5700 u124 124),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3515,Z7631,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R (R Z4919 u84 84) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),(R (R Z5347 u90 90) u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,Z6813,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),Z4082,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1044,(R Z5010 u124 124),Z1044,Z1044⟩,⟨Z1950,Z5459,Z1950,Z1950⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7157,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R Z489 u90 90),Z4379,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1187,(R (R Z5122 u84 84) u96 96),Z1187,Z1187⟩,⟨(R u44 Z2198 44),(R (R Z5599 u96 96) u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4759 u84 84) u107 107),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5239 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5730 u124 124),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3563,(R Z7734 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,(R Z4942 u90 90),Z868,Z868⟩,⟨(R u44 Z1835 44),(R (R Z5371 u90 90) u124 124),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2691 u56 56),(R Z6861 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4183 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1075 u69 69),Z5042,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),Z5495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7229,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4474,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1248 57),(R Z5152 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5626 u96 96),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z700 u110 110),Z4802,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5263,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z5775,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R Z7756 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4964 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5403 u90 90),Z1879,Z1879⟩,⟨Z2757,Z6931,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),(R Z4255 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,(R (R Z5071 u84 84) u124 124),Z1103,Z1103⟩,⟨(R u48 Z2045 48),Z5527,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z577,Z4565,Z577,Z577⟩,⟨(R Z1363 u28 28),(R Z5193 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z5664,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z7564,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),Z4845,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5288,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z5826 u124 124),Z2579,Z2579⟩,⟨Z3647,(R Z7806 u98 98),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7824,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),(R Z4857 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1718,Z5303,Z1718,Z1718⟩,⟨Z2586,(R Z5858 u124 124),Z2586,Z2586⟩⟩,⟨⟨Z268,Z3876,Z268,Z268⟩,⟨Z924,(R Z4970 u107 107),Z924,Z924⟩,⟨Z1898,(R Z5418 u96 96),Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),Z6980,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4269 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2068 120),Z5536,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3032 57),(R Z7324 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z589,Z4574,Z589,Z589⟩,⟨Z1374,(R Z5198 u90 90),Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5672 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,(R Z4906 u84 84),Z779,Z779⟩,⟨Z1787,(R Z5332 u90 90),Z1787,Z1787⟩,⟨Z2643,Z6782,Z2643,Z2643⟩⟩,⟨⟨(R Z297 u69 69),Z4002,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z976,(R Z4993 u107 107),Z976,Z976⟩,⟨Z1925,(R (R Z5441 u96 96) u124 124),Z1925,Z1925⟩,⟨(R u120 Z2852 120),Z7079,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z462,Z4321,Z462,Z462⟩,⟨(R u71 Z1161 71),(R Z5104 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2147 44),Z5572,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨Z628,(R Z4701 u124 124),Z628,Z628⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5224,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2402 48),Z5712,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z4926,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5354 u90 90) u107 107),Z1822,Z1822⟩,⟨Z2668,Z6837,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,Z5017,Z1054,Z1054⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5469,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u120 Z2923 120),Z7175,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z503,Z4399,Z503,Z503⟩,⟨(R Z1205 u56 56),(R Z5132 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R Z5608 u96 96) u107 107),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3372,(R Z7450 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z654,Z4774,Z654,Z654⟩,⟨Z1553,Z5248,Z1553,Z1553⟩,⟨(R u48 Z2463 48),(R Z5748 u124 124),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3570,(R Z7740 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z164,Z3833,Z164,Z164⟩,⟨Z877,(R Z4948 u90 90),Z877,Z877⟩,⟨Z1854,(R Z5378 u90 90),Z1854,Z1854⟩,⟨(R u120 Z2704 120),Z6876,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4199,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,(R Z5052 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5510 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R Z4505 u124 124),Z548,Z548⟩,⟨(R u121 Z1277 121),(R (R Z5160 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 (R u44 Z2260 44) 48),(R Z5639 u96 96),(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3420,(R Z7512 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z705,Z4822,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5271,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5791 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7768 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7841,(R u1 Z15 1)⟩,⟨Z754,(R Z4866 u124 124),Z754,Z754⟩,⟨Z1729,(R Z5315 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z6721 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨Z943,Z4975,Z943,Z943⟩,⟨Z1903,(R Z5422 u107 107),Z1903,Z1903⟩,⟨(R u62 Z2780 62),(R Z6995 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4275 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R Z5088 u84 84),Z1129,Z1129⟩,⟨(R Z2078 u112 112),Z5543,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7333 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4583 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1384,(R Z5204 u90 90),Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R (R Z5678 u107 107) u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z806 u112 112),(R Z4910 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1791,(R (R Z5338 u90 90) u124 124),Z1791,Z1791⟩,⟨Z2649,Z6795,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),Z4030,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z983,Z4998,Z983,Z983⟩,⟨Z1931,Z5448,Z1931,Z1931⟩,⟨(R u120 Z2858 120),Z7127,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z473,Z4331,Z473,Z473⟩,⟨(R u71 Z1169 71),(R Z5111 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R Z5579 u124 124),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨Z3325,Z7409,Z3325,Z3325⟩⟩,⟨⟨Z635,(R Z4715 u124 124),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z5229,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z5719 u107 107),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3530,(R Z7691 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3800,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u65 Z851 65),Z4931,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1826 44),(R (R Z5361 u90 90) u124 124),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2675,(R Z6843 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4127 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1062,(R Z5024 u107 107),Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z5476 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z7187,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z518,(R Z4430 u96 96),Z518,Z518⟩,⟨(R u120 Z1224 120),(R (R Z5139 u84 84) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z5613 u96 96),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3380,(R Z7463 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z676 u30 30),(R Z4782 u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 Z1562 63),Z5253,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2507,(R Z5757 u107 107),Z2507,Z2507⟩,⟨Z3579,(R (R Z7745 u28 28) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3858,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z884,Z4954,Z884,Z884⟩,⟨(R Z1867 u98 98),(R (R Z5385 u90 90) u107 107),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1092,(R Z5062 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2021 71),(R Z5515 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7269 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4519 u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1296,(R Z5168 u84 84),Z1296,Z1296⟩,⟨Z2295,Z5653,Z2295,Z2295⟩,⟨Z3427,(R Z7525 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4829 u96 96) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5277 u107 107),Z1659,Z1659⟩,⟨Z2561,(R Z5803 u107 107),Z2561,Z2561⟩,⟨Z3635,(R Z7775 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z768 48),(R Z4872 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1735,(R Z5319 u90 90),Z1735,Z1735⟩,⟨Z2620,Z6766,Z2620,Z2620⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R Z964 u84 84),(R (R Z4982 u96 96) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z5429 u124 124),Z1911,Z1911⟩,⟨(R u62 Z2792 62),Z7025,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z452,(R Z4283 u90 90),Z452,Z452⟩,⟨(R u7 Z1139 7),(R Z5092 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5551 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7347,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z602,(R Z4606 u107 107),Z602,Z602⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z5693,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,Z7615,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4915 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1814,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1814,Z1814⟩,⟨Z2658,Z6804,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R Z4058 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z996 u28 28),Z5004,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1945,(R Z5455 u107 107),Z1945,Z1945⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7144,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z484,Z4347,Z484,Z484⟩,⟨(R u71 Z1175 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z5592 u96 96),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨Z3339,(R Z7434 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z644,(R Z4749 u124 124),Z644,Z644⟩,⟨Z1485,(R Z5236 u96 96),Z1485,Z1485⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z5726,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3546,(R Z7711 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R (R Z4939 u90 90) u96 96),Z859,Z859⟩,⟨(R u44 Z1832 44),(R Z5367 u90 90),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2682,(R Z6856 u98 98),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z340 7),(R Z4147 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1072 u69 69),Z5031,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),Z5483,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7201,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z531,(R (R Z4462 u96 96) u124 124),Z531,Z531⟩,⟨(R u57 Z1242 57),(R (R Z5148 u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2251 44),(R (R Z5620 u96 96) u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3386,Z7473,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R Z4797 u90 90) u124 124),Z680,Z680⟩,⟨Z1590,(R Z5259 u107 107),Z1590,Z1590⟩,⟨(R u57 Z2516 57),Z5764,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3595,(R Z7752 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3862,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),Z4958,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5392 u90 90),Z1871,Z1871⟩,⟨(R Z2743 u61 61),Z6925,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1100 u30 30),(R Z5067 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z5522,Z2030,Z2030⟩,⟨Z3018,Z7294,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z564 44),(R Z4547 u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5181 u84 84) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u61 61),Z5659,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3443,(R Z7530 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4840 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R Z5283 u107 107) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2572,(R (R Z5812 u107 107) u124 124),Z2572,Z2572⟩,⟨Z3642,(R Z7800 u98 98),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z773 48),(R Z4896 u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1765,(R Z5328 u90 90),Z1765,Z1765⟩,⟨Z2634,Z6773,Z2634,Z2634⟩⟩,⟨⟨Z293,(R Z3978 u84 84),Z293,Z293⟩,⟨Z969,(R Z4987 u96 96),Z969,Z969⟩,⟨(R Z1921 u69 69),(R (R Z5434 u96 96) u107 107),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u63 Z2840 63),Z7069,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z458,(R Z4298 u90 90),Z458,Z458⟩,⟨(R u7 Z1146 7),(R Z5098 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R (R Z5557 u107 107) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7380,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R Z4641 u124 124),Z621,Z621⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R u62 Z2365 62),(R Z5703 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R Z7643 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z819 1),(R Z4921 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1818,(R (R Z5348 u90 90) u96 96),Z1818,Z1818⟩,⟨Z2663,Z6815,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),Z4083,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R Z5012 u107 107),Z1046,Z1046⟩,⟨Z1954,(R Z5462 u124 124),Z1954,Z1954⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7162,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R Z490 u90 90),Z4383,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1193,(R (R Z5123 u84 84) u96 96),Z1193,Z1193⟩,⟨Z2202,(R Z5600 u96 96),Z2202,Z2202⟩,⟨Z3353,(R (R Z7445 u28 28) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),(R Z4763 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5241 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z5739,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,⟨Z3564,(R Z7735 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R (R Z4943 u90 90) u107 107),Z869,Z869⟩,⟨(R u44 Z1836 44),(R (R Z5373 u90 90) u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2692 u56 56),Z6864,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4189 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,Z5043,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5497 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7235,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4477 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1253 57),(R Z5153 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z5627 u96 96),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3413,Z7496,Z3413,Z3413⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4804 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5264,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z5777 u124 124),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R Z7760 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z915 u90 90),(R Z4966 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z5404 u90 90),Z1885,Z1885⟩,⟨Z2761,(R Z6936 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z402 1),(R Z4259 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1105,(R (R Z5073 u84 84) u90 90),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z5530 u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z578,Z4566,Z578,Z578⟩,⟨(R Z1364 u28 28),(R Z5194 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z5666,Z2332,Z2332⟩,⟨Z3451,(R Z7568 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z4847 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5290 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,Z5828,Z2581,Z2581⟩,⟨Z3649,(R Z7809 u98 98),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40347 ok40347)
