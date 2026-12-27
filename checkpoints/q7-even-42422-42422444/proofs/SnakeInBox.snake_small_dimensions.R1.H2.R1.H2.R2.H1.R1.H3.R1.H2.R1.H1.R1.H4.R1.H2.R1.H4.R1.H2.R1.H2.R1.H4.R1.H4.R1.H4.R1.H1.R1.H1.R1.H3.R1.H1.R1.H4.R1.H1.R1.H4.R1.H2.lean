import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s22436 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 702645107706527768) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 119858847645748) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104460) (lf 107762877497376) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3326231)) (node (node (lf 9664831620) (lf 8265096191712208519192) (lf 9664831620) (lf 9664831620)) (node (lf 11879702695) (lf 12483067980) (lf 11879702695) (lf 11879702695)) (node (lf 2023647) (lf 855785093397463048) (lf 2023647) (lf 2023647)) (lf 3424597)) (node (node (lf 99516339626117) (lf 864776897878818844) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 1144050657679835200) (lf 12416639129) (lf 12416639129)) (node (lf 15101321425) (lf 7674638249566820237332) (lf 15101321425) (lf 15101321425)) (lf 954848888546885643)) (node (node (lf 86322065875085) (lf 116553870311468) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 139652204724308) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792662138928) (lf 999900283084193824) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 139650862153739))) (node (node (node (lf 1597603) (lf 1008889885857513496) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 139652607934516) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 114362363281476) (lf 13893198023) (lf 13893198023)) (lf 3162407)) (node (node (lf 927837191354318982) (lf 1116976278525476888) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124826914795126800) (lf 123157785477216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1646745) (lf 891787499989942280) (lf 1646745) (lf 1646745)) (lf 3506533)) (node (node (lf 12282159251) (lf 954848889621086236) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 139652608098376) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029942616103) (lf 6272631657866327261206) (lf 61029942616103) (lf 61029942616103)) (lf 136347495268363)) (node (node (lf 10805829783) (lf 14630649900) (lf 10805829783) (lf 10805829783)) (node (lf 954873085387358340) (lf 123152819322976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114783927) (lf 101166076461092) (lf 17114783927) (lf 17114783927)) (lf 6711509003))) (node (node (node (lf 13221798021) (lf 9150395792063801491480) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 7379562420672666271798) (lf 12416491657) (lf 12416491657)) (node (lf 62127843385361) (lf 6493920521460625080328) (lf 62127843385361) (lf 62127843385361)) (lf 3424565)) (node (node (lf 11879587985) (lf 139648446070812) (lf 11879587985) (lf 11879587985)) (node (lf 169328347742228) (lf 8486403099391829803072) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244826) (lf 738667311682322444) (lf 122060489244826) (lf 122060489244826)) (lf 3449251)) (node (node (lf 10268876937) (lf 1116978477548830748) (lf 10268876937) (lf 10268876937)) (node (lf 140200551866543) (lf 1117009263874179148) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498697) (lf 7674737329858134196246) (lf 57731273498697) (lf 57731273498697)) (lf 1035926877187244043)) (node (node (lf 87046200935750735069642768) (lf 139654620708908) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 1144050660229972070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140204243140798) (lf 101166881767472) (lf 140204243140798) (lf 140204243140798)) (lf 123159933149280))) (node (node (node (lf 13490004101) (lf 7822284261949826400280) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 954868686601748544) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 693629116385280008) (lf 1794259) (lf 1794259)) (lf 3162439)) (node (node (lf 29138736029715) (lf 8486322014807327686684) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015777091763) (lf 119859653148736) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862815) (lf 828744804740546580) (lf 140202833862815) (lf 140202833862815)) (lf 83571944030232)) (node (node (lf 837756402579759250) (lf 116560715481132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288670369) (lf 1008926177526284372) (lf 106115288670369) (lf 106115288670369)) (node (lf 130857051963562) (lf 891797395594592282) (lf 130857051963562) (lf 130857051963562)) (lf 14631256075)) (node (node (lf 8264866511433774596240) (lf 864790089602433076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490512009) (lf 12349177868) (lf 13490512009) (lf 13490512009)) (node (lf 3211529) (lf 7305793463174249873470) (lf 3211529) (lf 3211529)) (lf 1117015861950873696)))) (node (node (node (node (lf 548883) (lf 7379400274593406222360) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 1116991671688069172) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465223) (lf 12349374500) (lf 5436465223) (lf 5436465223)) (lf 3162395)) (node (node (lf 647215) (lf 1144030863785885720) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 119860996030548) (lf 12819226795) (lf 12819226795)) (node (lf 2023575) (lf 999900281473581064) (lf 2023575) (lf 2023575)) (lf 3277151)) (node (node (lf 6641530511650192507012) (lf 7822320292945868685340) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136902151184565) (lf 1035937872303718472) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709957996704) (lf 882786897804951572) (lf 123709957996704) (lf 123709957996704)) (lf 139648445939723)) (node (node (lf 87971467526284) (lf 7516815404) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 1117015867520909408) (lf 55530505150531) (lf 55530505150531)) (node (lf 2023635) (lf 7674728328156437577760) (lf 2023635) (lf 2023635)) (lf 119860189790215))) (node (node (node (lf 2483101701) (lf 1116976278525018136) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 9150593965840568942644) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 5460866824533992112136) (lf 16040845519) (lf 16040845519)) (lf 3195179)) (node (node (lf 3288473609) (lf 1116976278525575192) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 136351925076068) (lf 12282405043) (lf 12282405043)) (node (lf 15101239449) (lf 7305577262904345001996) (lf 15101239449) (lf 15101239449)) (lf 3244399)) (node (node (lf 13745439023113) (lf 119857237327900) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 1144037464076976200) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1612345848116068390) (lf 7674611229068567592982) (lf 1612345848116068390) (lf 1612345848116068390)) (lf 864790088797028363)) (node (node (lf 12819095707) (lf 123152819290156) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 9150621011627589025888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2039929) (lf 7674737337554715590692) (lf 2039929) (lf 2039929)) (lf 1008922873824018516))) (node (node (node (lf 188423) (lf 1144014371111223320) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 8265006136212335362102) (lf 96768164659336) (lf 96768164659336)) (node (lf 123709085573321) (lf 7674512142180183867400) (lf 123709085573321) (lf 123709085573321)) (lf 3359031)) (node (node (lf 1812111379) (lf 7379508363183486566428) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 119859652952128) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7305676342096147333132) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 954862082686615596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9371810785588751548590) (lf 17047437388) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 66528037642341) (lf 999881587628425238) (lf 66528037642341) (lf 66528037642341)) (lf 139650057429044)) (node (node (lf 123708011454623) (lf 1144014372990271540) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 87970057289736) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195139) (lf 891809490222497840) (lf 3195139) (lf 3195139)) (lf 126458468032614))) (node (node (node (lf 7379382255801213173892) (lf 8486367048604578218008) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 139650863153216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 7231844327605877866504) (lf 14698569875) (lf 14698569875)) (lf 3293511)) (node (node (lf 29138736029701) (lf 102265050988572) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 139652608032832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 7305604288900155785236) (lf 140202699612367) (lf 140202699612367)) (lf 1008889888475185176)) (node (node (lf 981886983952621714) (lf 12483166252) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 869299194036617376) (lf 139652608196692) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1648379043718479918) (lf 7305649331493499338784) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 12483166215)) (node (node (lf 8265006124671490523280) (lf 864790091213045812) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 936859236700815496) (lf 9396092940) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3326217) (lf 891817186803892286) (lf 3326217) (lf 3326217)) (lf 7517011975)))) (node (node (node (node (lf 1204357) (lf 9150287705672744402968) (lf 1204357) (lf 1204357)) (node (lf 55528357404677) (lf 954862083760619572) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731147) (lf 12349472816) (lf 7449731147) (lf 7449731147)) (lf 3440925)) (node (node (lf 1433745) (lf 1117012564556840984) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1117009268303659092) (lf 1450033) (lf 1450033)) (node (lf 1843413) (lf 7305766411889671651336) (lf 1843413) (lf 1843413)) (lf 3440993)) (node (node (lf 7822230220957885309060) (lf 900805694897848348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 954873079682203720) (lf 16711688377) (lf 16711688377)) (node (lf 1859779) (lf 936830093333495828) (lf 1859779) (lf 1859779)) (lf 109960223064108)) (node (node (lf 6375612447) (lf 116554944118828) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 136354072559716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1728691) (lf 891800694129475616) (lf 1728691) (lf 1728691)) (lf 109960223293512))) (node (node (node (lf 10000343173) (lf 7379508360984463310872) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1116991671688265780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 6272523563778688778248) (lf 53331750412361) (lf 53331750412361)) (lf 3457325)) (node (node (lf 5436219409) (lf 900805692213264412) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 139653413290086) (lf 12550856883) (lf 12550856883)) (node (lf 15101141145) (lf 7305586270103599759372) (lf 15101141145) (lf 15101141145)) (lf 3441009)) (node (node (lf 1261025489527685128) (lf 9150593952646429409308) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691405471) (lf 139651399319624) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108016365720846534) (lf 891813891356016662) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 954862086109429812)) (node (node (lf 1318945) (lf 7517012012) (lf 1318945) (lf 1318945)) (node (lf 13490512067) (lf 126451354222692) (lf 13490512067) (lf 13490512067)) (node (lf 25233924200) (lf 7674728331454972461094) (lf 25233924200) (lf 25233924200)) (lf 116557293158484))) (node (node (node (lf 1237127) (lf 119859250921496) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1008926175513018422) (lf 1400875) (lf 1400875)) (node (lf 114912791167120) (lf 6124994647185017716744) (lf 114912791167120) (lf 114912791167120)) (lf 3350935)) (node (node (lf 12013707411) (lf 8264952078723155656732) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 1116998268757835840) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101321435) (lf 8781415867995595816972) (lf 15101321435) (lf 15101321435)) (lf 83571943604235)) (node (node (lf 102815008792731) (lf 1116991671687872556) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 7517012044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1958091) (lf 6272631660065350516762) (lf 1958091) (lf 1958091)) (lf 1008906381149601846)) (node (node (lf 106113677893777) (lf 954865387664212020) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874309) (lf 114358336749576) (lf 57729796874309) (lf 57729796874309)) (node (lf 3293443) (lf 107764488405060) (lf 3293443) (lf 3293443)) (lf 17047437319))) (node (node (node (lf 614411) (lf 981894680130682904) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1008916280176803912) (lf 3288719399) (lf 3288719399)) (node (lf 186922681532436) (lf 720650714149552136) (lf 186922681532436) (lf 186922681532436)) (lf 3391821)) (node (node (lf 99516071190675) (lf 102265051185180) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1144037463540105280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9371954918371161129118) (lf 7305631310497920057364) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 83571944325144)) (node (node (lf 15944730714125) (lf 119859652853804) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1144037464882282580) (lf 5033746499) (lf 5033746499)) (node (lf 16040911023) (lf 7231871362397781671968) (lf 16040911023) (lf 16040911023)) (lf 900825487650652224)) (node (node (lf 2886000675) (lf 900818886621462580) (lf 2886000675) (lf 2886000675)) (node (lf 13893198019) (lf 12349259798) (lf 13893198019) (lf 13893198019)) (node (lf 3244303) (lf 891820485338775620) (lf 3244303) (lf 3244303)) (lf 17046470667)))) (node (node (node (node (lf 1335431) (lf 864774695634173976) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 1008926175378800692) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 13557497930) (lf 14027448523) (lf 14027448523)) (lf 3244321)) (node (node (lf 1695879) (lf 9150593950447406153752) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 14631256176) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843401) (lf 8191237149027105013768) (lf 1843401) (lf 1843401)) (lf 3539297)) (node (node (lf 10256524826167014998022) (lf 85768618475548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 119860190019656) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727093284) (lf 828750302432985110) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 14630092811)) (node (node (lf 4228112407) (lf 139652204494892) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 136354072559728) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040055) (lf 8191120070829955956772) (lf 2040055) (lf 2040055)) (lf 109958679560203))) (node (node (node (lf 11074117765) (lf 8264952076524132401176) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 1144040761269731380) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 5534689829625983565832) (lf 62128917192781) (lf 62128917192781)) (lf 3211569)) (node (node (lf 14026940557) (lf 1008892084880769052) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 900825483691229248) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3252619)) (node (node (lf 10805780631) (lf 1116978477548732444) (lf 10805780631) (lf 10805780631)) (node (lf 140200686117023) (lf 139651399417928) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108016365720617126) (lf 1071957876451164182) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008905281637974068)) (node (node (lf 53328528744465) (lf 1117019159478976556) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503794375) (lf 17046569060) (lf 15503794375) (lf 15503794375)) (node (lf 140204310257855) (lf 792726999885283370) (lf 140204310257855) (lf 140204310257855)) (lf 139652204494855))) (node (node (node (lf 79791760533807327459983364) (lf 1116994972370796568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550791339) (lf 1008906378800791606) (lf 12550791339) (lf 12550791339)) (node (lf 1745107) (lf 7674521149379438624776) (lf 1745107) (lf 1745107)) (lf 3506497)) (node (node (lf 12013756563) (lf 1144013271868014620) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 954868681635692608) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 882782499758440460) (lf 15101321423) (lf 15101321423)) (lf 810731504870522904)) (node (node (lf 120409073885339) (lf 100062269456428) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 1117019159478976588) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040878283) (lf 101165405372442) (lf 16040878283) (lf 16040878283)) (lf 1116992772206690358)) (node (node (lf 123705863905425) (lf 102266661896244) (lf 123705863905425) (lf 123705863905425)) (node (lf 12101532530700077023300) (lf 90169349013516) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3482023) (lf 111063023288394) (lf 3482023) (lf 3482023)) (lf 123152013983755))) (node (node (node (lf 80999653353768227677749252) (lf 83570400526360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 139651400024136) (lf 4228243495) (lf 4228243495)) (node (lf 117112082825364) (lf 7305658325498614562824) (lf 117112082825364) (lf 117112082825364)) (lf 3539277)) (node (node (lf 86321931657349) (lf 7379562406379015110684) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 139650862448704) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818464) (lf 6493992585651732906004) (lf 193520556818464) (lf 193520556818464)) (lf 810733703893778460)) (node (node (lf 1279038238836817932) (lf 109956263641132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 139652204626004) (lf 15235326147) (lf 15235326147)) (node (lf 140203773452463) (lf 828755800662294560) (lf 140203773452463) (lf 140203773452463)) (lf 105559827677195)) (node (node (lf 15235063971) (lf 900818889037381684) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 90170691190816) (lf 44535388921925) (lf 44535388921925)) (node (lf 3162391) (lf 8191291226307494019142) (lf 3162391) (lf 3162391)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 286725) (lf 6641530511643681980440) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1008905279020564532) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 108862389141536) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3408153)) (node (node (lf 10470162573) (lf 954846690597830680) (lf 10470162573) (lf 10470162573)) (node (lf 12819243183) (lf 12483166284) (lf 12819243183) (lf 12819243183)) (node (lf 1826967) (lf 882806691161735176) (lf 1826967) (lf 1826967)) (lf 3490133)) (node (node (lf 117108525670533) (lf 9150449837458353291292) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 954873077803089992) (lf 16711622839) (lf 16711622839)) (node (lf 15101321377) (lf 855785094202769428) (lf 15101321377) (lf 15101321377)) (lf 1035913685262712860)) (node (node (lf 87971467575444) (lf 14630354988) (lf 87971467575444) (lf 87971467575444)) (node (lf 8338874188302428700867) (lf 1144050659022012500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1657386792661942320) (lf 101165808025632) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 109960223096904))) (node (node (node (lf 873787397950718084) (lf 83569594957848) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 1008905279289163828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 13154189380) (lf 14966972619) (lf 14966972619)) (lf 3211559)) (node (node (lf 1140957193) (lf 139648178094104) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1117015865373425760) (lf 12953460911) (lf 12953460911)) (node (lf 2039961) (lf 8191291192222633558024) (lf 2039961) (lf 2039961)) (lf 3539301)) (node (node (lf 6715326495144419672198) (lf 9150539909450900865052) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1008916274405441608) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 6493992586751244533782) (lf 57731273252903) (lf 57731273252903)) (lf 17046011911)) (node (node (lf 12819112095) (lf 136354072559660) (lf 12819112095) (lf 12819112095)) (node (lf 116561454579844) (lf 1117015860944076896) (lf 116561454579844) (lf 116561454579844)) (node (lf 2023655) (lf 7305793448880598712356) (lf 2023655) (lf 2023655)) (lf 126450682920971))) (node (node (node (lf 7231862348606289805445) (lf 1144013271599579160) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 864791189114060854) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192721) (lf 828743704423596040) (lf 62128917192721) (lf 62128917192721)) (lf 3473717)) (node (node (lf 14027071633) (lf 6715425576528734748700) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 900825486107148352) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 6272640659568023879692) (lf 122060489179290) (lf 122060489179290)) (lf 3473785)) (node (node (lf 12416393365) (lf 139648446627868) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866527) (lf 14630551628) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 8191246163922941165590) (lf 66528037642343) (lf 66528037642343)) (lf 98963563118603)) (node (node (lf 106113677910173) (lf 7084369478396991160372) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 139654620708976) (lf 1646665) (lf 1646665)) (node (lf 140203706269886) (lf 7674728336952530599984) (lf 140203706269886) (lf 140203706269886)) (lf 123159932829707))) (node (node (node (lf 10268844169) (lf 981890282084106264) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 119859653853248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 6125039683181291503624) (lf 1728707) (lf 1728707)) (lf 3211591)) (node (node (lf 29139004465171) (lf 819740901605031964) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 1035947773948379200) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070927) (lf 7674521155976508391444) (lf 14967070927) (lf 14967070927)) (lf 954846692946640920)) (node (node (lf 981871590655615122) (lf 14631256108) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115624272048) (lf 119860995326036) (lf 106115624272048) (lf 106115624272048)) (node (lf 1957999) (lf 7674755346455666966554) (lf 1957999) (lf 1957999)) (lf 12483067915)) (node (node (lf 8265006124671624773784) (lf 7822284277342989189172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027399365) (lf 107761535320076) (lf 14027399365) (lf 14027399365)) (node (lf 3227913) (lf 7674728344649111994430) (lf 3227913) (lf 3227913)) (lf 139653010219104)))) (node (node (node (node (lf 548899) (lf 7822122132363240767512) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 139650056945716) (lf 55528357404707) (lf 55528357404707)) (node (lf 6376005711) (lf 107763145932836) (lf 6376005711) (lf 6376005711)) (lf 3195163)) (node (node (lf 81605370723245044590002182) (lf 1008926173499752472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1008922877246570580) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 101164197412872) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 8265042150715703230492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1117002666804346952) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 7674737328758622568468) (lf 1892579) (lf 1892579)) (lf 98959536521227)) (node (node (lf 2214846491) (lf 17046274092) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 139653010899040) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023603) (lf 8191237162221244547104) (lf 2023603) (lf 2023603)) (lf 119860190306376))) (node (node (node (lf 4630585349) (lf 139648177635352) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 1144037462734798900) (lf 15503515811) (lf 15503515811)) (node (lf 8781650092566125297862) (lf 5682227753418909384712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3309867)) (node (node (lf 5435957257) (lf 139648178192408) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 17047175268) (lf 12550840499) (lf 12550840499)) (node (lf 16711852233) (lf 6051207673089068548108) (lf 16711852233) (lf 16711852233)) (lf 3285391)) (node (node (lf 18143619768329) (lf 1117012564825276444) (lf 18143619768329) (lf 18143619768329)) (node (lf 1432179319744348190) (lf 1035937872303915080) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 131407143526599) (lf 7674638250666331865110) (lf 131407143526599) (lf 131407143526599)) (lf 900818890580885556)) (node (node (lf 14966579355) (lf 1117015860944044076) (lf 14966579355) (lf 14966579355)) (node (lf 12027736542807803314182) (lf 1117015860944175200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 25233924200) (lf 8191246171619522560036) (lf 25233924200) (lf 25233924200)) (lf 1008922871206674443))) (node (node (node (lf 319495) (lf 864793393237590040) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 864791190724673590) (lf 101166211170440) (lf 101166211170440)) (node (lf 123709085524113) (lf 8191020976244990836744) (lf 123709085524113) (lf 123709085524113)) (lf 3522871)) (node (node (lf 1812127763) (lf 810733699934355484) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 1008911876090331200) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576312652513787934) (lf 7453250294686092181516) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3219847)) (node (node (lf 1269787) (lf 119858847449132) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 123152013983820) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 62129454227529) (lf 7231844337501482516506) (lf 62129454227529) (lf 62129454227529)) (lf 139650056749067)) (node (node (lf 88521223381137) (lf 864793395116638260) (lf 88521223381137) (lf 88521223381137)) (node (lf 57729796874311) (lf 96766150443016) (lf 57729796874311) (lf 57729796874311)) (node (lf 3227907) (lf 104465953521726) (lf 3227907) (lf 3227907)) (lf 126458467762187))) (node (node (node (lf 106507) (lf 864774698855563288) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 109963645648968) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 7305631303900850290696) (lf 1744981) (lf 1744981)) (lf 3342663)) (node (node (lf 46732801155093) (lf 954865386053599260) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1008911876358930496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612319) (lf 6125039689778361270292) (lf 140202699612319) (lf 140202699612319)) (lf 83571944226840)) (node (node (lf 1286173) (lf 136351925076012) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 1008922871475208276) (lf 106115221553312) (lf 106115221553312)) (node (lf 1648378493358686254) (lf 7674584212968361459744) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12483166219)) (node (node (lf 1335331) (lf 864790092018352180) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 87970862596116) (lf 1663051) (lf 1663051)) (node (lf 3195149) (lf 936853183077679166) (lf 3195149) (lf 3195149)) (lf 9060614244)))) (node (node (node (node (lf 1335429) (lf 1144000077459849240) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 954862084565925940) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 114361021104176) (lf 6375989319) (lf 6375989319)) (lf 3490077)) (node (node (lf 1695889) (lf 139652607705112) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 139652205330516) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745097) (lf 855758702970912776) (lf 1745097) (lf 1745097)) (lf 3473761)) (node (node (lf 30238247673875) (lf 9150485866255372320796) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622809) (lf 9150539933640156676168) (lf 16711622809) (lf 16711622809)) (node (lf 1859747) (lf 999880488116797460) (lf 1859747) (lf 1859747)) (lf 5100634123)) (node (node (lf 2080595991) (lf 1035944469373550636) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150469) (lf 17047437412) (lf 55530505150469) (lf 55530505150469)) (node (lf 135255098540210) (lf 936836690403262496) (lf 135255098540210) (lf 135255098540210)) (lf 109957874253835))) (node (node (node (lf 11074084997) (lf 810731500911099928) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 139650057142324) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192783) (lf 6493884492663606050824) (lf 62128917192783) (lf 62128917192783)) (lf 3506477)) (node (node (lf 9731940489) (lf 85767007600668) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 136351925076080) (lf 12282388643) (lf 12282388643)) (node (lf 16711950489) (lf 7674521151578461880332) (lf 16711950489) (lf 16711950489)) (lf 3457393)) (node (node (lf 1261025489527668744) (lf 1144037461124186140) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200686117051) (lf 1035937872975020104) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108016365720846502) (lf 936849887629803542) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954862082686615563)) (node (node (lf 35736342732825) (lf 136347495727148) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 1117019159478976612) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712130745) (lf 7674737338654227218470) (lf 16712130745) (lf 16712130745)) (lf 116555749425163))) (node (node (node (lf 1368199) (lf 1008908581313708056) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 119858982060086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329751184) (lf 6493929528659879837704) (lf 123159329751184) (lf 123159329751184)) (lf 3408193)) (node (node (lf 14161191059) (lf 810733701544968220) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 981901279884902464) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025195727) (lf 828759097855049740) (lf 123710025195727) (lf 123710025195727)) (lf 85770966892555)) (node (node (lf 120407194837147) (lf 139650056749100) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 136347495727180) (lf 1581121) (lf 1581121)) (node (lf 1958059) (lf 7453232287984164061210) (lf 1958059) (lf 1958059)) (lf 100064618643510)) (node (node (lf 123705863938193) (lf 119859251150900) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 9127657480) (lf 44535120437257) (lf 44535120437257)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163)) (lf 17047437447))) (node (node (node (lf 1155085) (lf 1144024266716020760) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 109963645845576) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 6272631650169745866760) (lf 186922681532436) (lf 186922681532436)) (lf 3440973)) (node (node (lf 99516339626131) (lf 102265051283484) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1035933474257403968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7674566191972782178324) (lf 1843297) (lf 1843297)) (lf 1116976279532273688)) (node (node (lf 18143888187405) (lf 105559827677228) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1035944469373681748) (lf 13356277955) (lf 13356277955)) (node (lf 17114718415) (lf 7305658338692754096160) (lf 17114718415) (lf 17114718415)) (lf 954868683179196480)) (node (node (lf 11208532131) (lf 7822320306140008218676) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 114359276273686) (lf 14698537163) (lf 14698537163)) (node (lf 3260687) (lf 8191291225207982391364) (lf 3260687) (lf 3260687)) (lf 126451354222599)))) (node (node (node (node (lf 1597575) (lf 83567984345112) (lf 1597575) (lf 1597575)) (node (lf 98967120789636) (lf 119858847842356) (lf 98967120789636) (lf 98967120789636)) (node (lf 14027448519) (lf 13960151120) (lf 14027448519) (lf 14027448519)) (lf 3277089)) (node (node (lf 1433759) (lf 1144037460855750680) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 136354073100408) (lf 62126769446957) (lf 62126769446957)) (node (lf 2040033) (lf 882780300735184904) (lf 2040033) (lf 2040033)) (lf 3391845)) (node (node (lf 10256632915856606773254) (lf 1116978477548535836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454634) (lf 1035947774485250120) (lf 104466155454634) (lf 104466155454634)) (node (lf 195719848296484) (lf 7305631311597431685142) (lf 195719848296484) (lf 195719848296484)) (lf 123151745122315)) (node (node (lf 6375596055) (lf 123159932829740) (lf 6375596055) (lf 6375596055)) (node (lf 116561655931074) (lf 17047437424) (lf 116561655931074) (lf 116561655931074)) (node (lf 16712130743) (lf 765702103586127908) (lf 16712130743) (lf 16712130743)) (lf 1117002667811340360))) (node (node (node (lf 13221601413) (lf 810731502521712664) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 1116991671688364084) (lf 12416508041) (lf 12416508041)) (node (lf 62127843418129) (lf 5682263782215928414216) (lf 62127843418129) (lf 62127843418129)) (lf 3309873)) (node (node (lf 10805715081) (lf 85768618213404) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7822320312737077985344) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 7231844329804901122060) (lf 122610245001371) (lf 122610245001371)) (lf 3375481)) (node (node (lf 12416393367) (lf 139648446529564) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309487) (lf 1144050658216706120) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870067985174806694) (lf 7305793441184017317910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008905279020367883)) (node (node (lf 53330676293657) (lf 139653412601900) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893165251) (lf 139654620708964) (lf 13893165251) (lf 13893165251)) (node (lf 140203773386943) (lf 101166479114282) (lf 140203773386943) (lf 140203773386943)) (lf 139652204912724))) (node (node (node (lf 9740205138888510980100) (lf 139650460221464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550758563) (lf 100063075139638) (lf 12550758563) (lf 12550758563)) (node (lf 14698586323) (lf 675614717875765256) (lf 14698586323) (lf 14698586323)) (lf 3522881)) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 170428463505446) (lf 9150539929242110165056) (lf 170428463505446) (lf 170428463505446)) (node (lf 17114603743) (lf 7674737324360576057356) (lf 17114603743) (lf 17114603743)) (lf 102264783036440)) (node (node (lf 102815008776339) (lf 139650190983212) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926222913568) (lf 136347495825484) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040878251) (lf 7305793443383040573466) (lf 16040878251) (lf 16040878251)) (lf 109963646132296)) (node (node (lf 123708011454617) (lf 1116994974249844788) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101532530700077006856) (lf 91268860657676) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3514795) (lf 114361558171728) (lf 3514795) (lf 3514795)) (lf 1035951068658057312))) (node (node (node (lf 86321394720901) (lf 1116976278525280280) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 116560715481164) (lf 7449468967) (lf 7449468967)) (node (lf 1728711) (lf 6494019600652427411464) (lf 1728711) (lf 1728711)) (lf 3178833)) (node (node (lf 99516339658901) (lf 7822284264148849655836) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 1035933474928508992) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457250336) (lf 738671709728833556) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 819740903148535836)) (node (node (lf 1279039888305586188) (lf 119860189790252) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 1035944470044786772) (lf 13624729795) (lf 13624729795)) (node (lf 1144045712428351662) (lf 882806692772347936) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1035933476472012864)) (node (node (lf 11476983971) (lf 9150485879449511854132) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 91270202834976) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227927) (lf 936857581124190278) (lf 3227927) (lf 3227927)) (lf 139653412601867))))) (node (node (node (node (node (lf 548869) (lf 837755302798655512) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 98962758008884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920055308) (lf 114359947362336) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3490073)) (node (node (lf 10470137988) (lf 954846691403137048) (lf 10470137988) (lf 10470137988)) (node (lf 16040468655) (lf 136351925076044) (lf 16040468655) (lf 16040468655)) (node (lf 2023623) (lf 891813890416492552) (lf 2023623) (lf 2023623)) (lf 3539285)) (node (node (lf 117110136348821) (lf 1144019868937879580) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 119860189823048) (lf 12953526453) (lf 12953526453)) (node (lf 123710025113761) (lf 999900282278887444) (lf 123710025113761) (lf 123710025113761)) (lf 85769423388683)) (node (node (lf 87971467575436) (lf 123151745384492) (lf 87971467575436) (lf 87971467575436)) (node (lf 1613893) (lf 123159932862560) (lf 1613893) (lf 1613893)) (node (lf 1657386792259289136) (lf 1071957877122252832) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 954873081225707592))) (node (node (node (lf 872488965) (lf 1035911484024389656) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8486511179185817124916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 13556842570) (lf 16040714443) (lf 16040714443)) (lf 3309863)) (node (node (lf 3288473613) (lf 1035911484695953432) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 126456320278628) (lf 12953460881) (lf 12953460881)) (node (lf 15101239497) (lf 936823496263729160) (lf 15101239497) (lf 15101239497)) (lf 3359079)) (node (node (lf 1253401) (lf 1144030864054321180) (lf 1253401) (lf 1253401)) (node (lf 35738356211759) (lf 8486511190180933402696) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231)) (lf 17046011915)) (node (node (lf 14966595743) (lf 17047437356) (lf 14966595743) (lf 14966595743)) (node (lf 116561655931012) (lf 139653009932384) (lf 116561655931012) (lf 116561655931012)) (node (lf 16577781943) (lf 7674728330355460833316) (lf 16577781943) (lf 16577781943)) (lf 119860995612756))) (node (node (node (lf 1105927) (lf 7084369463003828371480) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 7822284278442500816950) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101553901283135817486237712) (lf 7010429355525432049672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3506485)) (node (node (lf 14027202705) (lf 837768497206820892) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 9150485886046581620800) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410617757850) (lf 6494019602851450667020) (lf 120410617757850) (lf 120410617757850)) (lf 3506553)) (node (node (lf 10805780617) (lf 1144050655263916060) (lf 10805780617) (lf 10805780617)) (node (lf 140200551833759) (lf 14630649932) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129454243913) (lf 891795196571336726) (lf 62129454243913) (lf 62129454243913)) (lf 1116991672695062580)) (node (node (lf 123705863954589) (lf 8264961099116549947444) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453701) (lf 76974940848136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1148553160883421374) (lf 882802290967740464) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 14630551559))) (node (node (node (lf 13490069641) (lf 8265006119719660945432) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 105565599334464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 828750301493461000) (lf 1728659) (lf 1728659)) (lf 3227975)) (node (node (lf 29139004497941) (lf 1144014371379658780) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 119859653247040) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587355) (lf 675621314945531924) (lf 17114587355) (lf 17114587355)) (lf 954846689523597323)) (node (node (lf 981886983952629915) (lf 123157785346092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115624272032) (lf 119860995424340) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129856897103) (lf 8781559990880253329434) (lf 62129856897103) (lf 62129856897103)) (lf 126456320548966)) (node (node (lf 8265006124671624773776) (lf 981890283963154484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490495625) (lf 111060070252556) (lf 13490495625) (lf 13490495625)) (node (lf 3260681) (lf 882809987549134910) (lf 3260681) (lf 3260681)) (lf 126452897726564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645111464624152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 981901279079596084) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449747535) (lf 111061680865316) (lf 7449747535) (lf 7449747535)) (lf 3277083)) (node (node (lf 1187975) (lf 119856968794136) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 116560715612244) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 1071957875511640072) (lf 14966907031) (lf 14966907031)) (lf 3342687)) (node (node (lf 7822230220957885309074) (lf 900805694092541980) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 139651399123016) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 8191246162823429537812) (lf 15504007363) (lf 15504007363)) (lf 12482609163)) (node (node (lf 2214846487) (lf 119860995194924) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 126458467762276) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859795) (lf 882793494874718240) (lf 1859795) (lf 1859795)) (lf 119860189790219))) (node (node (node (lf 2483134469) (lf 837768496938385432) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 1035926877187637300) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (lf 3391789)) (node (node (lf 3288604689) (lf 1144050654995480600) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 126456320360550) (lf 12148170915) (lf 12148170915)) (node (lf 14295834777) (lf 6272568601973985820684) (lf 14295834777) (lf 14295834777)) (lf 3342703)) (node (node (lf 18143619751945) (lf 1008892085149630492) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 109958679789640) (lf 106115691405495) (lf 106115691405495)) (node (lf 127008828350631) (lf 855785094336987158) (lf 127008828350631) (lf 127008828350631)) (lf 900818886352863243)) (node (node (lf 12819095703) (lf 139653009899564) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 139653010030688) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 25233924200) (lf 936849888703545382) (lf 25233924200) (lf 25233924200)) (lf 116554944118795))) (node (node (node (lf 581639) (lf 102264782553112) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 8486457137089800208438) (lf 101166882275464) (lf 101166882275464)) (node (lf 123159329751240) (lf 666607518621007880) (lf 123159329751240) (lf 123159329751240)) (lf 3309887)) (node (node (lf 10134659219) (lf 7822230220953321111580) (lf 10134659219) (lf 10134659219)) (node (lf 101167217918116) (lf 105559827775552) (lf 101167217918116) (lf 101167217918116)) (node (lf 1576312652513787934) (lf 7674611223571009454092) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3416479)) (node (node (lf 10404098780955983101962) (lf 1008905279020367916) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9371810785588751483038) (lf 1117015860944044108) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500738633) (lf 7305631313796454940698) (lf 66527500738633) (lf 66527500738633)) (lf 864791193073483830)) (node (node (lf 106113677893785) (lf 900822192135667764) (lf 106113677893785) (lf 106113677893785)) (node (lf 44535120453641) (lf 12349145096) (lf 44535120453641) (lf 44535120453641)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619)) (lf 14630649867))) (node (node (node (lf 221195) (lf 9150449835259330035736) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 954873084648259656) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 22817710148) (lf 7674566185375712411656) (lf 22817710148) (lf 22817710148)) (lf 3457353)) (node (node (lf 46732801187861) (lf 119859250954268) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1008911877164236864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 828750302298767380) (lf 17114587343) (lf 17114587343)) (lf 83569594793995)) (node (node (lf 18143888236565) (lf 17047175212) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1008922872280514644) (lf 4765294659) (lf 4765294659)) (node (lf 17114718439) (lf 738678306798600224) (lf 17114718439) (lf 17114718439)) (lf 136351925198968)) (node (node (lf 2617548835) (lf 9150449850652492824628) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 12349243412) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)) (lf 7517011979)))) (node (node (node (node (lf 1597573) (lf 810731499300421656) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 9150539922645040398388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 11812012080) (lf 7449731143) (lf 7449731143)) (lf 3522845)) (node (node (lf 1302663) (lf 1008889886126374936) (lf 1302663) (lf 1302663)) (node (lf 62125695688749) (lf 123159933567072) (lf 62125695688749) (lf 62125695688749)) (node (lf 2040021) (lf 7305793433487435923464) (lf 2040021) (lf 2040021)) (lf 3490145)) (node (node (lf 30238650343447) (lf 1144024266984456220) (lf 30238650343447) (lf 30238650343447)) (node (lf 9150449853405433594008) (lf 1144030867007111240) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195720049893444) (lf 7305604289999667413014) (lf 195720049893444) (lf 195720049893444)) (lf 116553870049287)) (node (node (lf 4228112411) (lf 116555749425196) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 126458467844198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114800375) (lf 828755800930730020) (lf 17114800375) (lf 17114800375)) (lf 1035937874518523976))) (node (node (node (lf 13221568645) (lf 7822230218754297856024) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 1035926877858742324) (lf 12416508069) (lf 12416508069)) (node (lf 53331750395977) (lf 7305541231908302716936) (lf 53331750395977) (lf 53331750395977)) (lf 3522861)) (node (node (lf 10805715085) (lf 954848888547016732) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 17047175280) (lf 12282388627) (lf 12282388627)) (node (lf 16711753881) (lf 7231817308207136849932) (lf 16711753881) (lf 16711753881)) (lf 3482023)) (node (node (lf 88520954929301) (lf 1035913683048103964) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117047) (lf 9150620998433449492552) (lf 140200686117047) (lf 140200686117047)) (node (lf 1071983720075411622) (lf 999900282413105174) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 119858848129076)) (node (node (lf 53328528777241) (lf 17046470700) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893181639) (lf 139653412601956) (lf 13893181639) (lf 13893181639)) (node (lf 16712122552) (lf 891803992664358950) (lf 16712122552) (lf 16712122552)) (lf 1117009264881107028))) (node (node (node (lf 1630343) (lf 102264782749720) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 119858982158390) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322158224) (lf 828744803935240200) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440961)) (node (node (lf 10403111059) (lf 810733702350274588) (lf 10403111059) (lf 10403111059)) (node (lf 101167217803412) (lf 8265096213702441074752) (lf 101167217803412) (lf 101167217803412)) (node (lf 140202833862875) (lf 792710507210866700) (lf 140202833862875) (lf 140202833862875)) (lf 116557292929035)) (node (node (lf 102814874558611) (lf 954863182198259756) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 17046470732) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859755) (lf 7453250302382673575962) (lf 1859755) (lf 1859755)) (lf 1035927978913873974)) (node (node (lf 123708011454621) (lf 1008908583192756276) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 81373255860236) (lf 57729259970569) (lf 57729259970569)) (node (lf 3326211) (lf 999907981276201030) (lf 3326211) (lf 3326211)) (lf 17047437323))) (node (node (node (lf 42333143965709) (lf 119856968597528) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 109963645943880) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 6493992579054663139336) (lf 186922681532436) (lf 186922681532436)) (lf 3457357)) (node (node (lf 117108525670547) (lf 1116994972639232028) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 105560633278528) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332689952801) (lf 8191075026037589147668) (lf 53332689952801) (lf 53332689952801)) (lf 139648178380824)) (node (node (lf 1279039888305635348) (lf 105560632983596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 116555749556308) (lf 13624713411) (lf 13624713411)) (node (lf 17114718383) (lf 7674593220167616217120) (lf 17114718383) (lf 17114718383)) (lf 119859653435456)) (node (node (lf 11476967587) (lf 8265042163909842763828) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 93468823470106) (lf 14698504387) (lf 14698504387)) (node (lf 3293455) (lf 936856481612562500) (lf 3293455) (lf 3293455)) (lf 126452897808486)))) (node (node (node (node (lf 1335443) (lf 954846689523761176) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 119858847940660) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1507432) (lf 14966989007) (lf 14966989007)) (lf 3178789)) (node (node (lf 1695903) (lf 1035911484024848408) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 17047437498) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843353) (lf 7674737322161552801800) (lf 1843353) (lf 1843353)) (lf 3424613)) (node (node (lf 12282175639) (lf 981901277468983324) (lf 12282175639) (lf 12282175639)) (node (lf 104466155454618) (lf 119860190117960) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727093284) (lf 8191075027137100775446) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 126450682658827)) (node (node (lf 6375858207) (lf 14630551596) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 139654621511800) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114783975) (lf 792723701350400036) (lf 17114783975) (lf 17114783975)) (lf 139651399606344))) (node (node (node (lf 11074183301) (lf 8486313005409049673752) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 139650057240628) (lf 12416589989) (lf 12416589989)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (lf 3375413)) (node (node (lf 11879456905) (lf 1035913683047645212) (lf 11879456905) (lf 11879456905)) (node (lf 20669964324) (lf 981894682815037504) (lf 20669964324) (lf 20669964324)) (node (lf 120410684874907) (lf 7305631306099873546252) (lf 120410684874907) (lf 120410684874907)) (lf 3408249)) (node (node (lf 88520954912905) (lf 1035913683719208988) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309471) (lf 119860995194956) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454243941) (lf 7674728322658879438870) (lf 62129454243941) (lf 62129454243941)) (lf 98962757812235)) (node (node (lf 53330676293649) (lf 136347495825452) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 1117019159479058534) (lf 15503777987) (lf 15503777987)) (node (lf 140204243271902) (lf 7674728333653995716650) (lf 140204243271902) (lf 140204243271902)) (lf 139652204494859))) (node (node (node (lf 9740205143287027277830) (lf 7379562404179991855128) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266259726498) (lf 900825491073204288) (lf 102266259726498) (lf 102266259726498)) (node (lf 14295916739) (lf 5903651732698609958920) (lf 14295916739) (lf 14295916739)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 7822239228152575868956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428463505430) (lf 1144030866470240320) (lf 170428463505430) (lf 170428463505430)) (node (lf 15101321375) (lf 891789699013197836) (lf 15101321375) (lf 15101321375)) (lf 864774700399067160)) (node (node (lf 120409073901723) (lf 109963645616172) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 17046569036) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040681643) (lf 882790196339834906) (lf 16040681643) (lf 16040681643)) (lf 116560715481099)) (node (node (lf 123708011454609) (lf 139650460450868) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512069) (lf 93467883945996) (lf 13490512069) (lf 13490512069)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567)) (lf 1035951066443415563))) (node (node (node (lf 85771571798148) (lf 139648177897496) (lf 85771571798148) (lf 85771571798148)) (node (lf 7449600047) (lf 14631256140) (lf 7449600047) (lf 7449600047)) (node (lf 1728663) (lf 828755799051681800) (lf 1728663) (lf 1728663)) (lf 3342673)) (node (node (lf 99516071190661) (lf 981890282352541724) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 9150620994035402981440) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457250336) (lf 7305676346494193844244) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 900805696441352220)) (node (node (lf 88521223397525) (lf 1117002666804314156) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 62129856716849) (lf 891813892027105312) (lf 62129856716849) (lf 62129856716849)) (lf 1035933474257109003)) (node (node (lf 12013854883) (lf 1144024268595068980) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 96767761055776) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277079) (lf 999907975907491910) (lf 3277079) (lf 3277079)) (lf 136348502524016))))) (node (node (node (node (node (lf 286739) (lf 7084252369413516525592) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 98963563315252) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 10738270240) (lf 5436465227) (lf 5436465227)) (lf 3522841)) (node (node (lf 647185) (lf 9150539907251877609496) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 17047175244) (lf 11745452199) (lf 11745452199)) (node (lf 1630359) (lf 936849886690279432) (lf 1630359) (lf 1630359)) (lf 3244383)) (node (node (lf 117110136283269) (lf 900805692481929244) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703129) (lf 109957874286664) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101206689) (lf 7305793440084505690132) (lf 15101206689) (lf 15101206689)) (lf 1116978478555529244)) (node (node (lf 86321998758028) (lf 6711509036) (lf 86321998758028) (lf 86321998758028)) (node (lf 55530236715075) (lf 123159932960864) (lf 55530236715075) (lf 55530236715075)) (node (lf 2023651) (lf 7305793446681575456800) (lf 2023651) (lf 2023651)) (lf 954873077803057163))) (node (node (node (lf 1409359877) (lf 83570400264216) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1008905280094470196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 13959495760) (lf 16040714439) (lf 16040714439)) (lf 3162411)) (node (node (lf 2214731785) (lf 9150620972045170425880) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 12483166308) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950549) (lf 999873891047030792) (lf 16711950549) (lf 16711950549)) (lf 3457383)) (node (node (lf 18143619768341) (lf 119857237229596) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211743) (lf 9150593976835685220424) (lf 35738356211743) (lf 35738356211743)) (node (lf 1612349146718330918) (lf 6494019608349008805910) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 864790093561856052)) (node (node (lf 10671579287) (lf 123152013983788) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 1035951067114553440) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023607) (lf 882795693897973796) (lf 2023607) (lf 2023607)) (lf 119860995194891))) (node (node (node (lf 73735) (lf 8486322012608304431128) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 981890284097372214) (lf 101166882275492) (lf 101166882275492)) (node (lf 101553901350691461298454544) (lf 7305577260705321746440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3522869)) (node (node (lf 1543675923) (lf 7084360458003596869660) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 954868679756578880) (lf 101716973740181) (lf 101716973740181)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (lf 3539321)) (node (node (lf 12416458905) (lf 98961147199532) (lf 12416458905) (lf 12416458905)) (node (lf 7084410014100092207262) (lf 136354072559692) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66527500755017) (lf 936831192845123606) (lf 66527500755017) (lf 66527500755017)) (lf 1116991671687872523)) (node (node (lf 106113677910169) (lf 819754095744565300) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259987013) (lf 81372987424776) (lf 57729259987013) (lf 57729259987013)) (node (lf 3187075) (lf 7674737344151785357360) (lf 3187075) (lf 3187075)) (lf 14630551563))) (node (node (node (lf 13490135177) (lf 864774698050256920) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 105565599432768) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 7010483398720960593928) (lf 14698569923) (lf 14698569923)) (lf 3260743)) (node (node (lf 46731190542357) (lf 864793393506025500) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 1117012567241195584) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 7231817312605183361044) (lf 14967070879) (lf 14967070879)) (lf 119856969080856)) (node (node (lf 981886983818403986) (lf 12483067948) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115624206496) (lf 1117012568583372884) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129856897071) (lf 6125057710773940551712) (lf 62129856897071) (lf 62129856897071)) (lf 126456320278539)) (node (node (lf 8265006124671624741008) (lf 8265006135112823734324) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027399305) (lf 114358605185036) (lf 14027399305) (lf 14027399305)) (node (lf 3293449) (lf 7674737351848366751806) (lf 3293449) (lf 3293449)) (lf 126450683117579)))) (node (node (node (node (lf 1106053) (lf 702645112269930520) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 8265096207105371308084) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 111062083518506) (lf 6375989323) (lf 6375989323)) (lf 3391773)) (node (node (lf 1302673) (lf 119856968892440) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 116560715710548) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568218308758) (lf 7231979435594699227144) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3408225)) (node (node (lf 7822230218758660702340) (lf 8486403079600620503068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 8265096218100487585864) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 891794097059708948) (lf 15504007331) (lf 15504007331)) (lf 105557411594251)) (node (node (lf 4228128799) (lf 1008922871206674476) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 14630649956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763)) (lf 1008916276754251848))) (node (node (node (lf 9463472261) (lf 7084360455804573614104) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 98963563511860) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434573) (lf 6051162634893771505672) (lf 62127843434573) (lf 62127843434573)) (lf 3440941)) (node (node (lf 5436088337) (lf 810733698323677212) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 1117019163908309094) (lf 12148170899) (lf 12148170899)) (node (lf 16711950537) (lf 6493929530858903093260) (lf 16711950537) (lf 16711950537)) (lf 3408241)) (node (node (lf 1261025489527685140) (lf 1008892085954936860) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691405487) (lf 1117002666804543560) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143297191) (lf 882806692101259286) (lf 131407143297191) (lf 131407143297191)) (lf 98961147199499)) (node (node (lf 14966841503) (lf 126450683117612) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1144050659827318880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3080313) (lf 7305793449980110340134) (lf 3080313) (lf 3080313)) (lf 1035944471588290644))) (node (node (node (lf 1122439) (lf 954865385785163800) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 1144030865799151670) (lf 101166882259080) (lf 101166882259080)) (node (lf 1008921229322158224) (lf 5903633718300100444168) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326271)) (node (node (lf 10403094675) (lf 981883685282676764) (lf 10403094675) (lf 10403094675)) (node (lf 101167217918100) (lf 105560633081920) (lf 101167217918100) (lf 101167217918100)) (node (lf 192420910841886) (lf 765688909446594572) (lf 192420910841886) (lf 192420910841886)) (lf 3383707)) (node (node (lf 1270031589404983306) (lf 98962757812268) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9371810785588483047582) (lf 126450683117644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 66528037642313) (lf 7674566195271317061658) (lf 66528037642313) (lf 66528037642313)) (lf 900819990092513334)) (node (node (lf 123705863938201) (lf 102266661601332) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259986953) (lf 108860778528776) (lf 57729259986953) (lf 57729259986953)) (node (lf 3260675) (lf 936856486981271620) (lf 3260675) (lf 3260675)) (lf 136354072682616))) (node (node (node (lf 352267) (lf 1144019868669444120) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 119860190724168) (lf 3288719403) (lf 3288719403)) (node (lf 22817710100) (lf 8191075019440519381000) (lf 22817710100) (lf 22817710100)) (lf 3162443)) (node (node (lf 86321931657363) (lf 1008908581582143516) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 9150593972437638709312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 7231844334202947633172) (lf 17114587295) (lf 17114587295)) (lf 1035911486239457304)) (node (node (lf 18143888236557) (lf 954868679756480556) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 16040911055) (lf 828753601639006240) (lf 16040911055) (lf 16040911055)) (lf 17047175179)) (node (node (lf 2885984291) (lf 1144019870548492340) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 108861583835156) (lf 120410416439491) (lf 120410416439491)) (node (lf 3211535) (lf 8191246189211708604484) (lf 3211535) (lf 3211535)) (lf 17046470663)))) (node (node (node (node (lf 1204359) (lf 102264782290968) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 1144030865664933940) (lf 12148056227) (lf 12148056227)) (node (lf 7449862223) (lf 13154844740) (lf 7449862223) (lf 7449862223)) (lf 3178785)) (node (node (lf 1433735) (lf 1008889886931681304) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 14631256164) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745049) (lf 7674728314962298044424) (lf 1745049) (lf 1745049)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 119857237032988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 1008926176720977992) (lf 105015911276699) (lf 105015911276699)) (node (lf 195720049893412) (lf 6125039690877872898070) (lf 195720049893412) (lf 195720049893412)) (lf 116553870049291)) (node (node (lf 6375596059) (lf 1117009263874179116) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 1117019166055792742) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712130791) (lf 7453250307880231714852) (lf 16712130791) (lf 16712130791)) (lf 109960223391816))) (node (node (node (lf 10000375941) (lf 981883685014241304) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 9150620987438333214772) (lf 11208532105) (lf 11208532105)) (node (lf 62127843418185) (lf 630578721601978376) (lf 62127843418185) (lf 62127843418185)) (lf 3178801)) (node (node (lf 11879456909) (lf 119857236770844) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 139654621249656) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867118911640) (lf 7305604284502109274124) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3539313)) (node (node (lf 101715094462613) (lf 85769423978524) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200686117039) (lf 1117002666804641864) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108012517094375590) (lf 101165136936982) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008905279020367879)) (node (node (lf 53330676293661) (lf 126451354222636) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 136347495825508) (lf 127007486189767) (lf 127007486189767)) (node (lf 140204310388927) (lf 828759099868315690) (lf 140204310388927) (lf 140204310388927)) (lf 1117009263874179083))) (node (node (node (lf 9739988966106397196292) (lf 102264782848024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1342097980609806346) (lf 1117012566570106934) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123159329702032) (lf 7305586267904576503816) (lf 123159329702032) (lf 123159329702032)) (lf 3473729)) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 954868680830386240) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 101164465848332) (lf 123710025195679) (lf 123710025195679)) (lf 702645113813434392)) (node (node (lf 120407060603027) (lf 1008906378532012076) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 126451354222668) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663147) (lf 7453277323980437848090) (lf 1663147) (lf 1663147)) (lf 100064618741814)) (node (node (lf 106113677861009) (lf 102266661797940) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874249) (lf 87970325725196) (lf 57729796874249) (lf 57729796874249)) (node (lf 3449251) (lf 108864000032838) (lf 3449251) (lf 3449251)) (lf 123154362826848))) (node (node (node (lf 42334217805837) (lf 83569595219992) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1117002671233892424) (lf 3154468903) (lf 3154468903)) (node (lf 14295802005) (lf 828753600028393480) (lf 14295802005) (lf 14295802005)) (lf 3490125)) (node (node (lf 117110136283283) (lf 139650460254236) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 1116998268758032448) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818512) (lf 720657311219318804) (lf 193520556818512) (lf 193520556818512)) (lf 85764859985931)) (node (node (lf 1279039888305635340) (lf 1116998268757737516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 1117009263874310228) (lf 14161584323) (lf 14161584323)) (node (lf 140203773452495) (lf 747685506053357600) (lf 140203773452495) (lf 140203773452495)) (lf 119859652853771)) (node (node (lf 12013838499) (lf 900818888232075316) (lf 12013838499) (lf 12013838499)) (node (lf 119860593516738) (lf 111061009776666) (lf 119860593516738) (lf 119860593516738)) (node (lf 3326223) (lf 999906876395864132) (lf 3326223) (lf 3326223)) (lf 126451354222603)))) (node (node (node (node (lf 1597587) (lf 119856968335384) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 1117012566435889204) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730831) (lf 12751536190) (lf 16040730831) (lf 16040730831)) (lf 3195173)) (node (node (lf 1695919) (lf 83570400722968) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 123157785378912) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040009) (lf 8191246156226359771144) (lf 2040009) (lf 2040009)) (lf 3457381)) (node (node (lf 10671546515) (lf 8265096193911231774748) (lf 10671546515) (lf 10671546515)) (node (lf 104466155389082) (lf 1117012567778066504) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892455) (lf 720658410730946582) (lf 1892455) (lf 1892455)) (lf 7516553227)) (node (node (lf 10805829787) (lf 126458467762220) (lf 10805829787) (lf 10805829787)) (node (lf 109964384813188) (lf 1035951066443448416) (lf 109964384813188) (lf 109964384813188)) (node (lf 2089207) (lf 882806693040783396) (lf 2089207) (lf 2089207)) (lf 9060515916))) (node (node (node (lf 13221666949) (lf 810731503327019032) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 1144050656874528820) (lf 11879620745) (lf 11879620745)) (node (lf 53331750363153) (lf 6124985639985762959368) (lf 53331750363153) (lf 53331750363153)) (lf 3391797)) (node (node (lf 14026940553) (lf 1116978477548273692) (lf 14026940553) (lf 14026940553)) (node (lf 20669964308) (lf 8265042170506912530496) (lf 20669964308) (lf 20669964308)) (node (lf 122060489244874) (lf 7674566187574735667212) (lf 122060489244874) (lf 122060489244874)) (lf 3424633)) (node (node (lf 101715094446217) (lf 9150620974244193681436) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866551) (lf 116554944118860) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500755045) (lf 8191237156723686408214) (lf 66527500755045) (lf 66527500755045)) (lf 1035926879402246196)) (node (node (lf 87045020344130017658339344) (lf 17046569004) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503843527) (lf 139653412683878) (lf 15503843527) (lf 15503843527)) (node (lf 140204243271870) (lf 7674755355251759988778) (lf 140204243271870) (lf 140204243271870)) (lf 123159932829703))) (node (node (node (lf 9731907717) (lf 864774696439644184) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 105565599137856) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 828747002958528520) (lf 14295916691) (lf 14295916691)) (lf 3195205)) (node (node (lf 1220629) (lf 981884784794320924) (lf 1220629) (lf 1220629)) (node (lf 170427993604118) (lf 1008926176184107072) (lf 170427993604118) (lf 170427993604118)) (node (lf 140202833862863) (lf 6493929535256949604372) (lf 140202833862863) (lf 140202833862863)) (lf 900803497418096664)) (node (node (lf 120409073868947) (lf 12482871340) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 139654620708940) (lf 106115691323553) (lf 106115691323553)) (node (lf 15235375275) (lf 7453376403172240179226) (lf 15235375275) (lf 15235375275)) (lf 14631256071)) (node (node (lf 7084274890716363292816) (lf 7379562419573154644020) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14027399367) (lf 96766418878476) (lf 14027399367) (lf 14027399367)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761)) (lf 123152819290123))) (node (node (node (lf 85771571798148) (lf 981901277200547864) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879702699) (lf 123157785346124) (lf 11879702699) (lf 11879702699)) (node (lf 1827015) (lf 7305703361494888349704) (lf 1827015) (lf 1827015)) (lf 3391829)) (node (node (lf 117110136316053) (lf 864776897073512476) (lf 117110136316053) (lf 117110136316053)) (node (lf 136902151184567) (lf 1116998268758130752) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556703776) (lf 7674611227969055965204) (lf 193520556703776) (lf 193520556703776)) (lf 954848891969896476)) (node (node (lf 88521223397517) (lf 139651399090220) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1117009263874408532) (lf 15235342531) (lf 15235342531)) (node (lf 1657386792662138960) (lf 936849888300892192) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 139650862735424)) (node (node (lf 15235080355) (lf 954862082686812212) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 12349341728) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293463) (lf 139654620831864))))))
set_option maxRecDepth 524288 in
private def p22436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5840b280db097d3a7604f84509d0f3a1c2bd46398a2618e274dc283054d3a662d085bc86fb0dfc1be85928cd719ac1d34e9785520b322f3c5df0816179a74ac59f09b61702749c5730b793a3e747834c8be701442f94e91835e0d1a747c34f05620c82746c331014139ee14181af1cf538660d78e189d17042c08880d105993a261b683a686ef0ddc1d041bf804a05bc0df4e8588523a1270cc28f1c313a1e28585369cc7398c0e04e858b7639da741c2bd0c7e194c1ab4e7d80420e7a30bc5e70c2d11162f384449cef0a3c2bd4e65803a086a72ac0f3042e008a722ce45068d394e0fc821a9c8f177c73282569c8b0a3c2de46b985ca1ae2367c59f0b791b360d686cb819a048a364c5bb051e0d3a313c01d01ae0b3c10d45e38bc601721bcc0570bbe17e434e41ef80de097c0f7862686ef0de41bb85928d83065c2f346b99cce035c19086b5868e0d2414786ad8b3e136c2de45c78bbe17e408c402d814a00b413285c685e3169c17542e985d2162c17846ab844e39541d4462784de189a2e3c06b1ca5103e02685c6832b09e40ca4371881e0dc2353c0551cf91a760c68e4484ab09dc12a405b808e016a02bc04700ad016602380588447012c111414d80da05320a7c06d029d0eae02683aa875301341d4407980d601e21d3c04d074d0eb602683ac844f012c113411b8092046a08cc04902310fb603883ec8d2f10e41ff425780de095a338c6c10d3919be36686708c5b1b34316460f8d9a183a2e5c6b90b95179e36485e68cbb1b24337465b8cba196a323c65d0c8d18d632e86348c2b197430a46078cba181a34ac6970d291a0e34b86828cef1a5c33b46138d2e184a352c6b50d4d19d635a86748cdb1ad4336469f8d6a1a7a346c6cf0d49194632886ac8d131944346467d8ca219f232fc6ab0d11186e355861a8b931b2c2e4461f8d96197a2eac6cb0c3d00362ea800c8ba3174400645cf8b9e00322e5c5cb001917262e4800c837f029c02381be8463014c11843c180aa0f02091c051024501a60278068826f04dc73b4e17806a385a700c0531c0106fe0df8056826b068402881351c8d18e628880228c631ad431846238152188a313c62704ad18a631c86289d03069428181e09cff11842634e7188c21312345c0c308a11936345864c8c131b243044625801a39c431245f383420282112c04b04490bce24682f2811717cc0454e7d818a106c0504e7b818a10740504e798cc2177a33dc6b70cba196c1ad46658c16198a2f8c4c9091d17b606081e08b9b022c2f685f10d921ae42ef86650cf60e9a173c2e706a106560ca806d0b9919ee002805a800f0b6400345cd81960b642e644458cf611122fbc5f701153916023812b0231179e2f6808a822f011c08b405d808e017208bc02900ad001e02381170d16189411180070006391208bc0470bce17fc08b4e49801a022c72485c88c571a2c3154e77819a399a335c6510cd517be2f7808a9ceb39cc1ad41bf9cc606fa129c06f04a50ebe05b83ae9ce71afc32a4e718d1617422edc5db0d05388622b84f88d7f1b0435f45f58bea022a33fc6cd0cfd189e3138e21053d39be0ea83669cdb14fc7064e6b86a2068c1b54e69883e0282310c0b30c41399e02881ad05ca048a732c6c90c4d398e30c85e38d72178a311c04b0c45173602485cc9cc3030c28381e69cbf02741a84e3d86a206bc2474637857a17ee71e85ac8b9b022c2f885cd0bf6046a09ec0310279188e01380568bd71b2c2f542a18c6e0a821d7c03900f90956037804b03e20ebc12a86230d9618a272ec1d506d5396e02583ae9c9b029413282a08c4300bc03e45d3805e00c40c345c78c4218942e385d30bbe19a47264e598be2022a726ce4d00b5395e35c86649cab18943458668875f07c4112437186e20eba08bc0570002045a729c079053e17ac31cc6cb0c71394620c80a09c9f1ae42fd463b8ba618ea726c005075117e636485f88c1b1aac3064e4b8d921882305c6cb0c15198636486609c931b2c2f746178c2e0702325c0ad037e022c32586169c8f03340914e45822e015c2fc86c90bbd390e05686b29c53174c31246b3853e18de04586370c971b242f645d981220d421a5c5d90d650d261a5809b0691177621e854f1c5107fe2ee864a83fb07f40ff85928bb7176c3624e41836a13e271fc11d05dd38f635e863f8d9a18fa2ebc6bf0bae19541ab4e3b85520b3a71cc1f9004538de34a85db0cb20d6271ac1bb06b1192636786489c6706dc1ac46418c820d642eb865481ff0aac07f82ce8d031b043404e318b2a16fa302c5db0c0938be3088e2d8d821902715c28904b938a62d584f708af1afc3608690889b113404984569c4f004400f839c83ef07dc0fa83209c4b0ccc18e4e0f86f6383a711c30505992d3e5a78b5796ae14f42a48b5896af2d6c29f8b56969f2d4c5a88543169d388636486369c3f024c04e81e0827b013c05d813d00d117f635585fc9c3b0aac1664e1b8132008a0fcc1f703f2164a70cc4290141385e05d804f028a0f9403441e9819a042a0f1c1e9011e078a70ac09b03c9384e06082a69c230a142bd4e0f88420fda282c1a50a0a107427841fb83f60972706c5ad1c17145c704c6bd0d371b3434d44498892112c0504e0781b6058a702c45d08be008a701c29b0b0938060fd8287046137fe21b843d1699) (ReplayFast.packedGroup 6 0x4940dd81e718dd13f627e849f0f3e1d4261fc7db187e310c028804f188b049c62a4c3f80a21f6c0278c648fb71f6c095812d19c11f6e67681291a311e7e24a8481187e16d43bd8311024a006c007839d188a312c6c487db0f3e1e12625c12500aa01440958d471ee9311602a804f18da329464e8c97078e3dd261fc095090204940468f4303cd30e60948d328ea312543a847a9825636023bdc099011a11523a8c5990b6a127c27e804f013202343a8877308aa328a3b9c311024a005c007877b0e721dca3bdc05500a235246a18d1d079e3dd23b9c129025633d23a8c125012a023418881e68e730c3408744fd894613f236ec59b0b6913f637a8095011a16542518f7b061a3d0c0f3877309fa1ba436e81b70dae125400b800f021e1b6c393c6e70ddf05640c144fd8ee613f47bd83030b2a3d0c18684a300aa014c0278017001e1d3439381bb0e721dec24a810f1efa30e43a880eb0dde312c2dd85388ef7014c028804f002e003c6288127187e125408747278b2a3dec7a1877309fa0c342518053009e005c00787270f521dec24a810f1efa3dfc61cc055009e005c007810f1efa03ac623852318991ea67bd830d0b2a3d0c39383030ee61d3427e84a300aa014c0278017001e14e424a810f1efa03ac6258c3f0b761d46028804f002e003c0878f7d01d630e416c8c448e9b1d440dd874c8ee713f404a84a3011a16547a181e70132013c636849f08a913f67bd85951e860c342518053009e3e0c3b986e90dba13f436c47739ef60c342ca8f43092a3e0c3b98ce3093e1e3c7c0872a8ee7014c02787310f521dcc27ec4fd0d1e1a6431f865b057a0d6c103829104913e0e67184a30b2a3d0c24f8f758f1e1b7c0dd877099c7005c251800f1ef60c3424a810f012a02342ca8f4303ce0f0c04c808d00a2006c00783a108aa3dd43ed812b025a338a3edcd8907aa364a377c7db0dde1dec39f87af03763e0607584fd057e1a4671686909a8f35041e78d469eff03ac61f4f5f86660d9a37cc6f91ebd3df637187a903761dca7bdc5950b6935f602a8051009e34c4642812b1af93de6029805105520bba7bbc051009e34cc643812b1afd3dd636f86f10dd21bac3718ecf9e8e3b3a7b9c05300a20cd4174440f8bca199c1e683a7000a0162112c40f04493dc6158831c9edf00bc05980689c37386c1e04f6d8ade142c29842e785160b9a7b5c5a10b7d3da60ce827d06550e0623183810b253d9e0dd8eab9d5616c27b2c7f70a113d8e17d83649ec33d847b1880d01d624827b1c0e501da220a7b0c83b11a6039c5084f5f8dae1b8c07686d88df33d7c37c80eb0dfd3d7e07380e50e613d7676f86bc9eb716742de4f5988b23d5e2d385929eab0e3c2388f538d0a0b0632382c09ea30be471d4f4f8b420cd42e04f4d88c212fc1d2848e9e970e342a685149e9315247a4869f0a2d3d2632182c0853f068c14f4f478a963d161c78ede9e870c442da4f41830a060c01b80809e7f19dc3504f3d855e03dc1694f3b80760212358c6710d613b8677086a29e730ee429b4f379b76335c1308dc09e6b0c8c2df4cc784ca331a799c5990b6906fe21b857e8317062c0df4f318b2e16d2797c1db06d53cb626485630b853cae1c885149e531a0c2364f27872211b2792c0eb1e413c8e0768f21857e191c78fc6c70b5d3c7607282be9e3711bc78cc2bf0c8e1a1278bc45b09893c561a5857e83ff0b742d781ff0d8d3c4e763846e8407176c23742018402080c2c94f11818a114a787c0fd05a93c360d180a0834b03040d280a09e1700cc0344f098a9a15245994b2d8a86151c29f8b2c9e0f1524782c51d1c1338242d64f038932079a3cfcf030f060e3c3cf4f0387220e2c3c84f018b023bfe1a586c29d4f3a9c1d343f787ee158277ec4270b7939e620483cd1cf20eb2295c47f06fe16f429583c08c5300f4087452f8a5e08c2210c1930196053214fc289014102ee05d814500d109be28685a50b25094e137829f0c52094a1d2c42107493bee18c8e2a9df3094418d4e8f869a0c5c7474ef7892212641ce4ef5816e020232ace2d0ca93bce19682b106353bc628484b108a13bbe14183509ddb10a47084eeb8d36145a774c0fb059d04460678160821b0444008810c9dcf0a241a74ee58172114a1d2c37b07810e6e1cd801507493b8e05c80809dc3191c15e4edf8d36145276ec45b08f13b6e035806f0f953b66337868e9daf169c1764ed585520b423fdc5a7023a0bb238ec71d0ff53b4e26484c09da307541b24ecf8d1e13da766c15909813b2e27f8ec988ae16ba763c6830d8a16ba762c68f1d8719fc2374ec1837613fa75fc45b097d3af60ac8ebb88c2130275cc589097d3ade26d85089d6b16bc755ce7306b11fde0e981c501411f7608282d28f970a6c134471d8e3a1f743e581650e3a1f7426a859f0aa216f23f3c0ed02f11e8e33c863504d51df62cf85c08ecf13942e0471d8fee1c743d1874180e201ac75a471d8fce19e431a806b00de1c741358269040e083c14d87670e821df41828e1c8c233aac3084eb588721002759c29103620d9a758c5b906393abe036806b1d5b06dc0bb4eab8d7e16ba754c59f0b890ea61d48e799cf2016a194c64d06513a9e73c80589d4b138c751c461097d3a860d380d502c1381e25c8e069d3f0364155816082cb118426884be81b7)) (q (ReplayFast.packedGroup 6 0x1f4e5e88739878a326a30dc12b1cc6015a2f2c73907aa1f4c30d85e51855186e3a88bc68bcb1ce401583d507a61f4c08b83c300aa014400b800f028635146fd819b0ef630ec2798d91014e04ac02b85e50c3607040b58491021530ee283877a8e731f4c3a880550e722f3e6f683d71be11ce61e1877b00aa1d443e98dcd1a0e050c0288d3b002e003c2838d8702562f3c5f786f3094e1ce25f7c54f0de12f3e3a887d300aa37c25e3c055196d133626681188fa70f3c1e683c90ea21ec61e18099011a11446fa475187860264046801b001e1d441ce84770fa60f341e787b11a211f4e02783c30036003c1ce84770132023467a8c490f633bdc227475180aa013c30087511a16343c623475187861ec2300c3c30bf5133630086890999187e2c8858b091d176e2ed846c84ef09dc72d45fb8132023422840078332001a29cc5fb057d14062b685be822f187c3a883c300aa013c00d800f022e14e42808c9f194e0f1c61e8c988a731d4408b85390fa60f0c5e383c5009e1ec464d4bc78a72045c02787510fa632923ebc1591ee11f4e1e1804f07960f1c64b87b188ee1f8229cc539022e013c02a861f193e136c3e94539822e013c02a861f09a2327a08bc61f0ea214e43d8849107920f541e9838500aa045c2808dfc822f01540288017001e31746fc8d410286140c087810b1b1e0b2c0b580a70256063408b8da88f63187c3a8853900aa2f1c28087d702861ec46e983cf1bb51ec602a83cd0f611f5e30f85390ea22f1c28083c300aa006c00787d7187a328c6e747d78ea2187c29c8bc70a02140c5e787d70922029c1e1805500a2005c007810f02160b2c0b587e118760f3469d8bef1b4530ee05380511a7a36945f7c18d022d2f3e1e180550036003c61e8d87079a36225e3c3c30036003c5e38bcf079a30f46f985071b152f3e02a801b001e30f46f74bc78fae01540288017001e029c5e38def1baa350c23b8143031a043c08582cb02d6045c6d54bc787860f3c2488df70fc3006c00783a0822f398c08b47d78786006c0078c3d00aa01443eb83cd1bde34ec2818c3a8faf1f5c6f98d3d0a0604ac6c447d78a02141c69f812b1b15187e30f85390ea22f3c18987e10786013c5e387d719360f143bd8ca4978f1f841e1804f178e1f5c6454bcf8786015400d800f079a2fbc61e8cb68c3f187c3a88055179e344c1eb8bef196d344e5e7861f078601546f883d31a5d2f3e29c83130fc2015402787d71941187e3a8861f06260f0c02a804f178e2f3a30fc3130ea20f0c5e3861e87b30f6433686c30b5530b631f82be8ea301540278751188e30b46858d0f87ae343a616c7510a7230b2686c45908f130b602a8d0d1a1e140418987e10faf15343eb475187861d441e683cf1a22344c280877a8a73013c27981950a7234746168c489a3b13cc29c8195078601540278d1d0ef6327268ec1950a7234741e18313009e2f1c3bd8ca51a8f0f1c64b4d1d8a72013c64583c3009e14e400d800f078e320c61ec47707412fbe5f783c306262f1c6a383c91a392fbe1e183d5079e353229cc539187a06541e18bef1a920f546a6c31300aa2f1c3bd8dec9a930f0c6a3c0551a5f1dec6fd4bef832a0f0c1e483cf17de34763bd8df497df14e461e83c306262f1a29cc19507862fbc1e7877b1a2114d629c85870a692fbe02a8bee8f1f0254046878e99c734bc0958d7a996f32dc65ec3d50792375a65bcdcd079e374262ecdd318970f246e74c3d832a0f0c30f83cf1bb630b61e1877a8c3f01543bd8dd2832b0154027861f032a2f3e64287b187ae375a21fc43f1a9a05c465e443f82e605b465b41958f620f4c30f8431087e0f0c189805500a22f3c0928c2d032a2f1c69d8c3b8256361a0cac095011a015402980510036003c0f081e702fa0d741cf8d3b1b5e37840ca8d5a985b2f3c3d883d70c3e01540288c2d02523512616c61f0f620f5c615c0551a1d30a67ae85b0979f1ec430f843f179e312c1eb805500a235146878147004e031c1bc8d90979f1ec41e983d70c3e0c4c0a186f30b621af433f80df00aa11d437184771be11ec602a861f009e2f3a30fc313087a1ff41e585b10d8a1a5435e867f078a0f341e1804f191633b464d8bc7189a1ec424b861e8f630f1421e846d0f612f1e0a18477096d1e3e0a381e68ee738842d847718d7a18fc15e4751809e2f1a3a6c74d187a30a40b78c3a8e9b1d34616817118b91d360b9816d18551b26107851c8c3f1ba409384f889fb328c642431398de13f404a808d062604940f3849f0b321254633874d0c3e1b243ce85b50ee613943c546c9824a3dd43c78771012a02340f3805500a60144027875118e2318c6358c4f0a460b6436487948c3f0254046812503ce005c0078ce30c3e33b40938cf5021e0c3468cc055009e32141e58c8a99eb01540278cf48e9b0254046812503ce1d3c3a68ce30c3d33d662683cb188d319e18186dc8753002c00183a88d931b246334ced80aa01440278c5b0796315a671c05500a20f5c1e68d450256364230fc055009e31c41e58c6a86273ccc18984fd0dd2127c25186de872b0e5430f85e099c31e1407686fc987f01440278c3e99470f341e98dcc8b37177c33083a685ff166c17f85b498df16647a14c5181d611d2374c6e9189710f4378479f9dc2145a364c6c90a711d4604a808d009e) (q (ReplayFast.packedGroup 6 0x33442be8cc48fb301b403883190aae35942be8d56853f01b4038806b0fb216f47ad85c30b16161c2d0871d06822cac18c85571c0232e46a98d631aca149477180b91abe003c7a0841b053d2cae38e806b00de15841908e0f154a33346688cc9083214941fb8cc3004208c2552c56102fe142420c8ee3002a0fda3ecc06d00e201ac03785510aa615d42b98dbf1996355477180b902a2003c05047c38e1613cc21c87410cf218d43a5859f0b7a1eae2a9807100d601bc2a885731b7e3b9466547a18e4209a4135829b041e1de2376c6750e161bb438d87410cf218d4386874b0f270ccc2e185c10aa61d8e2c5831a8e9701ac03787250e861fc2386c06b00de1d8c3a1870c8e8f0a441b346ed8dda19d23a1c20f04d51bb638584910e861d1c340c07100d612643c9843707161004339868108ea03ac24e86ec8e8f1c2c038806b0722100c339868108d91d0e385806d00e201ac03787170f5a083c13586330c2619dc200842d0a1206c40ea81770e011c6e385807100d601bc38d87d9041e09ac31786331c5a19dc201838507221eac3a1847901be0b0a3a1c45b0f851cf626a87188e4316742ca871d0e42150c2d6472f83aa1422396c1590bad1c4e38987d88e5312bc253879307221e1a385c70b0f411c4e26a87c68e171c4c037806b041e09ac3178e2d05791ade15882ea8ceb1cbc33a872d0e861cf41c6807100d610dc20086730ce21a4e2a585148ceb1cbc3a5873d0e861adc038806b080219cc33a86bf0d261c2c14d872909321cec3a186b7052213fc0d8836b06221d1c442c5490b611d2e3a1872f0872126439d473386223dea35bc74300d601bc38582690e5e1cf4038806b0c6618d433b86b70e961d1c2a48585086e10e4396873b08060e4425287328e9718c432b862f0ce21cbc39e874b0e3a14f428a838d07221cb425587328e97165c7a1872906ae0c8c3a5856d1c6121e619985be8fc30cd47b547d38b3e16fa3d8c58f0a6d1e3e2c28eff0b611dee05482248dc3164417746d185560c721d4c0b9010508961d482248cdb10a40d785bb09e119662728eba8c4715242a18aa48c37227c43c8391110918062a585450a9e2eca2fdc3cd0bfd17e65be839116b1179e29e854b0a922cd22f2cb2f165a2caa111c1ed04f2088a2ebc45b0981171e0d58110899b143c01143ed86de0fe41f6434d869a3a641a34423884612ec27843db81aa399a0e0c5a30a61064e0f98230822f01b406581931c91031e29f8c2880af014468f40078c02014402b804f000e33b462c400780ae014400383cd17e5015e003805707920f341e781c10f61015e0e08117000e0f0c0278057024e031c266842d0a0e0f6a266c1c1187901fe0bf807e87b7171c1e38c6880af07040038057018f0f0c027877b0fa5015e02b80c709361bca063c0570382045c063800707b60f1420484f3009e1b9c2688c99033613321edc05717de16c4361866d07b6015c24886e307161b820e0c3c30381171e0278ca5187631c20c6c18d0d89113e2ed85ae873b19fc2364379809e2f220e0c01b001e0e7a0cac5d70b61015e02b83c30036003c24b839c80af015c61e83c30132023424e845480af0f0c2fd8007022e015c0a38125032a0f341e78d92832b031c1bc418d8d2a13fa08dc35b09fe046634a865880af045c06f8057187e013c00383c300a2046462a83cd187630e208cc04f00ae045c09483c301be30fc61d811880af013c02b8601023334646434057800e0f0c04c808d079a0f3c02b80a71bb6046c6c14057822e009c02b8007079e0f341e18099011a376c08c811b8a0e113a08cc601022e01442ef85f9000e0f346bf8d33031a031c08c40078236015400383c31bae0f5c2fd8dd2800f0f0c08b811b032a30ec0a385e500aa014c0e08129018e1b44003835d0f1e140c2f383d71b66371c6fc86230336171a2f3c12900aa014c0228db51bf637246fe82710156188c0cd85e6800f070402a80530c3636d46fd8dc91bd209c405580068c37015402983d71b66371c6f382710152001a0e0c05500a2070230cc29b06b517961b085e48bff2f3c1e983d51bf5179604b808d054d06560ca832980aa300a0e0cd4107ae35120cac5e5032a046c1eb8329022e029c01381c10bfd065627981948bff01540288d448bcb180408d811700a201546a080c7025a0de6053802706f10ca63008117011a0154007816b02e60ca403e8cda8653045c0b5811b07ae05cc02a832919b907060c6861a8237015402781170786321408d8c6b0bca30ac279804f00aa014462b818d018e049c08c8e4f0c32023400780af038205ac0b9807f18691796027805500a2315c08b8c85023631ac0c680c7024e0464727861907861dec64e80af032a07040b58173065230d20cac4f503290ca6046800f00f907c603781f10b91046e02a804f00a2315c06385e50f1e0d4c027805500a2315c1ae8c910332014c63c836118fe09c416c811b065217fa2f2c507078612443f08c3c822f0f0c08b877b0bc91d4668684b68bcb1d442f28c3d80aa013c3e98c4719291f4e5e387d2822f17943a88055009e045c61e8c9518d6141c623cc9d07a2328261ec04f187a31a42838bc7193530f602783c7187a141c6384c3d878e0f140278ca4985717ec64e4bd180aa014c2d18536822f045c26481b10c0214225e3c3cb1a8d) (ReplayFast.packedGroup 6 0x10f47674741887a152c7a387409bab38c421486329b9b056478b43ff9db20ffa6e4c1bb1045371e0ac8d109b7f0c347bd4db58306061401b810e9b6703ac2fd4daf8696195a6d5cf11018a027c1534da98ac613244014da38ac60c8c7184d9988c61eb26cbc30b1dd1364e1838ee89b1f023c6c04d8b88c6164a6c4cd471b0f00ec0c34d8186423b9c18e4d7f853616026bdc27f0635359623085929ac7153c7014d5f854a0d9a6adc22b0a6d355e1808e3e85fb0bf43fd4d55877207026a9c4c90b8135462d28f389a9b06ec1ad4d498992332a6a3c183030e02d404046b7865a1ada6a2c4e51d7934fe14d81948bb7176c2d84d3d809e014c1264d3b800e1b7a697cd070635347676484f69a27013c02a808d0132344a68cc365047a0d9a689c45307d1344666d831d1a1f068c0c14d0b863a341e15b82b9004533d6199836499db10f47014cdb8306061c05a81e699a30a6c1ab4ccd8ab6164a665c3330b81332621c8435163933160e883668d6f169c35b4cc38d8610dc2a78f148c83190415e4cb98646170a65bc2b1067e0c72653c2b1067e0c6a64fc0ed057d326614d843d192f153c3c74c7f8afa05ea634c0ed18d131e62a18538880310e403b840098d306dc14d865498bb04340f18bea97b301dc5ec4763841e38322aec55d0ec5316614d820f1d05315e091848e989306dc27c4c47836a05d261ec077185530ee21a84f68e2706dc3894c399c4216ba61ac2b11eb130ae072857d02f1303e03b8eac981b168c2c94b2b845e2caa5fbc45b00822fd601e847897e73ca43504bef81d611ba5f2c38f08d92f761c88ede8f9b08bc3e64bcf80ee05ea5e3c0e710851d8e1998762966b05741a184c10b121702346c68d0d752cb61078e6c96570ac457fc5a505dd1dc610786858ee216ba099c6850c0e04ca552c1b7036620e2401c5950b791fc601c80848fb3083c15e47d585620cb418e47cd8b4a1ada3e3c0df1e250b0616086a28f873b1427f47bd88d2057c2604615872218523dbc53f0b591ece19f85a10b811d8e3b185c08f5b167c2c947ab836e06cc44a47a78a9215344fc46e58dca23fa3d1c09d069d1e8617d82e88f3f10f427f4799800e1e723c3c0070f35046608c835a8f0b118c01147819cea16ba3bcc33f0b421712239c4730eef1a0c350453b8b3a14ea3b7c54f0b550bb617681a701aa058a3b5c6110ced1d7632082be8abb0ccc2ae474b81da06dc0bd47439ea611ba3a0c6af0afd1cf62cb85308e5316642c9472181da03ac409471981da1c6238fc02305721c6e23285928e3306dc32ac2bf0caa0d6a389c35b0e1f39cc2d6470d9d8e11d2385c4ff08af115c2d84709833e0282380c0070e551bf61c78f068def10f43c746ed8d7a16aa372c1b510cd1afe00386fc8d03001c3c24677836e05d233ac1bb100515762ae85c28c6716542e04627836e2bfa30ac0ed0bf73c6423a452f8a7a1e7a295c4850a5512ee10c8e54819b0334313440f8156103a211c0ab1cf1101e21685fa83e3012c0f84403879e2f1a0cbc197029d0fb629f8f0886e301341b842e7880e0fb214fc1ab08450a1e0d682e683f714f428b41f7851a14ba0bbc2ab063501c607d8f5080df0a1c0fd406b80e201ac0bb8be502ee0a7c3f6867500e201bc38f820f0ed601b40fb8d551b2e00e404281590f9907de0bb829f0fda19d4038871f041e1dac12d84f5181905de035806f0aae2f742ab829f0fda19d4385806b00e201bc38f820f04d618cc33b8403071a1e641c887b30ed601b40bb87cd097635440fb84f58072086a0bbc07100d61c2c037871f04d618cc33b84010ed6184c252871b02ee18543e6417780da01ac0378705010a05dc01c84f51b3119e629282248ce70564261461582b213042c883208afb38bc15f4319887213da14fc6750e1601c4035806f053e1c643e38673041e0e44135867908050a7e33a829f0d021854038806b00de12ec3728c0f17ca15f404186bf016a02dc18c83668ce701ac03787190f8e1e9c10787a30ce519e631a86788dcb1c2c0ac86ed0d7e1d0438d457d8cea1c2c035807108061d0438d8401086e19cc37b857d0e521c043d687170dca1edc10780e51e911bde2be84b10f0d19ce385874109221c6a30ac70b0ce61c3430a871b00da01c403586810356381c3878403070a1bdc31986130e261c243f881790722037c23c87bc8e270e140d58e0709aa1c4c0b18391019e11e43d3470f8cf218d437bc74b1db61cf230ac7410cf2185431a8eaf1db61bda386c6730e1e3b6c340871902b21c32387c70b00e201ac31986770e82100c38d86810dda1f1c1c884910f4d1bb626a81590edd1a06036807100de2fdc2ab8bf48ce71c2c38786330cee1d043bb871b09aa1e0214fc6750dda19cc14f86810d7f19e431a870c8d031c2c038806b0e82100c38d84910afa1d72339c70b00da01c403586810ce6100c200842d086e14240d884910afa1ca438087b70c2205da339c07100de19cc33c86bf0c6a1c3c3a58edb0e4216f42a88553181d1c3e035806f0e1e1d0c3bc46818e1601ac037871b08721d0433986790d7e18d43a587ab0f4216f214fcebd0f861c6c14f87d48afb0e44340429f80da01c4035806f053e10b4284857d0aa2154c665817f1aa915f614f842d0a12074c035806f0b7a170c2c5858706820a9c3ec8321154a)))) (q (q (ReplayFast.packedGroup 6 0x18065828cc91689029e0538601176e15342a38bb0976f18046dc8bb687ff10d41ff8f469c13135c0a94db98c023bda28ec51d0a9a38226cec14118f5335621c857e85f33a8c01e8fa085a30aa417c80fd05a1333e0d98eaa998314341de853084c7039c07588d084bf098c66a8cc104be333a6cdc94101ca28ea016c27d00591ac629e86b08a3b153428e45e7820e2fdc7cf45e5851e3c32131c5e51b72098c6ce45e584ca09846cd43ed850a0a9a053c5e507da179c59b4001814e00027cfc2ab05a5011e02385cc9a470f3467c4ccd818a348a045c08b0cbe133a2dbc5b7199939a6206827d1cb1348e1428e689a0700a467cc0ab00b5095612f8254995f140c247468d859a38ec01e810a8a531edc346852888f7121423d85928327064c1274cab9956098c12f8cae995732ac1308d2299a71c8444448af99a633e445a80eb115d33e607280e71291334e40e880101da2052663cce319052f1e19081a906351c863908bc711b1036606c816098f702fc7cf41198376046427c465581ca195239cc3cd0e7131d622c8c0c98e701dc63f4c33840e1a12618c43909fd30266638c0904be098c6694c2f84c6098467c4af1866a3a523d8c1291a0517fe1e785fe887f10fc578466598621994617825f18651996130826318e90dc62c587b085d708bc29b858f05d5065e1b88665032d30c66188c7304ca31ea6adc59d0a16356a482c4c5120a12fa7e5c4e50d9d3f2607182be9f8f14fc4524f3f946a28b42a18a2e880b101479f851c9f8b05643ea4fc39dc214727e0c0b9083211427dfcb0f01da242a7dec231048900260558008922703b44894fbb913a3ee62a1889e9f6f210410788a09f6b248c07588d69f672ddc5bf853d16f93ec62a1854916e53e565ba853f16f5375649f853d128117b60cf85ec99eb0ccc6ea86331c623e5467a4faf9e52008a7c2c33306c5171e26285c7097d3cd61ab85631e693a5e2858e7d877215b40e04d5b8ada14c26a5c0131cf91cf623f873c99d3081c70642b5856a008a0d2c4290349337e2b68802997706ac7c24cb58b3a15b429940ad815202b40588c6c99530c8416382b9021d0d561aa8273005902ce2a48934805f00bc0594c53819e034c260467985ee3a5a1fdc5a31ab63e9c0114395882a19e21b7c02b06de0fec1ca80a38146016a620cf930b8105c61c6851482db31040b8816d1975310665a81731a952bc66548cf102de33a202cc02900b1089629182249267023c04e845090df004443749058356058244dccdf18a63102437c01f073d068666d81a10305204e4098af110de06d44824813902624cc0d9889a902706ec0db88129f5b105c20684f685bf012402582de8a5314fc2944fab89aa1302020c04104353ea67a8802301e20b3a7d3c50d077a14da7d2c5491c1904ce09984748d6315fc35885149f470fd425f4fa185ea38ea751c2f51d2d193e020864e8ef7139475145218a4a14846eb427184e21dea7bcc19f02c1337e096812b19bd37d66fa86849aa70c8c6a94eb1899213e2753c58b0b1205647588ecc9beb081c1244c8981620d6a3d4cd350f5232223f1c3c91be91f063f187c10d73167c02a805108c21ae234ec5a70d391ae6272848e8d3b0bdc7bc41278252049c638462580a601442c7858705dd17f62d28f78844707b43128222881f06b435c400987a600ac02c40018256103c1e685fd0d3a00240008ea69c4f00fc713810a9f3f00c403446518bee19442b545798b3a15e42df4f9d855e0b3a7cdc29b0d461b227ccc1dd1f253e5e0728f209f2b0d8c0d2c28503493e4e19c833701413d5626a8508856b0ad47aa40b381660202629c12d024e314a7c8c1d503113e3e3ed885a9d4b12fc2628ea5035602827c6c5a50a6d04e668381389f170c5412641399c0a04e40114f89833e05a26dbc03f021d3656242837c9b17008c0aa8d0a98cb118c1c14c458b4e362a621c4d11d751f6e3ed8c65188a310a38dc5a30e35331e6db8cc71b293e1e0b481849f0b06bc18e4f8381f6079a746c1571d193d5e2308f569f0309fc12e41a785560b3a06ac1a701aa048a7bfc3651efb06a40b4464f86ea008a2b4c5690ca2193a178c2a905e134461548f5682a7054c260413981ea055406e8183027234427b8c3731ea13d8e1e583d719093d562d3871a9ea703cc0114f51855a0abc01142b585660ad223ec48908fa164a15ac2b500453d260dd8f47886a13fa79cc10505a93cc607d82d49e53034406985929d1b11a42604b05887a3324582432f865e3a3278cc5a30a653c5e7048f4a946b14fc2a48a348e23001c3884f1582b213121a7c091011e0d3a784c28b04893c1e4dc820f146d3bfe1268f0b048d3bde2a08bbc9dcf0cb47b14ee585060d3a76dce5505993b6619f8e949d070e447414ecf86663a52764c4d11d793b1e0758f549d330c241b24e83871e2c2a73cc5a30b26133628684cc965704745954d5b8a1e356a739c1590639398e26485c29cb7056475e84e71b01395610b82190045355e2d38d5684df118c1374e4f8a9234fa724c58f038138fe10382ab05a6037c101c2030b6138be26485630b891a8e351869b0cb61abc1ab8da30b0138b607582be9c43083c2974e078b320c242da4dfd86223cc26fcc29b1a9937de32986189be70a6c7414df19dd61aba33dc67b0b0937be6d783569bdb) (q (ReplayFast.packedGroup 6 0x884036c42d1d95016e26586871cae3a24238405780a6014402b83130dea025404680791e06345a02bc775062616cc03f8087011201b43dd8057044216a402386f50dce001c09886c50c0a04bc013805b0bbe392c11382d7062a1d940ff82ab064639cc3e441318b5e088203fc06d00ae088437a8007012a023402a805100f21b4c0f38d1b04e216bc73a877480f31dd42d9831280db1dd418985b306261bd404a808d00a2013c7818c4e80af0c4c3ba85b304421dd42d786c70cb61b1430286c30696011c0b586f5000e0254046805500a20114007812f0262009c02b8d1b03ce398428184f31a82350c055840b19f2177c2f085e90bd619f422385430c3201e414b8cb100da01fc68a405786261bd404a8055009e006c00785230dae015c73083a307d11b5e24983128da7126418945b383761e62110c313093e1f3a023c3130f761bd43ba8095011a01540298017001e077c24f84930932042c3e08221036e011c3fc86f30f6a039c6758cf106f3148c67b4047862612643e082210eea06dc04a808d0dea077c00387810b5e1af436286c70c1e1a5432d8eaf189213fc1ac840b016209cc0ce804684430c4c249849f0dea1bfc38382210df23c4a110c313093e1c1c24986e709321f043dd87030eea1bd436b81bb187216bc362869509fe102c3698017001e042c04a808d03be001c02a8053008a0bdc37d85b3022a0de409480ab19d633c411085cc86f3025404686f503be0de22d9c095011a1bd40ef805500a6014468b8d1b0a46347a023c055009e300c0238bc886271b9c00387bb0f2a0c4c2d9830d0f361dd42d786c306961bd43cb85430f3a1f1c25b86ad0ac635fc38847e58b2211e22d9c0070b3e1e72189c6e70dea0c4c18a85b30b4e1f1e24880070f3616bc36286950dea015402887c11eea1164758848e8b67001c189879b0dea1c0469d8f250d010c4e373800700aa01442d9878b0936118418947bb8a162f423d2c5430fc91e6624c87c08deb12843cc46e78f4a1e6425086f50d721b9a3d2cd110f8e1eec35c87a48f8f3dc46fd87c7187d3dc62f887cf8f9e1ae43ff4dfb812a023409281e709321e62688c4930f31331e08284790b220b3a3edc051009e331a3ccc0070f161ae43ce477f80a2013c0a487db1a7517c624f8f7b0f310c4e2f883128dc310b43c746258c4a014402986e11a2114ee285856d0a751dd63bf86b90ee9361e2c89015194b096c1904ca1807e361a3f1cf931f9d1ce61878f70880f101c65287e31bf5101e20387391941407680e8a6b087229d280ec435087a2a0a6d1cda306ad00066ee8dd70826375c6c18ddb1a6e0004645501b8b7a0d4215acc45056940661d98e48a02f164c80ac46908ce008a809c0c106be0a9a3d8c08f012213541a685c28d831ec4640406d80da1b02808c1a9062e0362807c33306353ebe02780311f5d403628883f50ac107be05281ee985f30bc5ea500b97822f0c29e8bba86930d246838d80a01326e44de853d1365401e0d68122834b16fc0d285c088ab031422a4d279e9e0cd417a8d26a00b0bdc71d445d8b22117422f8e550fb9400e1c884731e5540062168f5482e315040b84fff8b4213542e042058a2608127fec63f12493fee21c8584823b04741808ed69aa7170434a84c91891334e1b6859a90bb23e4072885c924b1a3c32981bb1c6a354c27c470b8a9e1c2a475c9d1094223aa390c72119a624940728a169f6b3fec7da80e701ca28527fdc887102203b44204d9b9b3622a27fcc58f1e313fde67b81271a3d3fd651188d3036e27a2477c1bb036623ba475cff511d603ac4024ff581da03944274ff390de11e27f8c1b71d553fbe44b886b036e203a313cbab0c4e2502404c80911f206ec4854fed8ab212fa7edcf4d1d43120c7508eba9f4f2de4791893a9da7052c7694efd89da3bf21ecc54f07b132ae2858caa9d4b030c7ed473987961ce2681c3d71a0533062d18cc09cb703141f64cb58a1632d2051c025014536762d18fa6881f0f9c6ce419f82fa067a08bc4611d490126024811687b70f6c2074b359a8a396a066c011019913ae2758b348327064c126407f816a01fa71cc03d1c7104fe09f8c7a8a4b09ec29246e18b121b8227ec4fd1ba53fae1c88c289fcf15347f345678d363d2a14bc2970ace160208dc1b702353896264872c897316442c48ccb097238927f4c2fb1f9d3f9e7a286ec9fcb0ee41f44fe3837613e27f0c5a1196e0ac419f82ec9e033c042d64fdf845e1e827eec0e704053f6e20f85e49fb33a542f286ac9faf109435647778eee14526c2c28d049934e67e88e0106351aae6c28d3902563232292c4150a4a1aaa749ce93014213ac6204e9389d23a4a656cea507e602840a9c4e702a532ae2b6806f0ac109961328cab19593f5612d820483f70b040fd4d6f9ade34940958c769fa709147e8c28b04613f3e69385c09f9b0ccc6938cca9ee3075c77b4f47841e3baa786c54b0a922cea77bc2a506d53a4607280eb11f515de2ce84df0aee16f2693c36506c606942df4d2180aa3dc2132c073195634841328d269c8b004c00e810a9b730a2c74849f393ee27c41c889f28c530b2c3144d23816a020a664c59d0b812ede72285c08b37348c204859a9763061401b8182807300f401c81868f0b034c3c24b45819e058a0cfc0cf033e058a582cf510b25) (ReplayFast.packedGroup 6 0x13e53985490b5629cc53586bd0d363bac28a8f2b040e0e140368a6c805700ac53b804f14ea29cc4ae85490e1e1862027c1b114de00ac53b8a7914ea29cc4ae854905361e3c216901d1eaa29c2023c551097d00ae015849514d900ae24d8a7114e613cc2358a6b203a11341cd80298722308200dc0eb1ffa0afa00cce3709fd005e2b68f5a801f3e240c4400b800604047a9400799861dba001c003000e0c442f88007800e002c00d800f0745001e00580070006016c03f808900aa013c00b800f00320c141b0810f07d23b8c0c4401980aa014c02880191a62349469b85230f7606643fc401980aa001c0278047012a0fa421683c30132025c029802b1916320c6428c770a460db400c80a30a4a00a42fe857b19190066027805318ee015464280070786016c0b5801905b2044c08a83ab1902198c334860b1c5209dc63e8efb029a317a015c007009e0254001805b00a601440158d6f03aa344a015c095000e000c023804f00aa0fa4216812b0156028c089805b00563b44689402b80fe025400383c300b6000c046801906be1f6c6be8d8300560db429183ab0cc607c46bc8efb1e8102ae03f800300a601443d080290bfa0d7c3ff81991b05028e03f82910eb21d4c3ab85490f1d0256003807f01120a4402a804f0de61bc40f686e107d1011e0078053009e00640ed400b8926001e00384910015001e3c38003008e0c1400387110e021dc43c840478f0e01fc0448291008e1bc436f86e9192d011e003807f0132000c22a87c10f2e02541af80471eed02563c3800b00b6014402780951a5a32043608129020a3c8438040958f0e0144029807f0f2e026422a87c10522015402780951a62349462a8d3304f202ac2198395044a3c0204ac7c100a2014c174874f00fe1e5c04c845505b236b4023c4390f05002e04484b7011234ec02d87870146000c0ea808900a2005c0078c3f01be043c31280071afa1a043a785af0d7a1b143c5867f0c0a1344023800a80b701fc00180890132005c0078215060a016c37987fd044209b404a879b021612443e08455087a3dda02dc089015a1bc402d8133000608541828089002e003c11382d480b7022405686f10dbe016c099c2071f4a1baa02dc0890006085418280ad0de2005c00782d51c46042c02d8491099217743e040ad80fe088404c80030112005c0078215060a09b4085804f0922115423b8055015a101c09940958112005c007821500060c14136810b012a023424881e084db02341678c3f1d02016a110c003042a0c140448017001e0884113c4930215085600780170112042403f8003042a1bcc383874501ca1e1c110836109321f040da8bea844302540468c3f0932078210ac221011234ec24982210112085436c422184421d2435c8734844308842498f970d7d088604482158df23c820ffc5490ec507b604486f10a921baa044c0890f9d076e10d824a833306643f587a5033314fc2a487f48267014c027824b0f2e081c7d28790815b02b42a785490f2104c618381db06c902b63cb854d0fd5022624e849709421a0478987c10262022203fc0ad00fe126404c808d08a504c6187800280ff01fc0018053009e0c14126407f826202b402a804f026616bc35e867f09261cc403f846c826704c4029804f1be904c605681330e8a000c098830f0de6015402783e909260e146d987b4826304c4001413380060c14098c7ff1f0a1db2056cd3d0f0e014c027824900060c1461987008147000c003830f060a34ec3958f970f161afc3ad8ec9096d0226003800301be1dfc0d881cd18723384264870100b60b3a043c31919aa01e626485630b7901b608287e50fb9016e02a80510c3d015e08a819d03fd011e08a8d35032204ba005c4f3000601440278017001e011c682800b0f51011e209805a808b01dc136402980060bd47b9400b83aa042a002c10508f1000e00186f50db6025437a808d062612640f38003008e001406f8726800b0c4c00186f509261b8c789822080070c4c24c877504421f040dd806d010e1dd43e081bb012a1bd404681e700f2015c11083130f76001c02a804f0926000c6368c6b081231c429187af075a199c099865f01d61cfc34e8755022a133c61c40038eea1f040dd80950dea02340f38057008e05ac00381290016000c30e85d50cc218242f080a3000a33cc65f81810842353a002c31309261bd4373800700aa005c67c80050052011467886291ad1011620483a68017015c094831309261dd43e081bb012a1bd404681e700f208840038055009e011400b800f0576043c3ae87811e2633c4679819904f202b436a84090b99000e02b81290626124c3ba87c10376025437a808d03ce01e43738007002e0ca4044800b000607b42cd8cf30c5235aa044c0790f82025437a808d03ce1dd40dd80870626124c02b812906521b9c00b8089042a18a41bc8130842b04c42918d6c82630c4c24982210f761c343d740898f82025437a808d03ce1dd40dd8087065208840148215018e108c602408786260154027807f870a0fa203cc0570dea001c3ba8095011a0154029804f0da61f040f381bb1ae6318c0948ceb00f235d403f8d710056334a03fc0950dea02340f38053009e318c02a8d7304421b9c003801708ee36dc6bb86290576359c0148d030846166c2f0853f0016175410a40798f82))) (q (ReplayFast.packedGroup 6 0x11c60018fce88d7000c7e6445580061e12224c0031ec9111e00184cc8887000c73c443380062c12210c0031ca1104e001864e8813000c66643fb800617921fcc0030e3d0eb60018c408757000c1fd43a7800634ba1cac0031f250de60018f9886ef000c7d4436d8006362a08bc003022d04e60018138865f000c197436180063d421a1c0031ca90cd60018d068653000c3fb4313800612ea183c0031c310bd60018e7a8143000c05042eb80061122011c00300450ba60018e0485cf06dc30c42798a22366213bc4d5005109c619f87fa84db06c480042258722241a110c59f1fb5085675c809681b7036c26141f1800602744998f64829b16840a641ed87223b7c34786af063236a466a41db89ca3d3a0ccc20701be3b520aec59d066a3d3c17d82eb091a3f7a0a6c003066a3fa2099c22f196902b600185a11a4d02ae6ad8cb51c1e32aa04cc59d0a0101fe05c845080a7157c190402b800605646e683f51a1500660428f3b006e11e2004c009092a014a004c02b00122cc458a8b2916722c34226839b003100ae0048b2109a2014c2538009162a00ac5908ebd122a2c34598839b12fe0e4403b8be31a460ea428440538012014c5948b39161a113421c800916722cc47868c2680a7002459084d100a5015603b8be880a7002459d8b210056014c4fe8055162a1cb448a8f97095221ca02ac009164200ac78980df01da03ac48a8873039e1bba029c0091672014c2488b1480a700ac0048b3b16623c3471f8fa48053000c0ac81331d9a04046c3400980aa13940044019887200a2004c0ad0c6602ac00483231006158c01580551d7a337c029849b029a01fc5928b33121e0064584407f813201fa0a6c90916222c3c5818019836e10e400c409981322444485890d120e10e41c886b080ff27dc4f9807e821f2c4c7418b2e815b0154272810f002e014c02a84b70b3e3d342e0813b015904de00190151f46008a099cf9f02b2046601c8d46821f015426a801700561ecc24e84d5009d014e24a805508b6043c23c8119007600ac2f3849700a612446a284e503c63afc099831517da2f845ff8173101104ce61a85590ef1046602a845b021e11e41cf837509ca3afa03fc9f513e201fc4fc4113800618e2087c49700aa00ac272865902ba005c272859f1e9a1ecc36540ad81560024015832300aa351405689fb11923ad40d981b7106212744fa40ad80aa00ac056833f09ca005c02740ad815a037c15f86450c8e1a0c24b80df1e3e11bc58940ad80aa00ac6a28bed092e043c0568b1101da2442087c913162502b602a849717da00ac6a280ab0646127478f8fbf0cb60d5c719829b116102ae004805500a600ac56189df021e037c0558ac51a8a02b442e410f80a600ac19f8a4106460afc31e86450c921a0c16d821d021e2b1423784951575043e02985390a8632d456040ad80a601540158d4511f211842d78f210d7a1b14076866f0d2a2aec0298055095211e455f8385015a3afc55c83eb0d2d02b62648319157102ae004805313be014c01580551a8a125447c8abb013303b464f86450d0611ba004c053001202646df8ac48133167c04c40a381e201b2004c59f0012026601582ab00aa028c70e82d3026e0262051c0030b5200ac1558055040e085c10c805b202e405400f815f0a160c847d580a7073e157c2268c271c1a308c61283f9160d002601582ab06860cfc02a80a30b2a0c3416780090d960262051cb3701460a6c4be40a380562cdc2cf82ab06460d5c32b834b0146158c2b680a70b01028e59b8055012e2c9c6b2850b014e161421c8b0a813311842728fcb091e164c2b9852a8013000c15582cf059a00f409284b301fe03c40a0844d06ee2f3460d8c170012177c32e82e718320fd471c84bd1b0d025e26a85bc811b0c342da407f88721ac2036c0031db5016e00182171caa144480b4055963a014c55e806d00b601fc58b8053157a0154718832306ae025c32b834b0c02161202dcb1f012e307404c8b1b00b601fc58b8053157a1e343c4897b183a16b4363865b0d860d2c14d8e030c32023460a8443031e06ec1218e690bc62f4a04cc09700a62af465a897b053608e460a4097812e2c7c2a48b18812f25ec02a8803099201fc58b8053157a0a6c08c84a310e101560298abd0ac615b458d8b1d012e2c7c02a8323013214f458c409992f635fc14d8dee812f2c742b68b1b0ac6150c02d405580aa132458e807f162e014c55e84a312f621c414d8118812b35fc1078df080ab2c742b6856300aa18cc02d8b1e80ff167c03f408d8a8634fa03fc07f09362c7a03fcb1d00fe150c58d808989b6005a03fc053157a16b4363865b00b6158c2df832306ae01b614d897a80b716b4361834b00a62af46bf897a80a7000c015833300a6016c26a84e109be01b458f807f0b7e158c2b68575163a2c6c05085431e0207743a3407f8006014c02d84df09c200ac199858b201e096405081dd1abd016e2cf805b00da2c7c58b8053099200ac19985bf0ac615b458e8b1b0a863c042d682910d8a0d9c34a81b109f101b6001802b062233d202dc4e500a501563198b1f1636150c58e40538f2600aa028cccb0b12157425f404f8b3e3aec06a8f4c805729e40158a5d009e1ccc53b404f94f229bc53a804f0b3e13947e58ea10ada3d32027ca73009e27342a4876312b9) (q (ReplayFast.packedGroup 6 0xd223c4ca0f1fd6280a3c3c43d130913be21e8b4a89c313bc270446d871611b2140c2810461001622e80048ceb2a9433a47838ac6135465c46e5920206ec497452b8f061eac3728aea8447088c29540a38556028a2ffc58b0bfd1e1614190128447167c77e404b8096088a346c2a90d1912ce23084b2870f0e1c28a478391fe20340dd892c8ceb19d4468477f8c32251a3bacdd11bae0f146ed476f807e3a2a3b6cde919260f246f245ff8b2217fc7d547678652060a3adc35b0eb6216a3b2c4ed0bc91d7615581a701ee178a090c2a90b4a0bdc11782ef024209bc1a1475b836623da3acc219007e0b523abc6c70cb61b0c1a5829b1e6a35fa3aac4cb06860b523a9c12100d91d3e11682a6803b0c2c1b0801c8e931f4c27683948e8f07547c880cf03091d16556853f154d1cfe0d88f5e8e73186445d401d86ee007403645e58b3e179239acbb90a7e2efa398c1af1ddd0de618283788e4f2bd429f8afa8aef3f1c44f43798b3a15dc1bc40a38616028c0d340b38e4e150c059472b974214fc5d34727927a14fc49b471f872a3a52388c1b509fd119668e859d1a91065e0da87c28197032c0cb415b9976360206ec2b908ca047c0ad80dc8e13054c2728bb68e030c143804707a02206a4381c111059d1c060828cc7059e1bfe1cc839706c11bc637a8219042e1bc237dc15308c23a3462b46f9866a39ca37ac2cd05aa04041b046f380160b4a378c00b06c20b3a26bc1c909ad1bae04881e08dd30a0c6bd4525855a1492370c0770dc11b7e2c386de8dcf052c0bc45ff89aa40442e044038bfe100c64a83d119391b8e7b18c87079e374a06cc459097e131419e84e701b11b860738bd486f311c426683791ded111e18582ab1c3a069c10b821901e2111c31e46df8b1a13547f680968db7024c15346d99e52042a36bc4e51e991b56048809f08a5135e26b85088da7002c80246cb835e13c21a2cec51c81061e2d08345030d182e406887700ee208a2f7c54d088b124c00442a189420022064c5af0d8e196c36286950d7a183c0dd8e4109fe1e041ac840b0162067413982a1088a17bc03b8c0f0c1605ec064814e8d83144415a46bf8022020235cc28d1dfd1a5e03b89908d0f1164247415388c2054a334c45b0b8d198e49d89b500ee2d5219ec45b0b250cee19d833d0141132e08384ca8cc3116c33040718b52198c05384990cc601c429f85490b52029c334814d177d19a629f85490cd2124c5bd46698a9214fc57d8ba70cd224f40db8f23146a0bdc25086b08cd3152429f8bbf172a3514556466789320022331c66300e2153400442ed85620cb417687d480e3199c0388bb91d2a0cfc55346678a9e002424c8070899703dc01143819e4a2dd2138c4d307e612fa038c4cb00e22e843348543173e08bc1388a230cce124c2c78b6b1aae3c9444a4133867e1f5a038c4cb00e204cc15490050cf20c4c2d38bb9171e0e043bd4271a00a19e41178d9d062504ce0388a2f0b5204cc05384a1113e16a40538f2509262dd2099c07102662ee2038c4cb04e201c42a190050cf20c4c34389af0d2e227457981bb0d670a6c3c04687845e367233ec0f5004519865fb8e5284e309c43118133155609c613885430d0d09c6265854304e22ed419f87d7171909c60998271060219842a78009099628cc451867d06461f5c5c9467d83761d74075849316f119860998af884e3150c2d48661014e28b4138889d1e4a124c5b942718a8609c2330cb2b0f9a0cfc1918af9114617760dd8eb4899719842658ba10a862e7c33e85dc8cbf0cb417d87cc8bbb288c2a18b9f0bba0c044968f97112917763e6833f1749132e2ee86610cbe0bdc70e8219042e132c0568bb8899724dc57a81b709951ac60f18bfe89970ac461c84c917721de42d08ca71fc2156c265465f8bba28bc49b869d092e197a33ec2f70cf91a767cb889e8d03168402d8fe08bbb17742a18935026624ea2eec6610a861a0417b867d0bba1a5e0568bb48bbb26bc57981b705362ffc60885dd1c251a1e19682fb029a1f345da46818cc2150c3408a2d0d2e0c04343469784e21a1e7cb889c84e30ac41388bb48d03153c33180088cfb387410c82b10b4a08bc17780cd00da111c1be8f8c85a3086416846618cc22a9c2a780088cd32c8c2a78ba08cc3198455386630a862ed232ec65d16e5199e1178d508cc708bc2858d508cc32a9c09986228cbf24dc5ba8f23145d19765168f231269195e18281a70556388c10b82190c9f142c31ec455181918e623184428c53077477b4625819e042a30fc1b51861187602b8e428c13142c63a460585562cd22ecc1a30bb20782300cfc1031117f62b78571014117c603b8bd68bd7167c3b345e9862211aa2f2c7390999178e22c84428bbf06cc30c422189ca08822eec0911c291756049809d03bd138627680a0834b0d7c0d2418789c21702007c00f030d17363bd85511f95171608983350b2516ce08281a6837306e4359459b8ab217120d6c1ad091d16061258247017a01a20d0c0d5034111261428d848173112419480a1017206220f8c09b03e115760d48d0e8a4b3914169452389aa014205bc0b70105000e0018708899b000c3f144cb8006405a25ec00320290ad600182b488bb000c22e41a5800606921a4c003069112ee0018fd88967000c65644a780063a92246c0031d25) (ReplayFast.packedGroup 6 0xeaa0c5c4b307e2028404081c31efe06120a4c2a50b1616441d981359c9217f40e18135091e0c1c1b241358d9a0d92094c3051d460a8c1d582cd0176163c24983b90e8207041f4856f1e21048626683b509da123a07ec2d50176124c74540bd9e1601a401882d481770c1407e80bd047e00cc05d836a817b03f416a813d06d603f416a8031017a050403440fd860a03f409082a90de21444622412181fa04841828ed103e203f418281211cba3b44141849d09221bc4314801f08c6028409184d907761cbc24784210b0e0e6c632412181fa0c1409082cf020a0522090c12101fa0c1409481cd06d504a61828129026905be00a858f0b161644632848f053e351a094c2ad05560abc2c7858b024203f41828105198e1f341308d8901aa1a1c0d581690ef6093403787cf051a1582090c129024203f418281499b2604d679984b68243048409482c90b1603f418282190b6a12dc0e68ef5031104a607e8305020a331c2d982cf0eb20e7c1ba82a3054a0abc77a8117001d048618280fd059a162c70e86f505460a9409083bb06f6133408b8a9c82430c1407e82cd0b163ce47988e1d05aa12dc15282a31bfa164409081c3026a0694050848f09c62a72090ce990d9a123c74281af0e92052207ec121060a03f40948363065a2bc4383813198862a72094c12101fa0c14248849d0b4e0aa475181e904660bba090c30901fa0c140908f2f06d607240948131059e16442c582af055a32bc1828343077a1dba098c0fd02420c2401e83051e5e0dac0e48129042e11543b785a304c90486090830501fa0b3c31482a306120abc1a1813106be069c1bc8eb70a12137477741318b16164409883650392028409483bb195d0486184803d01fa124409083a1003e1274085412181fa127418280fd06120ddc1af8491054600f416483af040e126c1a981e90216033c1bf86570662029c004835102421f0c37e818b186e31c40b78c6086ff03f4182830906ee18a400483d306f324cc228841f0d5a3bba1bbc2a301fa0c1401e813106ca0724248810b003e0e8400487db06a31a9c1e9430981fa0c1418482cd0b16164416a836b0bb204d4132c265195d0c2607e849d060a03f41848e1d06be0a8c31482cd055a163c2c582d509221b6400a84d706f20d4449984dd0a110c26151830505aa0b3407e86290b1616441b28135039232bc05083bf075505260a4830885f33d6407b811284cb093c01e82c9042e18e4296824c82431f2464540fd81fa0bfc07e830508460aa42d3837d05f23e8475182170242386c07b81c68243048475140fd9c0e03f20a4ceef1d3103f6182826505460a9407e842309be199410b82190292071e25b847b06fe0dda0a4c30505920d841dd80a1096e121c0e3814889bf108c182866d042e08643558373089a137a336c0fd04ca0a8c332c3050755143e3f5840288470c1422687b487570b3412582ad046103f618283ab077a108c07e821704320ddc25b40fd860a0b54166836101fa12da211c50f18ea0abc1568754875711341d5839b0f8d0eae13283050a1e31d415782ad0eaa005421182330755108e1828413889a108c16a4265889a0c14132800907360f4a132c44d060a099416a82170012104c3b745e39c3e0daa209c2d504320b3c1b083bd055e163c2c58217034e125c6608403082603641b1866d200e1a1a132c497060a099415682c9048a178c7e880270461178e1328305020e0d8422683bd0847002423b84fc84cb03dc0838305059a178c10b876e84c31d646904129826a3e7409140258cca09941308025084604a46178cfc8fd711dc71347e59fee04b40958ce48e9b11ec201443f8a1618e21e4c5a30a1611ec29b416d887e1d341e4816d17aa1f940b78ce68c731c6c31c802284c31fac0948bd51a02098467f47eb996634a41308d2a8fcb33bc1e48cf086a33a8c70e835083e306bc0f847e38502093a0bbc25b02ed1f7e59b8b0b08722c9a093c12718b5067e0cf86d08fb7141c20147cf9cd60d8a3e6c75906ea1aaa1f7c3ef0141009e01383688f6b0f3400446ab86c21ed226fc3d30011135e26b83950ae60ce426f901a8a431aac2908d6e8f9332f4671418b87aa062a26bcf810f4a0d442288e7709ae0fda0c5c3c91b2235840c58cdc8dfb203c40688110dfa202a3e3c40300110c26184836a8f8736346ae8cd90316326a2ecc2cd055a17623e0cfa105f218943ea47ab803e005408540278122026c0f04025804e00945ea476f849a101e7e883628807100c20345d99fa60d8a1ebc36b0bb20d8a1e9c76f07a60f5c1e88c8287a7322c1e98dd08dc73c2c034810705a90f3637183cc89fb13f43d58c4b190d0f366458ddb079a375a375ceef20361bac1b547bb8b1e0e0a287c58f0a1a143c3dac4cb059d1ebe21a8b5a8f57328c1e28c828f4b027c72f47a18186114a0f4c2cd059e00f40f4476f9bb6321c1ea8dce8e831dbc16a40798e8201e46f6479d81ce165e29e9002811b165c046479b867e3ffa3ccc5a1012d1e5e565839115a91e363c68f5c8e133514384464b99d23e7a0c8c43919aa30c418c85851f5a09d40c8864a8e073a7c38147098b3e1c221a4c36d0692008a3cacc491da619da3c8ca7f1506257c80e8e028f1b0e1476e478b86422f1c5a247058fbe3abc38246e583661b922aecb3f08722daa1a4c1550aba))))) (q (q (q (ReplayFast.packedGroup 6 0x5040e384028503017c22381f084cf2dbc5bf8439168108fe2398514846708cc11f8b7684cb3e545bf426184323c3a125c24f0502092a0f8c1f10946017a0f8cab703e22aac5498ab5150e15247f5423f87160e3c5a94233871a0e3c5a042279bfe1f7a0f8c49700bd07a65cd8fa51725017e02f84990002078c4098bfe804f009c80541c9836a06cc57741518a7a22a2098c7f3019101f6706820316f1019644c81b710d9017e03e80bd011e000402f8151026201920d6c3c51bc9067e1e583c71bc504c609882ab034e065e3128d8082631c0c098407d80fa0aac0d38e1d0432085c00081510216033c6c0843f013603f40c9416381be02b65558ab70a9a065a03ec06500fa058c16785030b220abc7bc84c1153901f60b182cf055e0b5410c815100123e3c1cd80d5090e048c047807d0159058e0a880650002391454e8c4309a2033c0b0813701fa0864127415189220192090c69f0a35045e048823080cb3ccc032408d956215045554065896e0004032821704321aac00f808d0556048405e808f022d04860008065042e086404682ab0eba1aac69c801f049a03f408bc1a501b103f604d808f054d03660b18d8081970354366831c811b1aac04682cf0b162a7428883f501b102b60b688f6811b1aac28882e903c60b24065843f0b26166400480a70912216c09a80bd017e0244049825d0af6033470787cd0ee90196032874105aa3a2c01880150002387416682ad0b1e02b4049808d07821134090408d811a12da056c0ad089a03f408b809f0782048627e8a78822f0a9c7de40fd8bfa3c643a7824e815b026c153824e80cb0b3416a80d11c3a0ab426580cb00ca0244047809304ba048c278858f0b161a1c1bd83bd0af61582032c2d50dc60b3415684cb05aa041c16682ad08260ef43f185808003000405680bb09320192065c3f50cd10196000830500ca167c2388339066e11ac3b285e50ae6406a032c3050002167c238846b1b7e03f410b8219022e1c1c0328a9b09ca3f2c25e8e7f07ea15641b087ac80cb0c1405d80010b3e03f408b80cb00ca08fc2f184cc822f0c14000859f08d611c410b8e2b04320ce405d86f1003e09e41d8846302460b2424785bb02a1032e18280bb01fa000410b82190926167c23880cb059e07a421f845502423f44152824c819703f410c8305017600042cf846b08e2081c19c8591055e0d8409183b1091e139454c8fa5152d009e0e487348003000425080ba8003000424c80ba80030c1400082cf055e03f47d0821906c2162c2c881a7042e02ec1d88027022e032c0d68eef0246067c0b741ad8b1616440d781ac82a340347be8d46822f0c1405d80fd042e08640008fa1059e069c1b082af004e045c1518362822f0d8c68c8d47054a070c2598168804f162c1d88591004e38ac3d280cb06e239dc3d2900d0d9606b437540cb850e0a2c71e4027804e0ec406540278546009a065c3631a320a9470f8e810be6123a000c00101fa0c140658151065a1f5c08b823305e1078608982b48197000406587c102a30c1400080cb0b4e16d406f8151156e065e1018a9282a301c455b40cd8a221582000c0fd042e0334005821908aa078400083f51e29000606681e101fa000416482170016065c69c80bb060a045c28883b1033e31941f88151065d07860668a9d01fa03cc16481a58432085c02d8481026d067e1f2824c832f03f4164818b842e086421f415180ca093208bc19f06d1033608b80fd04320004065810b019e03341828657042e02ec3b7806503c20daa08bc001060a0f5a065c4930175000607e82c9042e086418280bb047e0a8c152823301961c04189811702a202841f880f3022602ec1d884551b3a164c1c183850176127c0798151024612041f1842b0aa600020bec54902a7150c5c6400181be0c840be800082a30544066411781fa032c18982a505462a740a983ef022d04d66458d83025634da094c3b70a160fda065c0fd02520d0c06782a3054a032c05d83b5014203341dc849f026a05260a48623156d05263a28ab6826b03f455582071dd61af42d58ab6819b0cc436840cb81fa04a41a180cf01a60c14066821704321aac11982a3047e037c05d849f026a052424080cb070a0f8c75d8a9d0da20d7c000c18b201600020c5c00103921c347ca40cb81fa0a8c119830502520d0c06680d3026a085c10c86ab019e0ebc152823f0522037c05d835307d210b46298a9d0da20d7c19884090842062c80580cb0f86228443d8391110d062e0c580b3039215dc39581971f29062e2d586c306961614065861b0f85032e3d48d591bae376429080cb1a6d052607e82a304660c140948343019a034c09a821704321aac05d849f019e0a9411f82910592037c103848f09923a040a483210da2094417a83e9070a062c4e082670c5e19c428d8bba8317062c05981a50393150c2a48bb4834b15dc39583451f29062e2d586bd0d3619fc28c847516f105263988d18826b168c29a848f08523a1a094c0bb01fa086400f822681fb02ec18282cd0b163a8c07e814905aa163c15681291f5e01941d88247080e162c2c88134829302ec07e8305059a04a416a858b0b1e0ab47d78e1d0546018403282af0b1e164405d83b103160f941c140fd860a02ec094806101f904a6182824f060a3a8c15180bb05aa0b3409486f50292) (ReplayFast.packedGroup 6 0xe940b28a9c806f07dc1558f9f040e100c1d280a70e9a14440b28487078217540938283115900c600a830d01020c2c00082c7006e00c4034808f001212440cb8162806f005416382cb061a01fc040830b000202f411c80cd006e0212066ce01014e097c0048e01019a143c08f831b12d9033624887ab1c8a0f0404f8230817b005403f82cb04920b1c1858001001202f428780c51d3a0a9a05ec0bd012636541e040bd874a0fb4153809f04fe03341e0407f81020054185807f048208ec05e8f6f034a062416981c503a617f47fc40bd802a01fc120830d0616020411d81a5017907de248809a835b12441cd407f810212441cd807e815b031474d8d7b054d01fe0568015001206b40c581f700fe091610b8219058a10fa03fc2d300fe162c20d8f6c83ef142c000874d080616442c582ad058a0ef4219804300f607dc12483ed1ff107de1df83bd0a1608b403781f709660fda03fc07f1dc61a2c0c4407f80fe010a0d6c015015a06b416382cb0a1600042d1859308c60914115800a848b092472d8f18835b005416381ac83d308ac7ea41ad8012142c3a640ad81021244056800903160054186830b0135062e155818b1f3d02b600a82c70c12005416380df0a160c3400481ad064602b418d85a308f6154c29841ad802a0c2c00080090a160b1c713874d08f6047c12241a5858e0f2209ac6bd0d362d247a58b92817b12447cf80bc823f0d3c0e3845081030054185830d0002020408f8f6f048204d425b8105000a385c0c44135814e069409a8008834b06941558f9f1e7a00c4034834f063611dc155811304b6155c23d8c650995069605e82ab1f3e00c403486251b1d047e00a830d0102029c185811f096e00141c281ad002a0c34000811f061612dc08286051f3e081c0f48b9c823f005418680810616092c08f8009034a029c3a8838503590696163810701ee11dc2268403090a11ec1be85131c35047e1258001002a0c2c0f1830d0102029c15582811f3e08640d288ad024e035423e8d81023e044a0d2c015061a0004125830b0102029c15582811f3e1134103800903c60a1c43781a503d10a1e76e8403090e049c141ce0d11190a06155810701ee11dc089844d08f61f1a032c0651021049e3f28127189909860f3803b001d02060008015061a09840408ab684c30aac304824b802a0c3418584b6848b09143b64135826a2ada112c909044a2432122c245191e0f3c6f0424587aa0f1c648408d811a2a4c555838f035b2adc6148aaa826b16ac35e869b15622aac0b88a86822f391431e40bd8012026e47b8a93015a039c42d408194f22aac2a685ab0d863d741a5838d0f22297a02fc5a30a16164c2308a9c803f02040074015803e126409a805f002a069c0798e1d0432044c1558ee90002007c2d9809b093600240538117017a0d3c6e541179c3a0e6c15582171a72093437481168293219c430886b10be165c4344135802a0aac191831b04b2017c0d380f31c3a0864089809b1dd2007c2d9849b0012029c1cd811718f611ec3ba41178002064c15380c50e99005600f849b00be0054167810501e60b3410c82170136007c08b8ab7029206b208bc4d1026d005602f86f1002a162c00f8135048a3cc402f801f01361bc400a82ad0932045a122c2c903cf0abc0078d47010302040478168822f092c2c08117017906b62d581e70d79026e04d818b0599026e02f86f1003e12641de8cc109220e6c2a8809a826b059426886f106f6127437d40ff82b2119c1fa84c4803f007c155805f0de214442d981ad000203fc3028e1d1982069c06f8207004e04d20e3c09f0f4506b62318728826b01f45ce40ff80be007c155800101fe03ec15586f10a22387410c82170c7103fe2a9831a81f739dc14787a2803f017c378801f076203fc00f805f053e00540108135019a09747c08e010122093477f808101f60a3207fc3bd003d026e2c887ba803f005400f8021026a017c000851101fe033412e8091013602040d684670706071c24f8282838f005409a801f0a2203fc066806f0042097404d800100be024404081ad08ce0e0c1c28f81048e081c0e341ad82d20a1a0cfc1ad033e37841e88de6835b37a40d68dea83cf2aac5498bdd14f904d602f81350de1050610380df00f904d609a802103ee017c130842702820ecc70883e10499050600a842700020ef40a0857b1c22026c2518599010202f40f3837d05020912130c05f05aa03ec00a813500020ef40a0826101020a3216ac1350762017c09a8373198e12da14fc37b0de10a1e0c28f83001d04d67998134850712541cd41418122024c2bd4135826a128402f81351dd205041418286851b05140c442878b1e16441c186f08507125c1cd41c79b3a05240e34281859206220e3caab1e0a2ada09ac05f0de2050400081350a22071c63283e504c311242bd86db0325071e02f8001096e041422e82cf0342162c24784291dda15ec04886b8826b050428681c71b3a319411683e5026a081c55b8aab03e2383209ac01f0002093c07e8e130246216c5558ab7026a07c62a48ab4838f017c25b8cc71e7200241c282071556147455b414180be1bc407fc3f51539017e02f849d00be128c0f8805f0146008415582811a72000407f86d5089a019c12680c5054d03fe0f8805f0146008415580ff04c2069c250839b0012)) (q (ReplayFast.packedGroup 6 0x3e94570400b8556008413c8049004200041558d9700da037c08280cf001606040ac810101e6044c1658023006e3f5412d817704720c8c091805f04be3d9c4d44123904e15dc12f40cf9e262b62036c0490202041406f82ab1b2e0004010806d00160564091812b019e393a095c54904062632091c00b02b201b41558101011e033e1918177019b09e41b6408f911a17745c2406d820a037c0058159011d002e155832104b609e4005404980420aac066804906460c740d380cf00da047e1558278819b0aac0248323063a0c2c06a800103c60c6c12d8021019a047c091812b1f3e081c120808d027e049c29f854d01661cac38e8130827f39b4452412b85560c8c18e81e30636052c06f812b0dca0c8c78f86110c0e05d409788e305b22fec7008929026b1394664412b901e1dac44b412385560c7418580d50002078c0a580210a56227c3f48ba1126e1fb42d780c90d7a1b141e1860f0d2a05d427c80df09923e7c6648241014e049a08fc2ab00920c8c18e831b04b603341858021023e152432582ab06460c7418d825b0296037c09581230a92184478f82030cb604d448f813d836605d209ac6770376186445a41238a923c7c101865b103a202c1738880823f033418580d50002078c010852b023e3e7c120823d011a00c441189af0a86049a08fc0df0296184478f81750cb61ce2066c30b0002078c066812310d50336000830b01aa045c0f180210a92047c7cf82070482049c066411f8296045c08f82ab025709e4265411f8a923e9430885b1040e1af47cf867f01be11bc4308ad5188e23ea024c001009204ac08f80a380420aac051411f827a1ac408f81350dc904f629586b08257012400082ab004204ac051c279014504ae70e81a70556032c10380cd03c62fc45ff812b0a5638347d28bcd0e4e08dc65a40cd90d6219c06685491c150126000830b0092047c09e81350dca3ad209ec52b1d69047e09e811f1fde3ad209ec1e3113e14ac411860b05362f5c05b8bfc826b15247b38eab1c9e06cc45c411f8a92393c4108ff110010126000830b03c60084024809b022e048c2a485ad0d8a1a5409a811f183d04d646d8a490c3e290a091c90112ea2bb456781b500ee18440bd8bd701be1fc47cf411f8a9216b47068f5d0d761b1410386490d2a3e7c16d80df043a048c3cb8203023d048e15585e71e7a044c19e8fd50b7204da08fcac70c3e23ea08bcaf50a562bac56680fb8b5e036621c818c809321ac4328819100e219c422885f019a152421c80771c1a1af436186bb1eba1e3c10382110416183c337834b0c920e2414e82951f3e100466a82dd01be10440248178819b21ac442886681372b9456f88fd15c206d42a48c06811f2b8456985490405023611a8cb4810306ec0d9893080ff0e141c88005151501ee0008a5e807f072401281bb1261009e089833c804b21b40e48902804300541868021156e008455a8001002a0c2c0128021004e2ac42a185ad0d8e196c4b68a691556031c14d8385000a1d6a013c015061a008455b8015061a00840128027005316b435e869b15262aac7958a868043008400082ab007e00a425280050fba0e5c1cc8217027100a6000803f00520054186807b173900a6155815902b600a203dc025002a0c3403d8f9f040e009c7068b9280f7009406f805f04062da202fc17d172a14fc5c7403f80421264012801506160c3400081e3004e204c603403185362ff2012c015048a00c41698021002a009411d83e106e10096018805f05a6162c010850b007e147c0008015061a0c2c03d83610766406429b8f6d0ae208e403782d306c20abc24c807f07c6079c0d084b3010202d40124081956e216c55581f1024d01fe1f48453011e048c0b7407b807e017c01882d3055a0054185802100c215c412e856f0b16142c000851f0772126429b823900f60f8c01d81a1004b25b4012885a80f7010c1f4807b08a501a670480a080c3142c6aa405f8042124c0188021007e000400a830b0932078c42d88f71526039c4098bea807f062c018c031007e08ac00a8101058e193a01fc1a5002900de034800a80630054163850b18ea0054018802100c200da018c031002a0b1c02f4031802a0b1c1658021006201a401f8397099501a628581e8807f00c401f8015006f0b1c285830b022d00c60108499002a00840008fe507720b1c28585a30e36164c7b6846101b2023c2294021810200c400a830d00fe0c2c00080211ede090c1208037001206247cf81d300d200d4002808c806f3dbc1638105020204f409f800900d20d3c046810101e6044c082839b030a00240b580a702b211ec0cf803719b2369c6c683551b8900de05e8232804302040d68031000a02040108001002a0c3403f8009006e085c10c82c501360d24046409b8a221d346ca85070c02319201bc0091f3e0232010c031020a00241cd8031020a0054186807f011a03cc0808105002a0b1c165830b0002044c3a680ad0492380469c831b1952008407d81c702b20fda018c015061a02041858031001200dc120809a806f002401b81ad010100de01b8031002a0c34040830b0fe2026e7cf81f6806f00240188015061a01fc040830b0002029c01b809b055624cc08f8d810636035428381270aae22b40b280bd826a16ba04dc0bd0a0e026c47b84791dba05b422f8166817b) (q (ReplayFast.packedGroup 6 0xc40028b9c8063003c0128e1d042e069c10c845505561e2c2aa87ac804b003c01280150dba00940028ab6805308cc08740258052128401d8dbf000a0092014c03b000a002401884a3005100c6007803b00623dec25b403b800a01fc24a8a9a80631264002849b09220024014c39b014e08cc611402590b22abc5428a91155223d43ce8ab2801f000401482ab05ee00c459a830b004211843d686df03c60c34002805f09ca167c2898d390076037c16580cb001e00942478055096e0f841ef808104920a441ad86530cfe3014237826680770aac010827909ca3e7c3de83428063001417b830d004200c400780df00762e62018c03100523e7c10c821705560bdc010859f06160c34002800104f20fe41a180dd00da010c0aa8cda80870e8c02f81e300aa010c0408c01168e2e441c88b6680db16342cf86ad1d2a136c2ad83db091e1264111403185ee008401482ab08b21eb47cf8219022611642498ff2805300c417b802100021c24014404380da21b2018c30d0106001403e82f700be008418580551536118401882c70f5a118427286590b8e04440d485591d5100c6186830b00020bdc0108005153612dc0f18043048208f4750812700622aca021c46109ca167c29282d3055e241475083f5091e008c1ee83e10085020e186800505ee008403f8a9a80fb0bdc002830d00423a5400086b50352310c54d403b80762e5c29e8b9080f710dc2024055915220a443d88a71142204429e805480db25dc4818ad10dc22b6a012c1e3004900c6036853d15fa00c44dc406d95ee00c44d9405f8fe202dc3108083010a09240488013046100c60408030804b00944bb403b968e2e448018b66804b240c56880250be100de1cc8edc80530c3400ec0051535002e1c5838f1231001600582a9003a00142858f58800b002c002801d055200dc70e81a704320be200ec00b0552001400e82cd042e081c80280df0da609e4036401d803a002c0388005005238740a081a680530074005807100510076002800b003a00ec7f08cb702be1a3201dc00b000a017c038803b0dd9017e00e800b000a139471d8c530d19007600582d1003a001470e81a701e2017c06f820700db01c403e405f9c3a0aa4340403b8d3619fc54b85170332017a00ec00b00e200a400582d1055209e400e400b800a008401d82ab019a002c248803b055600840028e1d042e002c10c812b034e1e2c036862502160c7406985b70d5901b6051803b8042002c0448036801700ec010859d000215b428585a9001614cc024c56d0b3a005c6dc85be807716a40058037800a307400fc6230e89003e22c82c701ee0122002c03705ee00842d4807b001601b4082800508ba003c2ce850b011a164c79e826109ca005a007c03700da04140028d8900f6000418582f7034216a400580210136124c437800f0076007a04dc1570136167c36b409b800a04141cb86ff06860b4a036c2f7000216a403d800b006e0084185806d00fe1674285833d0cb213948088cc880ff124c110406d83c601b404d886280f7124401b406d8b5e1b1c32d8a9911da21442ef896280bf11bc544403785ee00042d4803700420c2c02f806d10aa29945408aa712ce2a342d7829b1e3e1af43c0865b0cfe06c454b835708da11bc7aa84d50646002409683e70896170c1f68bca80db3c7c2d7865b0d7a19fc03d8549020e15242d786c3069601fc036896080ff3e9410385490b5e080c7f580df12be0b4c2c5875680db380c30c826d1511017e00085a905ee00dc1858f1f0cb6017c42a8a65154e2a7c6fc896680bf000417b830b004216a401b805f0b5e1af433f806d00f72a0c7938a8e80db16bc36286951e3e196c00085491eba01b45308feb00f501b6185806d00fe0e4461881bb109d01b64af8a7f1bf2213202fc05f1e3e196c03680c90a56045c1ac83230269032678f865b0c2216bc35e867f019e215c5338a83154223cc3828a8f0ed211b4064406d9e3e196c0368a650a562a9c30c896680db01b4067c549019e041e5308feb14bd033e2a480cf1fd6213c4b088ef0c31033e4af88e914fe21340da861880db2a0c54787451fd5017e0558a89153223b442886231fb900de010800b020e09dc010806d006e3e7c103808d019d00de036810700420aac00080df006e048c78f86350b5e017c3618f5d04060d2c4c68b3d16ca380c727829b07fa0c8c77c826882472b4c02f820280db041c185800100da3e7c10c8241047a351c57080d51e3e196c5c7888d133a0a6c44d861880db00840838001006e2b842cf8b8f133a16bc02f8756806f0404079811305960aac2ce856d00da00da083c02100160c2c0838f9f040e085c10c808d024604ae26a87bd026d048e09180cf9f4a033a091cb8f16c622344938b8d0a863f72083c02100160c2c09181070042002c18580df000202240958e950646017c101891d199e21fa095c14915ca23f45648ad30f3a2b8a083c02100160c2c083812389aa005c08fc499009d041e18580210016000474a832315c23ad444681b3124d033613c86f08093041c08987ac80170084024800b011f047c378406d86fa14c2005c02100163e7c0468219042e081c00082ab0092365c6e3806d011e0334067ce6d1729033644f8ba10376033475a408f95ea39b457d406d9b8e01b47d28dc7011e033619180cc80db) (ReplayFast.packedGroup 6 0x1b1434a86c306961af431f860f1f921c4c0db8eaf1c6617442e785cb064e0c9431d860d029e3ab403a8e4d07fa396466a841709f501363b1898f1dba266a025c96f1dba25c2018c0050b5216b4363865b0062012c026805f036e12b4066861901b1017e25688cc809b12b4507404b83c60c5433a8bfe806327ac4f389e3118e12b4018882e801b001402d8c29071a0024706838907220e4c1c28001010202ac29c805f001a012c0728e97149a125c423404b9d2e2382006c0df041a1d8c3db86bd0d861b1c30786a50cb6255c08380e31d5e38cc02585290a4e013420a866b0019041e46e8edd11bd017e02f8a4e815700044e389c5118606dc08540819386236c522853901ca125c422405f91ca039424b884880b7016c02f80810a9202245ae408180be000405580810a72037c61483850225020602f80808157001402f8001015616b435e860f18520e1408340ab800227fc614838f0ccd017e02d800100be153400484a50a9202ac0958b810ada167404b8b648257185404489428157022451e405f985200041c880a100be16b202dc5a900b62d3c0008005015616b435e860f18520e14083853901be044e76e84a90225041e4f088cb1416280426a85d71dba052c06f84a9027a20ca055c5a900b62d3c040cc290cce00041c789ff0ec6260202dc0010b52016c2a48f3f0166029c30a84a504c9016e00080811e2e002402d8763094a30a41c8899280b73c5c00480050b5a30a41c8805a810300042d680c707220e34004805f800a016c3b18539094a12c4457405b8d860d2c02d84a500bd01b63ab894a80bf285c5098949141a393c3c18d7e80b712944f140438ec6260a002c107000a017c2ce830f08d6010c02d848d0155017e0408107000a00042ce814906661402002c081020e0014187805f0b4211ac036405f8b520014040830f0002047479f8b4f0166029c02f8f2117c203b4256869680db076c54b4005800a041c040806c814704c4511406d800204ac0368f3f01663e5c7dd406d82920ccc2d786c306963c7c32380a300da055c0a0810a82af24647cb88768293275c42a8f9711e105067598ffa827f13843c94081820e0004040854d00123a5c29f85491e7e1dc44db412d8b3e11aa040c11d010103c61078ee10d9102060838001010204fc09680f11c1a083c459807d0a7103c67f58e0d041e03c47cb88270872119440b40f19c1a083c45a85390b5e03c406f878c827f02040a0813f1c1a3c94107881a82833fac09fce0d041e04fc7cb881d104a14e406380df070a3b7440f413f916a22f429c80c701be0e1409acedd116d04b604080051c1a083c45c8f97104102060838001000a04b4036c5ab0d861b141a58695026a20cc465806d139e02047204135826a04fc41f882d19aa0c641998f2c827f39040da84c9186227640288a1c826b235446788c501020c62096ca1900fe2752083c001020e04b4519893b1f2e228c5dc854f054104c644a8f1d125904b6083893b000228cc7cb811d114504ae44a892d1f2e288a094c20f17b1049e3b189ac821f09d47214107821e15240838123800228f2087c10f1c1a083c4608f97105604761878c1c822f1d8c459411380da245a087c101000200145158a0b11b228f408581b5108616ac35e8567095a0022085c457186104060808fa7020b00045194101820204142a481078ee226fa082c0cb0203000407b8549147903de00080e6800b12742488004806b00d476e4005800a2bc400282fb1d4604343908bec800b0004248849d01ee001408281010702227a082ca2f0203153c33340f7800a1534333400589220012079c001144103c645b8f97103d001624e800100c6001404480cb0002001404480e7942e3fac50540a3913e24dc78e8a2e80c73d8479082031421016e03182a5049d001660e84910932016c18784db009e3b3c002405b80b61294051405b861e000424c805a81bb1d8c51040a3861e037202dc10d0e42016c1cd8cfb1a12028c10780a1141503762d586bd0c7e000406e85ab0d7a1a6c00080f11e8e039a078ca0b147205c400440e7937625fc0b8898a81bb228c49d8f1d146503360668a0681b3251c7f5894880d309c403440d3926e3c8c5ba40cf8722285a066cfeb1425032e3b180a281930e444e840a393163fac4cc405b96f2228c49d86630b56016c35e40a1871a002204dc38b0bb50246158811c811b1afc046408f83aa3d02046c1d50e8e3e1a042c93302c1020e00089dc806300c42d840818992014203fc4e500a101f640d80e5128d01b65008f9710e9016e073860f02f2052c6218b9280ab107c20e85c2809315d42b980a080870cdc2bc403b836e1e7a018c1b501b100861d98128803b06c41ae8e6309f100560a38f54800b16b435e8a970d362a247958a7c8003001400a802100020aac002859d0a1615b42c981c10916005a000c001000a005615482f7045e2bfc1378752800300840028001001f012465a4005800a003c00e8e1d0432085c15586f100621b0400a4031800a003c047801d800a003c00e80150552401433c810101e6085c0f0401d801e3dec0078005003a1dec1fa86f0804b10dc2774005804a0aac0078031002a387410c8217056a169c002805b02be0c842af8e708063003c0128e1d000a13942cf821905561ef402d4005801e00c400a85a70b6a)))) (q (q (ReplayFast.packedGroup 6 0x9f420b85691ed1043e0d9865482130b8418a4107807203ee0fa80010435014625c833300ee05ac028801909d204a45f387a11a3103be107851a81c7038c21a84371351038e3c3898881bb107c2bd40d992e637244d340d39f6e20a2020c21b00822fd2067cb7d01da24fa066cab71f8a2e72065c99701da22fa064c8bf01ca20a2055c103194211e201ac103006902a6159822903f208041024037820600da047ca3b0a7a28da031c0630a29021e5f9851a810300245f2854b0eed018e03186a080fb2d7c1c88b8280eb089c5d587af166d018e3418be480c317f4030405780020072026ce8d026d0076026801c809305540778182803b018c2d886bd003a3d1c36286950016015c4c480751e8e2614024895e80eb3b3c4af405780c616c435e801d1e8e1b1434a86c30696002c02b807d0102021c199849300ea1f4a043c08f135102062d886bd1e8e1b1434a86c3069625a4043896480fb018c00e849100af16c435e8bdd1e8e1b1434a86c306960d4c005816b132a255438a871700fa015c4c7407d97ba3d1c7678960803b002c031807d0b621b1434a801d0922280c04785cd13a50076005806300fa16c436286950d860d2c04080a901560ccc0158a191ff60a4400e40ab80c616c404086c306961b1434a80a913aa021e2cf80868153002c51389d9011f007415282a3027d0206248807c80eb01d4004407d80c616c436286950d860d2c35e800b00fa03343c48081139e0126199801d05223c042b187d2803b0ccc6628f5f1f0a070c024801c81032f747fd8c3113a20a4439f407d80c601f476789ce80fb018c2d886bd17ba3b3c4e84057863230c47fd8cd50322105c02b810e80c7023c1a9800b01920c8c03180a90b5a1b0c35d86c50696192434a807d092e0204055876305b61c8c4df8725131620ac16e8cd508723fec08a8fad04f606e427f40ab941628f421c80ab1c4a13da064c07d092e01f4047800b06a6018c2d686c30d8a0d2c34a80a9010200ac05587630e4626fc392898b1056335421c8ffb04ea3eb427b861d09fd02ae06e8952810302044ee40a9824e28aa033c06706d900ae0ac802b0206328476e408f892201f2046c08f011a05a2031c063139102863b1896080fb032c073406784b60e9a031c76312b5016e3b1896280b3083c4b1400b8002002c021cc330009002e005854d0086002474b8a348087002c2a48122807b11e401e8e65021100366a58040801733a4002c00100160034502800d001600145aa85a916a2018c5a74005801600340028acd1232010c5a58f971e462cfc0db80a1130d010e000800b001a28145aa89190b52010c0448b4f0a71010e0768491167d002e000800b00b2010c02d40638a9e017e285856d1aaa0022021c043001a017c031807d00ce3e5c24b882280fb0034002807c80cf01dc63f80e50142019c2a7844481431c3c30c8067892e227a031c00d000a22ec033806300fb125c2954067801a24dc059854f0a1615b46aa890c80c71c3c30c893680bf24ec7cb84971145016e02c8043001a00147fa894f1466016c79f8a2f0a1615b42a78d5513ed016e3878619145d0166248800b80b60014006800b00b2017c069854f0a860024791865d1d2e2de202fca231fea03ec51740598016016c002800d0086016429c80d301da15743c7829b132101665118ff5021628ba005c00d00b224842d786bd073a002c250822480b7127402cc00d000a16a47b0810d00b201c418a8bec80b3003403140438002016424b804280b3001400689e911fe3e5c43340438002001400688ff15ae3c8c4f4400d80020034038804300b61d8c02c80670a72125c03e405b800a010c02d800d00e2017a02cc00100b2010c0068071000a019c05489e11406251c50381b70d650166021800d00e2016403380a101531d8c29c80ed1301028676c8a0a80cf045c465405980e223a44e7853901da29ea021c001001a01c4614838d0012124c021800d00e21d8c61480a100e2033c29c40438086003402c8071000a30a41c889e3119a01c4509806701563b6450740678536252202cc00d00e2001402c8067001a01c4040cc29070a14e406f8edd0ec62692033c8d913de30a41c2838d001228842d6845b1dba1af436284a501be183c34a8795145501660068071010201c429c80d91851010e02180c9001a01c46148391071a0e24004810700e230a41c2853901be129476e8e0d041a084c08980e501c6214454a875f0ec21c4c18080670b922f342f080a900b1044e29c80df1dba23b2083c009001a01c4475853881b302842508720819300340218071019201c44628c29070a0e3400485ad13a61af4362845b1dba183c34a84a501be1e544ea40c9819230a2067c4a1115d02ae0db84390cf502060678c2880eb158c0df4043800a00344e588e700e230a429c838d01ca2974250884a801b16a400680430a9215345ab80090a1639f45ae4043801a016c00080750ec614e406f8c29070a22cc79189811dba010a03ac00500bf27845018a07119606dc2d686c70cb61dfa006c001001a01362a4853f0a9a00240268771136e3a5c4df404d8a9228d4025c50b1cfa28f2018c4c906463322006c00500b600046148e0d070a0e4c1c8838d0712002400685ad0d76192416f80310ec614e410680df0096013402f81351169017e2d686c70cb6) (q (ReplayFast.packedGroup 6 0x48403389cb13c203fc7538feb0ace278c004845b1dba00dc07a85c480cf017c2d886c30696002c00086c70cb600747278e030c320c8c21c81b10376273c37780dd01fe03e4033412180ae01c42d8800100ae1f842b1805f00e21d8c2d4802b0d860d2c09e8cd5139d017e00080030ec62cb42a4854d00be2e9a08fc85901d62a4208bc91b15a206dc5a64115815a078c6c1803f001614aa032c057152d00fe01f806482270a9466240938126167c1d681150aea138203fcb6700fe2a42064c0c912a1044603b8122821b10f438840ef841e07ea06dc001000502e605c8001005a03ac06280d18926029a066cdd5127103161328fb11f6502e608988a5113a152400c4093812615cc08a409d8172125404e40b9813a319c00080dd109e027440b88570b32126c7a1804710960a6c42d8719100a1c2442840ad80020c5204ec8590002037442a809d0ec6205a04ec54910ad025e03885ac810b0b04077406982b23622015c01d1475000e0018a29005601a400184a3145101a606e8003145212540938a23144e01a45128545071e08fc5158a19008e351413140699456000c514856d002e142c39e402b893e27d2001c0030016288a001ca2702d601a4512894d0e6e1cec2a185ad0d861b1c1a5865b1446000c4f38047052e35fc7278e030c32159419181b1031e02bc50c86ef0c2e0564739802b01a204946da400380ae000c0234069944601a402b89e7140627144a6851f0e6e1cec51380cd0a92393c3c78f01064a0c9c217843b0ca101a6515822f008e15b429d85a5067e0ac41798778808f2a7c0348127000227540428aa3008e214c046c0551c59011e25a8046810b2a8409385491fd629fa034c493008d0156322868317dd011e02a8aa3153e29c424a804680ab29c453f8a9f009f0e342a68c28808f049c1c784a310a600046d989d4802b005426a8016802b127402a80151eaa061c2d0811705d613543d9804f008e02e4110404f89aa106420f8214808f135400a8f5518a602340238069009e0432034c4a5010a175a027c047009e023400a8f5509aa12c44998068808f013c2ba808d002a3d54207879b09d61024023845b012e0432023c04f09aa011a04bc1430325013e26a804f011a17fc00a8f55081e200c3cc80970b8600042c48fab035204441a080ad0326050c18a408d802a3d5420784d5011a16242ca85a11d4e12fc7048f550832000402784d50aa2170c3d8834d1d360a2c7788f8a811b135404b8461008d005600a87990b420234090842502c9023600a879909aa1ecc0c380698aa2036a00ace95002a076402ac4d5023d00560d1804f09aa1ab41fd828f094e109421383470ce6077c2588015028a1ed2027c055009e077425d404f89aa005c7aa80690896013c291822080d3015438f404f9eaa13540278e6f0b82170c14280c500d1013e19b805509aa0ce405c8f55072a031472e814308963d3c26a8089009d015626a8f4f0a46027c049809d027e3d5420c8055083e023406d413f813a135429181d51fae036a095c0e512610376421883b107e04fc09580dc827f050409f849b1081050609f8841092a20e409f8841106a07b4419413f827e04f4416413f907e16a441988410a9204fc7f58834827f21042a4882f092220e421c878f0536205209ec00300ad04de2718ebc811b406c04680698b1201a2025c1bd191213fa00ec04b145e00745098a35026d012e517813d00961e9a09ec01d142628bc09bcfeb140d00765178137003a01c42488a27140e16c43628695092627e461d84c91e9e28f209bca070922289c4f58497107e04dc2d886c50d2a3d24222413789261e9a09ac64d065504c60db8eab0b620c8c6a986c4825715b47e5883682533c945bc402d9e7e00b2093c98f024e2b540948003151504a60938ad502522dbc02b8b6a82532dc4093873315a9049e545812716de00045078b6d03fe2daa093cb6d05362dc45b080010946283c440810f1a8a247a090c329022f135404b828f0b8104563a486ce8227044c7dc88a0822714fc0a8410d80020432067c3571b5e160a028c14703c500660008a37022600645be80cf1e3500664dc805115fa006414d8bbc8033000451b8113127e26e45ac8077172e116c00c8bdf17c208f40948bb28227044c5578b9701fe05644dc8bb3177a083c08a832300561be42fc80391942302a08ac2bb00a22bf44dc8f071be501464dc8115127e2ef45ac8001146e2ecc08b8ba9087204845cb8bc100a22aba091c0e5036a31fa090c1131766045415d8f07019e17e4160851a822f2e5c0008a37022a24fc4dc8c43029612745ac8c3d114d04565d981151372000451b8f070bf21f640908642822b2abc5cb8bc1066600aa089c001146d037641d883d0a7a20fa066c9e7144e0a6c4a6408f893e0022016c08f1461000e19682fb022a000c76885a702ca0bb2001c2fb065a0d9408b814d05fe033477982590faa045c17d86b702fe3f140b5814d022a197c1968071000610b406e8505089a0f0c2d883e30d860d2c089802d040e08dc7068dd91ba2322c1b78cd682270b5c14885851bba372c0898dde80070ac417d832d022e3b5c77982590faa074400181150246156c23e41238906121c215402d86a6372c6ef8cd71b8200b46d0411785f60cb41b182b10faa0cb477382fd0bd904562ab8ef28227) (ReplayFast.packedGroup 6 0xbc2ce856d0b7e0ccc00e8fcb153500be0178311003a0c3c01f835d036200042cf80930fa617ac74a85c103a202d4061856309922a6c032806f168e007404c804b128204444de4099926231cc4d5404b887230b4025406f805602640014065803a00041ae8e95007e00646cd80c900ca01bc04cca09027e10e45f3406f81ca388449c40658256000a019caa9041e276a017c01d1ef60064000835300ca02647c28dc1014601bc126802f0066335c10d80fb014a07ac6dd8f3704a501be10381f300de13d479b8951136614bc4de40a39b82093c1238da1005e01bc66b81ef1b7501960328099854a024a032c01d1ef640247c28065049e091c017806f181101967bd80990172000400e9009169e00b40d88207058619143098065179e033204cc1d7012501960e88092803b17340a68057152e00741998113012500762e6801d0786008200ec01d1d9e17340a68064803b0264053814d0002173400480a3017e16bc36286950522047437b801c817f015c5c240a3814617340a68057152e0c3c7c240a38132029c2e6814d00ae00042d485ab0d7a18fc05184b708b2167c07b842d1a3a13242de85c1083e0e5450d80bf0d0a081c12481fd1fa103de000814d00ae026405385ab0d7a18fc05186c50d2a002407b801d80ae007434e8936814f16a405340998b9a057402b809906662a5a00ec01d11a60374086800281d302c420580e8817b2b6456b80bd1576046456d854f1e2e2b1a08ccadd02323dea05ec49f15b602f456b411982320c0c3848ad28233046424d8126823313cc00084a310c2049c47d89e3024a3a440da8c5c81e7193407440f1974a00dc4d640a1951a02844e8407f80fe2a446a28b6680ff01fc078812715b6248c0db80f3000201fc56d8a150c82083c5bb40f3864617ac5b340f1802a2d9a035c06b0bed03a603585f481c306a40d58632812b126c00380010946223c50e8595170e022c572801b092a2d92045c733000d01e603c80f280c70e3c031407980f21254010854b000e0004045809512960a6c00380210a960e3c3518514812b0084003854b01160e3c04a80e10d421a0c2518c51103d0386010838f0d250256010838f0a963e6c003408b80022834045898c80f3125407980210a96000403c8ad313ca25c41c780f080f3001c03c859501d101e601080070b2a000403c84a301c2025401081191d8d038601080070b2a01e407041198042001c2ca8079041e126c4cd40f38946000450e8021092a2d941c78db3111d03a62f48a8881c3126c44540958936000a045c29b1e8e02543298da28043001c010808b1732002425785951e862e1c2ca8001143a2b942558b65096a006c44740af80ee1d2a047c98d006e2d8a02fcb8500be266a045c00913422e3c24c803680b728744d08763171d012e34786af09f606c42c182911ebd0086003802100b6023c4d18ae700962e4462c8e210646046202dc0070042016c025808b03fe0024057856315c20a6c07080711e0103860ff8ae114a615b40a98072815f02bc19f8f6a815f07fc5708a5300e6150c74b8b8c80e701ac14d81ff0f8a18dc0ca85390b5a3c043c7820904fa0c9c06f86bd0d8e1034316865b0c3206c405785f50c56095c3e5807302e60624493408b933a02f44bd405b811e2a6c025896303fe2a5a010c0070096023c004800700422e44003805b01162234187846b152d022e792849316c5016e2cf80068043016c02b89a3041e14bc00c859d0ada32d46ad85bf00420ccc037405b85f616842358a9b0a92016a025c08f0002287c025894b1436015c5788120809700040478a1f01162794025829b129502f624c80da811700042a48a1a809700040478a1f1e02286c4a585630d5a00da003c04b173a001c24f8b20809703cc5c989a50ec615245cd4007800e02f408f4007972601ac0008a211126022c07080e900962e742d786bd0d361f442a68b491c1a05c41c68387041a172c3548b9b086e001c64b83d904ea10542b5408b80962e740008f211441012e449806b0b32000451087d11e86126c5748b8b037612545b480eb0276180c329868f025e353471a804b1d823f8c0cd82730862022a09dc0eb1859047e2518b9c81af04ec73380d708f9035606a82e31ead034e09d80d4807f228404e88ad007e21b4454800101ba0ccc069852f0233026400c403f91222284456800101ba21ec01f8887072217ec06f8fb5023e0d4c000813302b202b406981191b12367a01fc03f115a351404e403f90f622b400a889906a600fc24980090ef60e341f583fe827f282446b807712a1038e075812680d7000403540db81b600dc005813d12be038c264872d1305038e01b80c712f226140718d1c827b031c0048fe7006e036c4c040f7887a309a06dc04f0012031e06380db092600dc4cc8391089d036e06380371315031e01b85cd1d2e260c4cf80c70722124c4c6403781ee00dc2f785ac806f000401b86bd0c7e036c2a487d91479036e361834b0002036c01b8763141628f47fd89dd053604f44f740db806e2eb42a4876301b5048e0348edc81ef048c2a480370ec603da091c0010ee2007201bc771000216a401b85490055019e2bf8e2f09ed00de02f8121000200dc4f28a010b621b1c32d86bd000216a47f58567141a002425680dd1bf200aa01bc00118520e142d886bd0016))) (q (ReplayFast.packedGroup 6 0x1a24267405780e212840318008809f02f409380710ee6025c362869509fe1b1c32d82d7005a0d641ad8273033a1ee409a80e880732eec01c803f000228c4027893901ca015c57b81b300bb15f40ba814b007500e624b803880b710e46028147183500e65bb805b0071013e027800e80b7000451880ed16a600545d1805715ee26cc2be80ae80af2aa402b830f0259015e01f8aa916a600045188333005e0d9c14889b300ae00c449c40579e3a01dc3218c2b0c62052c134825106660c7a027cbbb1a8a2aa2022cbb10045010e377800e807b3b240074039807224e201dc659001d00e655480319a8a003a010c20f0109007619d8090801b000400e800d004200b4004854d0b621af40188a170ec62662018c63f17ba21f47168a0a8043007400680090042037c006801d005a00242a685ad0d7a18fc15f80e68043036c00581cf009e15342d686bd005a003c37789cf1e8e262a00ec00d0922036a006c00d003a00040108a4b13d200c479080df001e048c5324021803a1244010800914b2256464c8a5a804300e4010800d003a002424b89a7136203640444039803a125c00e800d0062000401c80dd1e42037c686809d00d2003a01cc0210b5e0024361834b00722d2c5d084371ac500e6363865b0d8a1a547a48df916a10086248801c802b0054007401d801216bc35e867f005a2de42368b54803700b4555400d803600840068057003a04a4451400d80ae00745c9801b1e4202ec01080df1dba00346c4815900ae0074555400d88b60014006803c8043015c00e8009092e2d545bc8bb90a9e026a00dc0bb003a015c519400f80360084021800e8043022c007401b8042006c037402180f2003a00dc01b0946003a00dc00f092a003c24d801b024e0234445401b801e01e4446800f000e165400d805e801f0174000800f171e016c2a68020801f017401c80db007601740038491001d00e603680070002286c01c8ae100ba26740398a530b42029c022406d8132017201cc03900bb000450f8b911346083c5a38b9900420e342a58fc2807700ec0498b91012600ec5cc802100ba268a025c38f001100ee24d803a808701e45704041805a001a01dc03b153200ec0208a630002010c01d89d28087010c01d88ed036e012c010843d01122a6c27f868f0c7e128c78e888c809701e40058a9a8087011c01dc043170a01e401d40438076010c00080791435010e025803b004201e404a80430946223201dc041009600ec0368a5500622e62036c04100da2b9c0188a4680db008403d8a5100da295a044c43d0e1501ee010804100622e445c4854b036e10f433d829b134501b62a785ad036e10f40c6404b8076010446f804b006224aa025c079124d00ee01d804b012a2e62025c03b0096319c5c4404b80760104633804a8077001c2d0833f008201c401d8ae5170e04c4494403b8042025c3628695008201b44b8899b007622da036c0210b42025c36286950d860d2c038804500da2b7a022c021012e1b1c32d86c3069601c416b8e031afe18646688ced081a110413e818f06561efc0794041800e00e46378b910082000450f8045134501760008a1f041e152c4958b47071a01dc03d40459c4200642ce856d0b7e0ccc54d404198de2e640058b8e807300740034031801600c40028c33000227a2018c2d70b5200c401c802d0082124424b8114808300b42a38444807300c416b800b0b5224ec5aa8005040e26d43f88077000228cc31b82bd0a8e190c318804504d62f841498299015a08d4120812517b62f1410f8e4700b900c60058031007224ec4da8bb90a9e0a6c00080091466043c25088a2807300c401c8001005a32d400281f308b2010201cc00b176a00b42d480d0806300c401c8636806300040058a3311a628b404480310005021e1c8808680cf03040f24065892200b202fc06700be0194441808f124202843848b62814300b45bb859f062211ac546408f824e00b45bb80011422167c78e863f0e66249408c4067805a126c5bb4065805a2ddc1818a8d067e0ac43d984831dad017e01684a316ed010e78e8691021900b6007804300ca00040338001003a003c0218065001616a402f802d005628147fa810a80bf001410385a900be18da033c00b0006049c5d0892d173e03b463c405f81663c8c0624031836e3aac01887728087017c007804280bf000400e800f001601940018ff513d23ad40188c388073081c00240258072086a00fc2b71949003e0078d4500ca007c010813d0a9e2e3a00fc065027a00845b1809b1685003e0128065027a00742d786c3008e2a041a58aa701463fec007801e804b028419f813300ca025c36286950d860d2c35e80710b3e000402f808f00b600847a2802500cd02860508065003a011c04b86c3069601c40528a81154e028c7fd40a5812e1af434d8071006e3cac4af40a392ce2a9c14d8a64814301c400080a080db10f40334065802a00742cf802100da02942d686bd014601940538f451339029e00e80150b5a07fc3ab8ae080cb005400080648147007400a806d014a028c2d640a580da000400a805a80db0054010854f0a9a2e3a032c06d13c90166038806513a6016454b40a38b3e02f43ab898c8127010c04940998a9e0082049c00b00df000450d40658c6e274a025c02113462b9c495843d0536046a017c02f1bfa) (q (ReplayFast.packedGroup 6 0x440058003002a001c008800b01d600840dd80051702006c00484ff0d32196c30c89988007001451e800f002a000c002801b001213fc34c865b003e18644a9400f80220014092800b0e42277406f81b10085002e00780010022002c0028a17002a0014005800312a6007c14d8d4d1d86194a007c001000a28f4005c01100163c6c010400b8022001400582bf0c8a1a545c08015024e3b0400d80088017015415f4005803600ec002801300460074005858d0446009c247400b8046003a002c5910b1e001401380230efa009424740058b2211fc00280a5002e0e92002c77d0026008c18b800500150076069801c804b035c00e40179ab611fc00b400d915600440068888803b009400e400581c20012005c00b176d00962cc8004804716540024021801602f200fc00b13dd00762da80048037127c00240198946001200ac49b0009004e6338004801f022c2c9400d80960202005cc6f0009001e0718002800b001c0268001009e0014019808700220102003c00b001a001c037807b0032004c00e805e801b0034034800d000e0aec00c8011006a005402c801b0afa022c04e800f00b61b9a00ac03500c631a402b400d800e006400a8011001a01e4049806d00d606dc02e400d800e006400a801f0106021421c80370536167c013800c803f005400ec01100fe03b415d857d0076052c3f380770071006600f80070042006400e82bb012e0012010c01f000e0044033806900ae00141078742803f001c00882bb011e0c3c096801b808e015a003c0010036001c00ec0270f25006e00d8072802312542488005092600740568001002200aa00ec491092a00742498074803b124c61384910899004e00a805e802300440378005041e012400580910026348c3f88bf8802701bc044807b00ee02445eb805117c10046008807b00ca02240378049022200fc187812d00bd00460058048801b16f42e085630646033a005c023001a004c00580050132026c05980530076007c0458025176232840538011005a003c05185570aa2147c04f87a1015e0c7c6aa8ee5045a01d40148db11b86369412a8dbc801b0074285800d0e36022c221400d866a026c006401d8002001404c80310023006402f8e21000d002e00e8001000a002c010808d005601c401780df002100be2cb801900ce001a010c00b008a001404c809b1a8e037c01040118136351a005c001007a00fc0118005013212dc00881c303a200bc03080190016011400380eb0041004601e8011013600046da4045800a00c403e403d839a011200fc2ab0136003400f803d0641008e04d800d003e02ac18e8321003a0a242ab81070152029c37980a1012a1d9c194802301f236d2055c09b003e00342c882ab0572003c05380250142155c011831f1762174c0ea81cf06521e14058401d81360074055809b001a007c33e8d46813300c403440538b1a163c02980a6801b026400680a68167026c00e80a7003e02ac00681388163042478440af86420c7c0d78e8e8153026c054405b80b601dc0344097800e01a4077805e808f001c0768034801701c4710800a805b169c023401b80360054003401b80060d4c016802b0536023404b84390036304c1d48bde801310f400440ad8a960022007c4c1001d02a6261800e814f131400740a5898e003a051c3f3001d0286269800e813f139c007409d89a2003a04dc159001d0266233800e812b11a4007408b88c2003a033c56d0b3a21e200dc0fd0002006c04b8073036e02dc0338dab197d00e6046808b012a0afc31f8df701110016002803880670014019407f800a01fa04bc005027d00fe002803e812b001408b4019800a006203ec00500f9024e00280ca80eb001403a4029800a00a2048c0050c4d023e0028fb4811b0014504408b800a2b42044c00516b50216002891a81070014498407b800a250203cc005117d01ce00289ec80e3001450a406f800a26f2036c005135501ae002897680d300144e04065800a2eaa031c0051601017e0028bc280b700145af4059800a2eba02bc0051705013e0028a84809b00144b54049800a2aca020c005152100de0028902806b00144a2402d800a254200dc00511ad002e0028b7e800f28fc002c007000a00dc04b86bd0c7e081c00d80010016003c15e86610b4228ca013c4e5001d007622d800e801b0fd40074007800e00c400d8041001a001c2d084590152125c2488009089a00b427286590ef6005c02683a51e9a00d41e682e50b360352003c01d000e006c02080270019011e15885928083124c00d4037806e006a016c00100b1006e016800b00362de200ec00b1555006e789804701d600b4027800b01be012400e80410dde006a027c00b114501260168100808f00b40058104807b041c379403789260032005c047006e002c01e81ff00ca2ad201ec047006e019401e4047801625b403280da807b002c04140278562048c07a81030b4e009a005c0db007a002a022c049001e056407f801f0089007624b801d001600b40008a33003a00b40058fa6803b011c00e800d039e031c24b802d039606c422980f11772016c5aa40478396027c259800e803b013c023801d026e003a00ec1cb003a011e0e78046809f06c40e78497039a013c04b86c70cb61b1434a8071005a13fc3b9840b00ae1fbc57c835b06b202c4139819d00d6) (ReplayFast.packedGroup 0 0x6400080051146006c00640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22436 : (runProg 6 (evenMask 217) (s22436,get4 s22436 0) p22436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22436 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4734 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5365 u45 45) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6319 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3430⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z4861,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1161 71),(R (R (R Z5536 u29 29) u102 102) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6839 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3710⟩,⟨⟨Z483,(R Z4988 u120 120),Z483,Z483⟩,⟨(R u84 Z1428 84),(R Z5652 u63 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2485 108),Z7123,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4083⟩,⟨⟨Z683,(R (R Z5258 u86 86) u102 102),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R Z5787 u63 63) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7450 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4467 u63 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4777 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R Z5396 u45 45) u63 63),Z935,Z935⟩,⟨(R u71 Z2016 71),(R u61 Z6611 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3498⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4892 u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5569 u29 29) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6867 u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3782⟩,⟨⟨(R u107 Z535 107),(R Z5015 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5686 u45 45) u63 63),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2620,Z7203,Z2620,Z2620⟩,(R Z4247 u86 86)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5289 u45 45) u86 86) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1762 u114 114),(R (R Z5840 u114 114) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u121 Z3057 121),(R (R Z7529 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4531 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z5431,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2049,Z6737,Z2049,Z2049⟩,Z3566⟩,⟨⟨(R u71 Z368 71),(R (R Z4936 u63 63) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5593,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6957 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3861⟩,⟨⟨(R u108 Z587 108),(R Z5054 u120 120),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1594,(R Z5715 u102 102),Z1594,Z1594⟩,⟨Z2669,Z7273,Z2669,Z2669⟩,Z4295⟩,⟨⟨Z780,(R (R Z5312 u63 63) u86 86),Z780,Z780⟩,⟨Z1814,(R Z5868 u63 63),Z1814,Z1814⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7695 u28 28) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4622 u45 45)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4828,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,(R Z5511 u29 29),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6777 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3642⟩,⟨⟨Z443,Z4961,Z443,Z443⟩,⟨Z1368,(R (R Z5626 u45 45) u114 114),Z1368,Z1368⟩,⟨Z2437,(R Z7043 u28 28),Z2437,Z2437⟩,(R Z4006 u102 102)⟩,⟨⟨(R Z646 u69 69),(R (R Z5225 u29 29) u86 86),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1649,(R Z5761 u45 45),Z1649,Z1649⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7381 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z806,(R Z5341 u102 102),Z806,Z806⟩,⟨(R u108 Z1853 108),(R u61 (R Z6063 u28 28) 61),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3352,Z7769,Z3352,Z3352⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R Z5371 u102 102),Z869,Z869⟩,⟨(R u7 Z1984 7),(R u61 (R Z6363 u28 28) 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3441⟩,⟨⟨(R u7 Z316 7),(R Z4867 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R Z5543 u29 29) u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3754⟩,⟨⟨Z487,Z4992,Z487,Z487⟩,⟨Z1433,(R Z5658 u102 102),Z1433,Z1433⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7150 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4119 u63 63)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5265 u86 86) u102 102) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1718,(R Z5821 u45 45),Z1718,Z1718⟩,⟨(R u121 Z2956 121),Z7463,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4481 u45 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4782 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5401,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),Z6713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),(R Z4901 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R (R Z5575 u29 29) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2281 108),Z6894,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3821⟩,⟨⟨Z548,(R (R Z5033 u45 45) u120 120),Z548,Z548⟩,⟨(R Z1574 u29 29),(R Z5692 u63 63),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2637 u49 49) u59 59),Z7233,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩,Z4263⟩,⟨⟨(R u71 Z745 71),(R (R Z5295 u86 86) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5845,Z1788,Z1788⟩,⟨Z3071,Z7547,Z3071,Z3071⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4812 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5436,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2061,Z6743,Z2061,Z2061⟩,Z3572⟩,⟨⟨(R u1 Z392 1),Z4940,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z5600 u45 45) u102 102),Z1322,Z1322⟩,⟨Z2401,Z6975,Z2401,Z2401⟩,Z3866⟩,⟨⟨Z593,(R Z5198 u86 86),Z593,Z593⟩,⟨Z1601,(R (R (R Z5731 u45 45) u63 63) u102 102),Z1601,Z1601⟩,⟨Z2677,(R Z7290 u116 116),Z2677,Z2677⟩,(R Z4310 u63 63)⟩,⟨⟨Z794,(R Z5326 u63 63),Z794,Z794⟩,⟨Z1822,(R u61 Z5971 61),Z1822,Z1822⟩,⟨Z3319,(R Z7716 u116 116),Z3319,Z3319⟩,(R Z4630 u45 45)⟩⟩,⟨⟨⟨Z189,Z4833,Z189,Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5520 u29 29) u63 63),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6785,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3649⟩,⟨⟨Z454,(R (R Z4968 u29 29) u102 102),Z454,Z454⟩,⟨Z1388,(R (R Z5631 u45 45) u63 63),Z1388,Z1388⟩,⟨Z2441,Z7061,Z2441,Z2441⟩,Z4022⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5232 u29 29) u86 86) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1657 u128 128),(R (R Z5767 u45 45) u63 63),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7404,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩,(R (R Z4409 u29 29) u120 120)⟩,⟨⟨Z810,(R Z5346 u114 114),Z810,Z810⟩,⟨(R Z1867 u116 116),(R (R u61 Z6095 61) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3359,(R Z7780 u116 116),Z3359,Z3359⟩,(R (R Z4681 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z5376 u114 114),Z883,Z883⟩,⟨(R u7 Z1993 7),(R u61 (R Z6495 u28 28) 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3454⟩,⟨⟨(R u71 Z321 71),(R Z4881 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5549 u29 29),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6849,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3760⟩,⟨⟨Z492,(R Z4999 u120 120),Z492,Z492⟩,⟨(R u84 Z1438 84),(R Z5669 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7165 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4206 u86 86)⟩,⟨⟨(R u7 Z714 7),(R (R Z5271 u86 86) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5826 u45 45) u114 114),Z1729,Z1729⟩,⟨(R u121 Z2963 121),(R Z7472 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z5406 u114 114),Z969,Z969⟩,⟨Z2035,Z6719,Z2035,Z2035⟩,Z3531⟩,⟨⟨(R u7 Z344 7),(R Z4925 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5580 u29 29) u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2286 108),Z6910,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3828⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5040,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1582,(R (R Z5697 u63 63) u114 114),Z1582,Z1582⟩,⟨(R Z2660 u116 116),(R Z7250 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4274⟩,⟨⟨Z758,(R (R (R Z5300 u86 86) u114 114) u120 120),Z758,Z758⟩,⟨(R u107 Z1793 107),(R (R Z5854 u114 114) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7607,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4818 u29 29) u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5481 u45 45),Z1023,Z1023⟩,⟨(R (R Z2079 u102 102) u120 120),Z6751,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3613⟩,⟨⟨(R u65 Z421 65),Z4945,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),(R Z5606 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2428 107),Z6981,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3895⟩,⟨⟨Z628,(R Z5206 u86 86),Z628,Z628⟩,⟨Z1605,(R (R (R Z5740 u102 102) u114 114) u120 120),Z1605,Z1605⟩,⟨(R u118 (R u117 Z2748 117) 118),Z7308,(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩,Z4342⟩,⟨⟨Z798,(R Z5330 u29 29),Z798,Z798⟩,⟨Z1830,(R u61 Z6011 61),Z1830,Z1830⟩,⟨Z3325,(R (R Z7746 u28 28) u116 116),Z3325,Z3325⟩,(R (R Z4645 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4841 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5525 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R Z6791 u116 116),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,Z3672⟩,⟨⟨Z469,(R (R Z4973 u29 29) u114 114),Z469,Z469⟩,⟨Z1392,(R Z5637 u63 63),Z1392,Z1392⟩,⟨Z2451,Z7075,Z2451,Z2451⟩,(R Z4038 u120 120)⟩,⟨⟨Z657,(R (R Z5239 u45 45) u86 86),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5773 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2864 117),Z7415,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4422⟩,⟨⟨(R u1 Z823 1),(R Z5352 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1909 117),(R u61 (R Z6195 u28 28) 61),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3385,(R Z7801 u116 116),Z3385,Z3385⟩,(R (R Z4691 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4771 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R Z5390 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),(R u61 (R Z6547 u28 28) 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3471⟩,⟨⟨(R u71 Z329 71),Z4887,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,(R (R (R Z5563 u29 29) u45 45) u120 120),Z1196,Z1196⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6860,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3764⟩,⟨⟨(R Z515 u43 43),(R (R Z5006 u102 102) u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1487,(R (R Z5681 u45 45) u114 114),Z1487,Z1487⟩,⟨(R (R Z2584 u49 49) u58 58),(R Z7192 u28 28),(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,(R (R Z4223 u45 45) u86 86)⟩,⟨⟨(R u7 Z722 7),(R (R Z5276 u63 63) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R (R Z5835 u45 45) u120 120),Z1753,Z1753⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7509,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4503 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z5411 u63 63),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,Z6731,Z2044,Z2044⟩,Z3546⟩,⟨⟨(R u71 Z364 71),(R Z4930 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5587 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3854⟩,⟨⟨(R u108 Z579 108),(R Z5045 u114 114),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1589,(R (R Z5706 u63 63) u120 120),Z1589,Z1589⟩,⟨(R Z2664 u116 116),(R Z7256 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4286⟩,⟨⟨Z776,(R Z5305 u86 86),Z776,Z776⟩,⟨(R u107 Z1799 107),(R (R (R Z5861 u63 63) u114 114) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z3256,(R Z7641 u116 116),Z3256,Z3256⟩,(R Z4585 u63 63)⟩⟩,⟨⟨⟨Z163,(R Z4824 u29 29),Z163,Z163⟩,⟨(R u117 Z1064 117),(R Z5488 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6759,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3618⟩,⟨⟨(R u65 Z430 65),(R Z4951 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5614 u120 120),Z1358,Z1358⟩,⟨(R u107 Z2432 107),(R Z7014 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3986⟩,⟨⟨Z635,(R (R Z5216 u86 86) u114 114),Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5745 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2757 117),(R (R Z7360 u28 28) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4362⟩,⟨⟨Z802,(R (R Z5337 u29 29) u120 120),Z802,Z802⟩,⟨(R Z1839 u44 44),(R u61 Z6047 61),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3335,(R (R Z7757 u28 28) u116 116),Z3335,Z3335⟩,(R Z4651 u114 114)⟩⟩,⟨⟨⟨Z268,(R (R Z4856 u102 102) u120 120),Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5531 u29 29) u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6811,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3679⟩,⟨⟨Z477,Z4979,Z477,Z477⟩,⟨Z1423,(R (R Z5642 u63 63) u114 114),Z1423,Z1423⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7084,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z4058⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5247 u86 86) u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5778 u63 63) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2869,(R Z7424 u28 28),Z2869,Z2869⟩,(R Z4447 u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5360 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R u61 Z6295 61),Z1925,Z1925⟩,⟨Z3422,Z7824,Z3422,Z3422⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5366 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z6323 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3433⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z4862 u114 114),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1163 71),(R (R (R Z5539 u29 29) u102 102) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3713⟩,⟨⟨Z484,Z4989,Z484,Z484⟩,⟨(R u84 Z1429 84),(R Z5653 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2487 108),(R Z7128 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4102⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5260 u45 45) u86 86) u102 102),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1706,(R Z5788 u63 63),Z1706,Z1706⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4778 u86 86) u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z938 u20 20),(R Z5397 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),(R (R u61 Z6623 61) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3500⟩,⟨⟨(R u7 Z335 7),(R (R Z4893 u63 63) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5570 u29 29),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6875,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3783⟩,⟨⟨Z540,Z5019,Z540,Z540⟩,⟨Z1553,(R Z5687 u114 114),Z1553,Z1553⟩,⟨Z2623,Z7204,Z2623,Z2623⟩,(R (R Z4249 u63 63) u86 86)⟩,⟨⟨(R u71 Z739 71),(R (R Z5290 u45 45) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5841 u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7539,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4798 u63 63),Z87,Z87⟩,⟨(R u84 Z1013 84),(R Z5432 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2050,(R Z6738 u28 28),Z2050,Z2050⟩,Z3568⟩,⟨⟨(R u71 Z369 71),Z4937,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5595 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6959,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3862⟩,⟨⟨(R u108 Z588 108),(R (R Z5055 u63 63) u120 120),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1595,(R (R (R Z5726 u45 45) u102 102) u114 114),Z1595,Z1595⟩,⟨Z2671,Z7275,Z2671,Z2671⟩,(R Z4303 u120 120)⟩,⟨⟨Z787,Z5314,Z787,Z787⟩,⟨Z1818,(R (R Z5872 u63 63) u120 120),Z1818,Z1818⟩,⟨(R (R Z3261 u125 125) u128 128),Z7707,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4623 u45 45)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4830 u45 45),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,(R (R Z5513 u29 29) u45 45),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3644⟩,⟨⟨Z446,(R Z4963 u120 120),Z446,Z446⟩,⟨Z1370,(R Z5627 u45 45),Z1370,Z1370⟩,⟨(R u107 Z2438 107),Z7048,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4010⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5227 u29 29) u45 45) u86 86),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5762 u45 45) u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2825,Z7383,Z2825,Z2825⟩,(R (R Z4399 u29 29) u114 114)⟩,⟨⟨Z807,Z5342,Z807,Z807⟩,⟨(R u108 Z1855 108),(R u61 Z6071 61),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3353,Z7771,Z3353,Z3353⟩,(R Z4670 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4741,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z871,(R (R Z5372 u63 63) u102 102),Z871,Z871⟩,⟨(R u7 Z1986 7),(R u61 Z6371 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3443⟩,⟨⟨(R u7 Z317 7),(R Z4876 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5544 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3756⟩,⟨⟨Z488,Z4995,Z488,Z488⟩,⟨(R u84 Z1434 84),(R Z5661 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7153,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4191 u86 86)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5267 u63 63) u86 86) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5822 u45 45) u63 63),Z1723,Z1723⟩,⟨(R u121 Z2957 121),Z7465,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4783 u63 63) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5402 u63 63),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2024,Z6715,Z2024,Z2024⟩,Z3524⟩,⟨⟨(R u7 Z341 7),(R (R Z4902 u63 63) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5576 u29 29) u63 63) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2282 108),Z6903,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3823⟩,⟨⟨Z551,(R Z5034 u45 45),Z551,Z551⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5693 u114 114),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2651,Z7243,Z2651,Z2651⟩,Z4266⟩,⟨⟨(R u71 Z746 71),(R Z5296 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u43 43),(R Z5850 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),Z7549,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4813 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5437 u114 114),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2074,Z6745,Z2074,Z2074⟩,Z3579⟩,⟨⟨(R u1 Z398 1),(R Z4941 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R Z5601 u102 102),Z1328,Z1328⟩,⟨(R (R Z2423 u43 43) u45 45),Z6976,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3868⟩,⟨⟨Z599,(R (R Z5200 u45 45) u86 86),Z599,Z599⟩,⟨Z1602,(R (R Z5732 u102 102) u114 114),Z1602,Z1602⟩,⟨Z2678,Z7299,Z2678,Z2678⟩,(R Z4311 u63 63)⟩,⟨⟨Z795,(R Z5327 u29 29),Z795,Z795⟩,⟨Z1824,(R u61 Z5987 61),Z1824,Z1824⟩,⟨Z3321,(R (R Z7739 u28 28) u116 116),Z3321,Z3321⟩,(R Z4631 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4835 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5521 u29 29) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z6786,Z2136,Z2136⟩,Z3651⟩,⟨⟨Z456,(R Z4969 u29 29),Z456,Z456⟩,⟨Z1389,(R Z5632 u114 114),Z1389,Z1389⟩,⟨Z2443,Z7069,Z2443,Z2443⟩,(R Z4026 u114 114)⟩,⟨⟨Z652,(R (R Z5233 u29 29) u86 86),Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5768 u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7406,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R (R Z4411 u29 29) u120 120)⟩,⟨⟨Z811,(R Z5349 u120 120),Z811,Z811⟩,⟨Z1871,(R u61 Z6111 61),Z1871,Z1871⟩,⟨Z3373,(R Z7789 u116 116),Z3373,Z3373⟩,(R (R Z4682 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4750 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z5379 u120 120),Z884,Z884⟩,⟨(R u7 Z1995 7),(R u61 Z6515 61),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R (R Z4882 u45 45) u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,(R (R Z5550 u29 29) u63 63),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6854 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3761⟩,⟨⟨Z496,Z5000,Z496,Z496⟩,⟨(R u84 Z1440 84),Z5670,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7170 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z5272 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1731,(R (R (R Z5827 u45 45) u63 63) u114 114),Z1731,Z1731⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7481 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4491 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4788 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R (R Z5407 u63 63) u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2038,Z6720,Z2038,Z2038⟩,Z3533⟩,⟨⟨(R u71 Z361 71),(R (R Z4926 u86 86) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5584 u29 29) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2287 108),Z6912,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3829⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5041 u63 63),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1583,(R Z5699 u120 120),Z1583,Z1583⟩,⟨(R Z2661 u116 116),(R Z7252 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4275⟩,⟨⟨Z770,(R (R Z5301 u86 86) u114 114),Z770,Z770⟩,⟨Z1794,(R Z5855 u114 114),Z1794,Z1794⟩,⟨(R u108 Z3107 108),Z7613,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4819 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5482 u45 45) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6753,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3615⟩,⟨⟨(R u65 Z422 65),(R Z4946 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5609 u45 45),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2429,(R Z6982 u28 28),Z2429,Z2429⟩,Z3899⟩,⟨⟨Z629,(R (R Z5207 u63 63) u86 86),Z629,Z629⟩,⟨Z1606,(R (R Z5741 u102 102) u114 114),Z1606,Z1606⟩,⟨(R u118 (R u117 Z2749 117) 118),Z7326,(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩,(R Z4346 u114 114)⟩,⟨⟨Z799,(R (R Z5332 u29 29) u45 45),Z799,Z799⟩,⟨Z1831,(R (R u61 Z6023 61) u116 116),Z1831,Z1831⟩,⟨Z3326,(R Z7749 u28 28),Z3326,Z3326⟩,(R (R Z4646 u45 45) u63 63)⟩⟩,⟨⟨⟨Z247,(R Z4848 u63 63),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5526 u29 29) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6794,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3674⟩,⟨⟨Z472,(R (R Z4976 u29 29) u120 120),Z472,Z472⟩,⟨Z1393,(R Z5638 u114 114),Z1393,Z1393⟩,⟨Z2454,Z7077,Z2454,Z2454⟩,Z4042⟩,⟨⟨Z663,(R (R Z5241 u86 86) u114 114),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5774 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2865 117),Z7416,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z4430⟩,⟨⟨(R u65 Z840 65),Z5353,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),(R u61 Z6215 61),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3386,Z7809,Z3386,Z3386⟩,(R Z4697 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4773 u86 86) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z5391 u45 45) u114 114),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u71 Z2010 71),(R u61 (R Z6551 u28 28) 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3472⟩,⟨⟨(R u71 Z330 71),(R Z4888 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R (R Z5564 u29 29) u45 45),Z1197,Z1197⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6861 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3776⟩,⟨⟨(R Z519 u43 43),(R Z5010 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5682 u45 45),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7195,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4227 u86 86)⟩,⟨⟨(R u7 Z723 7),(R (R Z5285 u45 45) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R (R Z5836 u45 45) u63 63) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u121 Z3048 121),(R Z7510 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4793 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R Z5415 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2046,Z6732,Z2046,Z2046⟩,Z3550⟩,⟨⟨(R u71 Z365 71),(R (R Z4931 u86 86) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5588,Z1288,Z1288⟩,⟨Z2336,Z6938,Z2336,Z2336⟩,Z3858⟩,⟨⟨(R u108 Z582 108),(R (R Z5046 u63 63) u114 114),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1590,(R Z5707 u63 63),Z1590,Z1590⟩,⟨Z2665,Z7265,Z2665,Z2665⟩,Z4287⟩,⟨⟨Z777,(R (R Z5306 u63 63) u86 86),Z777,Z777⟩,⟨(R u107 Z1802 107),(R (R Z5862 u63 63) u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z3257,(R (R Z7650 u28 28) u116 116),Z3257,Z3257⟩,(R Z4586 u63 63)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4825 u29 29) u63 63),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1067 117),(R (R Z5496 u114 114) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2115 121),(R Z6762 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3619⟩,⟨⟨(R u65 Z431 65),Z4953,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5615,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2433 107),Z7017,(R u107 Z2433 107),(R u107 Z2433 107)⟩,(R Z3994 u29 29)⟩,⟨⟨Z637,(R (R Z5221 u63 63) u86 86),Z637,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5750 u102 102) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2758 117),Z7370,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4374 u29 29)⟩,⟨⟨Z803,(R Z5338 u29 29),Z803,Z803⟩,⟨(R Z1844 u44 44),(R u61 Z6051 61),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3337,(R (R Z7761 u28 28) u116 116),Z3337,Z3337⟩,Z4654⟩⟩,⟨⟨⟨Z284,(R Z4857 u102 102),Z284,Z284⟩,⟨(R u7 Z1148 7),(R (R Z5532 u29 29) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6818,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3689⟩,⟨⟨Z478,Z4981,Z478,Z478⟩,⟨(R u84 Z1425 84),(R Z5644 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7093 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z4062⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5250 u45 45) u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5780 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u120 120),(R Z7445 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4450⟩,⟨⟨(R u65 Z849 65),Z5361,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R u61 Z6299 61),Z1931,Z1931⟩,⟨Z3425,(R Z7825 u116 116),Z3425,Z3425⟩,(R Z4707 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4737 u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5367 u102 102) u114 114),Z859,Z859⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6331 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3437⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z4865 u120 120),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R u71 Z1165 71),(R (R Z5540 u29 29) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3715⟩,⟨⟨Z485,(R Z4990 u63 63),Z485,Z485⟩,⟨(R u84 Z1431 84),(R (R Z5655 u45 45) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2489,(R Z7134 u28 28),Z2489,Z2489⟩,(R Z4111 u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5261 u86 86) u102 102),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1712,(R (R Z5817 u45 45) u114 114),Z1712,Z1712⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7452 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4779 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5398,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),(R (R u61 Z6667 61) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3505⟩,⟨⟨(R u7 Z337 7),(R Z4895 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R (R Z5572 u29 29) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2279 108),(R Z6876 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3784⟩,⟨⟨Z546,(R Z5020 u63 63),Z546,Z546⟩,⟨Z1558,Z5688,Z1558,Z1558⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩,(R (R Z4251 u63 63) u86 86)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5291 u45 45) u63 63) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5842 u63 63) u114 114),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u121 Z3059 121),Z7541,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4558 u45 45)⟩⟩,⟨⟨⟨Z88,Z4800,Z88,Z88⟩,⟨(R u84 Z1017 84),Z5433,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2053,Z6739,Z2053,Z2053⟩,Z3569⟩,⟨⟨(R u71 Z370 71),(R Z4938 u29 29),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1316,Z5596,Z1316,Z1316⟩,⟨(R (R Z2346 u110 110) u125 125),Z6971,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3863⟩,⟨⟨(R u108 Z590 108),(R Z5056 u63 63),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1598,(R (R (R Z5729 u45 45) u102 102) u120 120),Z1598,Z1598⟩,⟨Z2672,(R Z7276 u116 116),Z2672,Z2672⟩,Z4306⟩,⟨⟨Z788,Z5320,Z788,Z788⟩,⟨Z1819,(R u61 Z5955 61),Z1819,Z1819⟩,⟨(R Z3263 u125 125),(R Z7710 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R Z4625 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4831,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R (R Z5515 u29 29) u114 114),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3645⟩,⟨⟨Z452,(R Z4965 u63 63),Z452,Z452⟩,⟨Z1373,(R (R Z5629 u45 45) u120 120),Z1373,Z1373⟩,⟨(R u107 Z2439 107),(R Z7051 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z4011⟩,⟨⟨(R Z649 u69 69),(R (R Z5228 u29 29) u86 86),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5765 u45 45) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2831,Z7387,Z2831,Z2831⟩,(R Z4402 u29 29)⟩,⟨⟨Z808,(R Z5344 u45 45),Z808,Z808⟩,⟨(R u108 Z1859 108),(R u61 Z6079 61),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3355,(R Z7774 u116 116),Z3355,Z3355⟩,(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4745 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z873,(R Z5374 u45 45),Z873,Z873⟩,⟨(R u7 Z1987 7),(R u61 Z6379 61),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446⟩,⟨⟨(R u71 Z319 71),(R (R Z4877 u45 45) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5545 u29 29) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),(R Z6847 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3757⟩,⟨⟨Z489,(R Z4996 u114 114),Z489,Z489⟩,⟨(R u84 Z1435 84),(R (R Z5662 u63 63) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z7155,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4199 u29 29) u86 86)⟩,⟨⟨(R u7 Z710 7),(R (R Z5269 u45 45) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R (R Z5823 u45 45) u114 114),Z1724,Z1724⟩,⟨(R u121 Z2961 121),(R Z7466 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4483 u45 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4785 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z5403 u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z6716,Z2030,Z2030⟩,Z3528⟩,⟨⟨(R u7 Z342 7),(R Z4903 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R (R Z5578 u29 29) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2283 108),Z6905,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3825⟩,⟨⟨Z557,(R Z5036 u114 114),Z557,Z557⟩,⟨Z1580,(R (R Z5695 u114 114) u120 120),Z1580,Z1580⟩,⟨Z2655,(R Z7248 u28 28),Z2655,Z2655⟩,Z4267⟩,⟨⟨(R u71 Z748 71),(R (R Z5297 u63 63) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R (R Z5851 u63 63) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7592 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4815 u29 29) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5468,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6746 u116 116),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3611⟩,⟨⟨(R u65 Z415 65),Z4942,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5602 u102 102) u114 114),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6977,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3875⟩,⟨⟨(R Z621 u45 45),(R Z5201 u86 86),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1603,(R Z5736 u102 102),Z1603,Z1603⟩,⟨Z2680,Z7300,Z2680,Z2680⟩,Z4318⟩,⟨⟨Z796,(R Z5328 u29 29),Z796,Z796⟩,⟨Z1825,(R u61 (R Z5991 u28 28) 61),Z1825,Z1825⟩,⟨Z3322,(R Z7741 u28 28),Z3322,Z3322⟩,(R (R Z4639 u45 45) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4836,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5522 u29 29),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6788,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3656⟩,⟨⟨Z459,(R (R Z4971 u29 29) u45 45),Z459,Z459⟩,⟨Z1390,(R Z5635 u120 120),Z1390,Z1390⟩,⟨(R u107 Z2444 107),(R Z7072 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,(R Z4027 u114 114)⟩,⟨⟨Z653,(R (R (R Z5234 u29 29) u63 63) u86 86),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5771 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2862 117),(R Z7409 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4414 u29 29)⟩,⟨⟨(R u1 Z814 1),Z5350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u45 45),(R u61 (R Z6131 u28 28) 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3382,Z7798,Z3382,Z3382⟩,(R (R Z4683 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4768 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z5380,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1996 7),(R (R u61 Z6527 61) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3458⟩,⟨⟨(R u71 Z327 71),(R Z4883 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1186,(R (R Z5559 u29 29) u45 45),Z1186,Z1186⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6856,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3762⟩,⟨⟨Z499,(R Z5001 u63 63),Z499,Z499⟩,⟨Z1443,(R Z5671 u63 63),Z1443,Z1443⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z7181,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,(R Z4213 u86 86)⟩,⟨⟨(R u7 Z719 7),(R (R Z5274 u86 86) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5829 u45 45) u120 120),Z1735,Z1735⟩,⟨(R u121 Z3045 121),(R Z7502 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R Z5409 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2041,Z6724,Z2041,Z2041⟩,Z3534⟩,⟨⟨(R u71 Z362 71),(R Z4927 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5585 u29 29) u63 63) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2288 108),Z6924,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3830⟩,⟨⟨Z573,(R Z5042 u114 114),Z573,Z573⟩,⟨Z1586,Z5700,Z1586,Z1586⟩,⟨(R Z2662 u116 116),(R Z7254 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4282 u45 45)⟩,⟨⟨Z771,(R (R (R Z5302 u63 63) u86 86) u114 114),Z771,Z771⟩,⟨(R u107 Z1796 107),(R (R Z5856 u63 63) u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7616 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4820 u29 29) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R (R Z5485 u45 45) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2081 u120 120),(R Z6754 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3616⟩,⟨⟨(R u65 Z424 65),(R Z4949 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5610,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2430,(R Z6990 u116 116),Z2430,Z2430⟩,Z3935⟩,⟨⟨Z631,(R Z5212 u86 86),Z631,Z631⟩,⟨Z1614,(R (R (R Z5742 u63 63) u102 102) u114 114),Z1614,Z1614⟩,⟨(R u118 (R u117 Z2752 117) 118),Z7337,(R u118 (R u117 Z2752 117) 118),(R u118 (R u117 Z2752 117) 118)⟩,Z4350⟩,⟨⟨Z800,(R Z5333 u29 29),Z800,Z800⟩,⟨Z1834,(R u61 Z6031 61),Z1834,Z1834⟩,⟨Z3327,(R Z7751 u28 28),Z3327,Z3327⟩,(R (R Z4647 u45 45) u63 63)⟩⟩,⟨⟨⟨Z262,(R (R Z4851 u45 45) u102 102),Z262,Z262⟩,⟨(R u7 Z1139 7),(R (R Z5529 u29 29) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6795,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3675⟩,⟨⟨Z473,(R Z4977 u29 29),Z473,Z473⟩,⟨Z1421,(R (R Z5640 u114 114) u120 120),Z1421,Z1421⟩,⟨Z2463,Z7079,Z2463,Z2463⟩,(R Z4046 u63 63)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5244 u86 86) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z5776 u114 114) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2866 117),Z7418,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4438 u45 45)⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R u61 Z6247 61),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3388,(R Z7810 u116 116),Z3388,Z3388⟩,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4774 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5394 u45 45) u120 120),Z917,Z917⟩,⟨(R u71 Z2012 71),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3488⟩,⟨⟨(R u71 Z331 71),(R Z4889 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,(R (R (R Z5565 u29 29) u45 45) u63 63),Z1198,Z1198⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6864,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3778⟩,⟨⟨(R u107 Z529 107),(R Z5013 u45 45),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5684 u45 45) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7199,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R Z4235 u86 86)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5286 u45 45) u86 86) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),(R (R Z5837 u45 45) u63 63),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z3055 121),(R Z7520 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4510 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z5416 u63 63) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,Z3563⟩,⟨⟨(R u71 Z366 71),(R Z4932 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5590 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6939,Z2339,Z2339⟩,Z3859⟩,⟨⟨Z583,(R Z5048 u120 120),Z583,Z583⟩,⟨Z1591,(R (R Z5709 u45 45) u102 102),Z1591,Z1591⟩,⟨Z2667,Z7267,Z2667,Z2667⟩,(R Z4291 u114 114)⟩,⟨⟨Z778,(R (R Z5310 u86 86) u120 120),Z778,Z778⟩,⟨(R u107 Z1805 107),(R Z5866 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7662,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4587 u63 63)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4826,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1070 u69 69) u86 86),(R Z5509 u29 29),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u121 Z2117 121),Z6764,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3620⟩,⟨⟨Z436,Z4956,Z436,Z436⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5616 u63 63),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2434 107),(R Z7020 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3998⟩,⟨⟨Z641,(R (R Z5223 u29 29) u86 86),Z641,Z641⟩,⟨Z1638,(R (R (R Z5751 u63 63) u102 102) u120 120),Z1638,Z1638⟩,⟨(R u117 Z2761 117),(R Z7375 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4383 u29 29)⟩,⟨⟨Z804,(R (R Z5339 u29 29) u63 63),Z804,Z804⟩,⟨(R u108 Z1846 108),(R u61 Z6055 61),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3339,(R (R Z7766 u28 28) u116 116),Z3339,Z3339⟩,Z4655⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z4858 u63 63) u102 102),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u7 Z1149 7),(R (R (R Z5534 u29 29) u45 45) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6819 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3696⟩,⟨⟨Z480,(R Z4983 u45 45),Z480,Z480⟩,⟨Z1426,Z5645,Z1426,Z1426⟩,⟨(R (R Z2479 u44 44) u64 64),Z7111,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z4074⟩,⟨⟨Z679,(R Z5256 u86 86),Z679,Z679⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2888,(R Z7446 u28 28),Z2888,Z2888⟩,Z4451⟩,⟨⟨(R u65 Z851 65),(R Z5362 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R u61 Z6307 61),Z1937,Z1937⟩,⟨Z3427,(R Z7830 u116 116),Z3427,Z3427⟩,(R Z4722 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4738,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5370 u102 102) u120 120),Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R u61 Z6343 61) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3439⟩,⟨⟨(R u7 Z306 7),Z4866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5541 u29 29) u63 63) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3753⟩,⟨⟨Z486,(R Z4991 u102 102),Z486,Z486⟩,⟨Z1432,(R (R Z5657 u102 102) u114 114),Z1432,Z1432⟩,⟨(R u108 Z2498 108),Z7145,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z4114⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5262 u86 86) u102 102) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1715,(R (R Z5820 u45 45) u120 120),Z1715,Z1715⟩,⟨(R u121 Z2955 121),Z7461,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4475⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4781 u86 86) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5400 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),(R (R u61 Z6683 61) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3517⟩,⟨⟨(R u7 Z339 7),Z4896,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R (R Z5574 u29 29) u114 114) u120 120),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u108 Z2280 108),(R Z6881 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3789⟩,⟨⟨Z547,(R (R Z5030 u45 45) u114 114),Z547,Z547⟩,⟨Z1559,Z5691,Z1559,Z1559⟩,⟨(R (R Z2635 u49 49) u59 59),Z7227,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z4262⟩,⟨⟨(R u71 Z742 71),(R (R Z5292 u86 86) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),(R Z5844 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7544 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4559 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4808,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5435 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2055,Z6741,Z2055,Z2055⟩,Z3570⟩,⟨⟨(R u1 Z389 1),Z4939,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R Z5598 u102 102),Z1317,Z1317⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3864⟩,⟨⟨(R u108 Z591 108),(R (R Z5197 u86 86) u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1600,(R (R Z5730 u45 45) u102 102),Z1600,Z1600⟩,⟨Z2674,(R Z7285 u116 116),Z2674,Z2674⟩,Z4307⟩,⟨⟨Z790,(R Z5324 u120 120),Z790,Z790⟩,⟨Z1821,(R u61 Z5959 61),Z1821,Z1821⟩,⟨Z3318,Z7713,Z3318,Z3318⟩,(R (R Z4627 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4832 u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5518 u29 29) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3647⟩,⟨⟨Z453,(R Z4966 u29 29),Z453,Z453⟩,⟨Z1384,(R Z5630 u45 45),Z1384,Z1384⟩,⟨(R u107 Z2440 107),Z7060,(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R Z4018 u45 45)⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5229 u29 29) u86 86) u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5766 u45 45),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2832,Z7398,Z2832,Z2832⟩,(R Z4403 u29 29)⟩,⟨⟨Z809,Z5345,Z809,Z809⟩,⟨(R u108 Z1862 108),(R u61 Z6083 61),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3357,Z7777,Z3357,Z3357⟩,(R Z4675 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4748 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5375,Z882,Z882⟩,⟨(R u7 Z1992 7),(R u61 Z6471 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3452⟩,⟨⟨(R u71 Z320 71),(R (R Z4880 u45 45) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R (R Z5548 u29 29) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2241 107),Z6848,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3759⟩,⟨⟨Z490,Z4997,Z490,Z490⟩,⟨(R u84 Z1437 84),Z5665,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2548 121),(R Z7156 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4203 u86 86)⟩,⟨⟨(R u7 Z713 7),(R Z5270 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R (R Z5825 u45 45) u114 114) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2962 121),Z7469,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R (R Z5405 u114 114) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2033,Z6717,Z2033,Z2033⟩,Z3530⟩,⟨⟨(R u7 Z343 7),(R Z4921 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R Z5579 u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2285 108),Z6906,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3827⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5039 u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1581,(R Z5696 u114 114),Z1581,Z1581⟩,⟨Z2658,(R Z7249 u28 28),Z2658,Z2658⟩,(R Z4271 u102 102)⟩,⟨⟨(R u71 Z751 71),(R (R Z5298 u86 86) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R Z5852 u63 63),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7605,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4816 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5472 u63 63),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2078 u102 102),Z6749,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3612⟩,⟨⟨(R u65 Z418 65),(R Z4944 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5605 u102 102) u120 120),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z6980 u116 116),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3881⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5202 u86 86) u114 114),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1604,(R (R Z5738 u102 102) u114 114),Z1604,Z1604⟩,⟨Z2683,Z7302,Z2683,Z2683⟩,Z4322⟩,⟨⟨Z797,(R (R Z5329 u29 29) u102 102),Z797,Z797⟩,⟨Z1828,(R u61 Z6003 61),Z1828,Z1828⟩,⟨Z3323,(R Z7743 u28 28),Z3323,Z3323⟩,(R Z4642 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4837 u63 63),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5524 u29 29) u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6790,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3661⟩,⟨⟨Z467,(R Z4972 u29 29),Z467,Z467⟩,⟨Z1391,Z5636,Z1391,Z1391⟩,⟨(R u107 Z2446 107),Z7074,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z4030⟩,⟨⟨Z654,(R Z5237 u86 86),Z654,Z654⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2863 117),(R Z7413 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4419 u29 29) u63 63)⟩,⟨⟨(R u1 Z817 1),(R Z5351 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R u61 Z6143 61),Z1908,Z1908⟩,⟨Z3384,Z7800,Z3384,Z3384⟩,(R (R Z4689 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4770 u29 29) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R Z5381 u63 63),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1997 7),(R u61 (R Z6539 u28 28) 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3469⟩,⟨⟨(R u71 Z328 71),(R Z4886 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R (R (R Z5560 u29 29) u45 45) u114 114),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6858,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3763⟩,⟨⟨Z514,(R (R Z5004 u45 45) u102 102),Z514,Z514⟩,⟨Z1485,(R Z5680 u45 45),Z1485,Z1485⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7189,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R Z4215 u86 86)⟩,⟨⟨(R u7 Z720 7),(R Z5275 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z5830 u45 45),Z1740,Z1740⟩,⟨(R u121 Z3046 121),Z7506,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4791 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z5410,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2042,(R Z6729 u116 116),Z2042,Z2042⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R (R Z4929 u45 45) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5586 u29 29) u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2294 108),Z6925,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3832⟩,⟨⟨Z575,(R (R Z5044 u114 114) u120 120),Z575,Z575⟩,⟨Z1588,(R Z5705 u120 120),Z1588,Z1588⟩,⟨(R Z2663 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4285⟩,⟨⟨Z774,(R (R Z5304 u86 86) u120 120),Z774,Z774⟩,⟨Z1797,(R (R Z5860 u114 114) u120 120),Z1797,Z1797⟩,⟨Z3255,(R Z7633 u28 28),Z3255,Z3255⟩,Z4583⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4823 u29 29) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5486 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6757,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3617⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5611 u114 114),Z1341,Z1341⟩,⟨Z2431,(R (R Z6999 u28 28) u116 116),Z2431,Z2431⟩,Z3974⟩,⟨⟨Z632,(R Z5215 u86 86),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5744 u102 102) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u118 (R u117 Z2755 117) 118),Z7347,(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩,(R Z4358 u120 120)⟩,⟨⟨Z801,(R (R Z5334 u29 29) u114 114),Z801,Z801⟩,⟨Z1837,(R u61 Z6043 61),Z1837,Z1837⟩,⟨Z3333,(R (R Z7752 u28 28) u116 116),Z3333,Z3333⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨Z267,(R (R Z4853 u102 102) u114 114),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5530 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2177 108),(R Z6808 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3677⟩,⟨⟨Z476,(R (R Z4978 u29 29) u63 63),Z476,Z476⟩,⟨(R u84 Z1422 84),(R Z5641 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7080 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z4055 u86 86)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5245 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5777 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2868,(R Z7421 u116 116),Z2868,Z2868⟩,(R Z4439 u45 45)⟩,⟨⟨(R u65 Z845 65),(R Z5357 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1919 u69 69) u102 102),(R u61 Z6271 61),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z3390,(R Z7815 u116 116),Z3390,Z3390⟩,(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4776 u45 45) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R Z5395 u45 45),Z932,Z932⟩,⟨(R u71 Z2013 71),(R (R u61 Z6595 61) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3489⟩,⟨⟨(R u71 Z332 71),(R (R Z4891 u114 114) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R (R Z5566 u29 29) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6866,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3780⟩,⟨⟨(R u107 Z532 107),Z5014,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5685 u45 45),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2613,(R Z7200 u116 116),Z2613,Z2613⟩,(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R Z5287 u45 45) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5838 u114 114),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7523 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4530 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4796 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z5417 u63 63),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2048,Z6735,Z2048,Z2048⟩,Z3564⟩,⟨⟨(R u71 Z367 71),(R Z4935 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5591,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6941,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3860⟩,⟨⟨Z586,Z5049,Z586,Z586⟩,⟨Z1592,(R (R Z5711 u102 102) u114 114),Z1592,Z1592⟩,⟨Z2668,Z7269,Z2668,Z2668⟩,Z4294⟩,⟨⟨Z779,(R (R (R Z5311 u63 63) u86 86) u120 120),Z779,Z779⟩,⟨(R u107 Z1808 107),(R (R Z5867 u63 63) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7673,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4621 u45 45)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4827 u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R (R Z5510 u29 29) u102 102),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z6769 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3633⟩,⟨⟨Z440,(R Z4958 u45 45),Z440,Z440⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5625 u45 45),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2435,Z7042,Z2435,Z2435⟩,Z4002⟩,⟨⟨Z644,(R (R (R Z5224 u29 29) u86 86) u102 102),Z644,Z644⟩,⟨Z1640,(R (R Z5752 u63 63) u102 102),Z1640,Z1640⟩,⟨(R u117 Z2764 117),Z7377,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4389 u29 29) u45 45)⟩,⟨⟨Z805,Z5340,Z805,Z805⟩,⟨(R u108 Z1849 108),(R u61 Z6059 61),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4860 u45 45),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5535 u29 29) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6832,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3708⟩,⟨⟨Z482,(R Z4985 u114 114),Z482,Z482⟩,⟨Z1427,(R Z5650 u120 120),Z1427,Z1427⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7113,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z4082⟩,⟨⟨Z680,(R (R Z5257 u63 63) u86 86),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z5786 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7448 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4466 u63 63)⟩,⟨⟨(R u65 Z853 65),(R Z5363 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 (R Z6311 u28 28) 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3428,(R Z4730 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22436 ok22436)
