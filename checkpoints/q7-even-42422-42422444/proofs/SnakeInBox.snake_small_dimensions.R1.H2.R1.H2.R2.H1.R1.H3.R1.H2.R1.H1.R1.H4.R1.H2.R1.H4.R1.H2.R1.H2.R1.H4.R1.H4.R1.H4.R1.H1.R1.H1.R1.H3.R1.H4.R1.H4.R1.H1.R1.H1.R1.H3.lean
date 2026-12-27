import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s28699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965106622492) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 125351037239324) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 7305604289999667413014) (lf 15369576645) (lf 15369576645)) (lf 1630363545429098538)) (node (node (lf 10268778629) (lf 102263910432826) (lf 10268778629) (lf 10268778629)) (node (lf 1044931881714614408) (lf 8633913996089433210934) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027415749) (lf 1044949473497317408) (lf 14027415749) (lf 14027415749)) (lf 16577847519)) (node (node (lf 14026940557) (lf 126454038577180) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 8486529212276024311894) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 130857454469230) (lf 52232775721031) (lf 52232775721031)) (lf 3195179)) (node (node (lf 828750302635262088) (lf 963864884028997660) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107974297) (lf 1071931485487562760) (lf 101717107974297) (lf 101717107974297)) (lf 6510223393) (lf 3277151))) (node (node (node (lf 1335429) (lf 125353654517788) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 7896026213243641315372) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 1044943975268007958) (lf 127007083520195) (lf 127007083520195)) (lf 62129856897071)) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 981886979388473402) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 1044943976207532068) (lf 7449731147) (lf 7449731147)) (lf 3178761)) (node (node (lf 12013707411) (lf 963870386016665654) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 126451891093600) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 1044949476047454278) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359031)) (node (node (lf 2214830107) (lf 1035926877187244060) (lf 2214830107) (lf 2214830107)) (node (lf 102816283967642) (lf 1044916486805815308) (lf 102816283967642) (lf 102816283967642)) (lf 15772442819) (lf 3391851))) (node (node (node (lf 4630585349) (lf 94567329038380) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 981879284283686956) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 7305676349792728727578) (lf 48933703852101) (lf 48933703852101)) (lf 974899)) (node (node (lf 385055) (lf 1035947770391609434) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1026922977138868282) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 7305793449980110340134) (lf 62127843434569) (lf 62127843434569)) (lf 3293455)) (node (node (lf 10268876933) (lf 963880281621315656) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 7305604282303086018568) (lf 101716973625493) (lf 101716973625493)) (lf 122610245066955) (lf 3457347)) (node (node (lf 4228112407) (lf 981886979388424220) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1044925282898968588) (lf 35738356162593) (lf 35738356162593)) (lf 56631493189671) (lf 3252619))) (node (node (node (lf 13221798021) (lf 100062001020939) (lf 13221798021) (lf 13221798021)) (node (lf 15637815463) (lf 98963563216948) (lf 15637815463) (lf 15637815463)) (node (lf 936859236700815496) (lf 7674593220167616217120) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986798679)) (node (node (lf 1695919) (lf 1053967664244621323) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 8486466154184659615816) (lf 4228243495) (lf 4228243495)) (node (lf 1794259) (lf 909828291610361904) (lf 1794259) (lf 1794259)) (lf 3293467)) (node (node (lf 7895918115861830975622) (lf 119856968892506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 101164197281800) (lf 105015777091735) (lf 105015777091735)) (lf 12913153249393756520478) (lf 3342667)) (node (node (lf 53330676293661) (lf 109957605818396) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 7674737324360576057356) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 10201686044)))) (node (node (node (node (lf 548869) (lf 100064618266652) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1035953265466703900) (lf 12013854883) (lf 12013854883)) (node (lf 1876165) (lf 1044923084546768918) (lf 1876165) (lf 1876165)) (lf 131407411962027)) (node (node (lf 13490069641) (lf 9060483136) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 963870382258569270) (lf 1400875) (lf 1400875)) (node (lf 13960298692) (lf 7305658340891777351716) (lf 13960298692) (lf 13960298692)) (lf 135255903944894)) (node (node (lf 11879587985) (lf 819749700382408748) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 1053962166686449754) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 1044946176975650878) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 85231410240267290920763402) (lf 1035922479140667420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 6051198665889813790732) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 3514795))) (node (node (node (lf 1597575) (lf 128649974218763) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 837764095133827116) (lf 12148121765) (lf 12148121765)) (node (lf 7896134315035445444742) (lf 6272613645666841002010) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503516619794991923246)) (node (node (lf 9887652997286160605194) (lf 981902375571374166) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8633913990596238000266) (lf 963872581281824826) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 828759099599880230) (lf 14027448523) (lf 14027448523)) (lf 3293449)) (node (node (lf 14161207443) (lf 1053942378564239414) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 1053967664647323748) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 127556905533514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 2214830101) (lf 837769590141796380) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 6125012663782550487052) (lf 35738356211759) (lf 35738356211759)) (lf 195719848542276) (lf 3285391))) (node (node (node (lf 2483200005) (lf 963869282075574283) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1053936877919010860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095364) (lf 7305703371390492999706) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1666396739890462770)) (node (node (lf 1187979) (lf 125353386082400) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 117654187327552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 1044943976341749798) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227925)) (node (node (lf 47832447049751) (lf 1053952274168889416) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517749035156) (lf 720650713075810312) (lf 99517749035156) (lf 99517749035156)) (lf 122060489244874) (lf 3260741)) (node (node (lf 10805829783) (lf 1053944574500093980) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 7453232280287582666764) (lf 1597507) (lf 1597507)) (lf 13208400238163494748198) (lf 3449251))) (node (node (node (lf 188423) (lf 100064618741814) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 8412679166894570913844) (lf 12416589989) (lf 12416589989)) (node (lf 58829174300739) (lf 1044931881311010848) (lf 58829174300739) (lf 58829174300739)) (lf 16577781975)) (node (node (lf 2214731789) (lf 128650377510923) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1026930672914923592) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 891809489148756016) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 88520954929301) (lf 128653061865568) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 882780299661443080) (lf 105015642841255) (lf 105015642841255)) (lf 14967070935) (lf 3260753)) (node (node (lf 10625756967207516225552) (lf 109959216431132) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 6272586620770541846548) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 117657945825366)))) (node (node (node (node (lf 548875) (lf 102258473926667) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1053968763756265500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8191102048734865047574) (lf 1630279) (lf 1630279)) (lf 130857656139946)) (node (node (lf 106507) (lf 9329049664) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8412697182392592056374) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13960249484) (lf 1044928583044513828) (lf 13960249484) (lf 13960249484)) (lf 3260675)) (node (node (lf 1204243) (lf 1053936881006100524) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8634103167064992415834) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1044943978355015748) (lf 122609976631495) (lf 122609976631495)) (lf 3244337)) (node (node (lf 120409073868947) (lf 819754091852234780) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 828743704692031500) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7181459523) (lf 3424613))) (node (node (node (lf 1335443) (lf 8053293067) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 8043744281021662281772) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 7453223280784909303834) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911055)) (node (node (lf 139275) (lf 1035945571368353878) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 8634058113476532584506) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 891813892429758502) (lf 13893198023) (lf 13893198023)) (lf 3244301)) (node (node (lf 1220629) (lf 1026922979823222842) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7305577260705321746440) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 127558247759960) (lf 66526963769417) (lf 66526963769417)) (lf 3326271)) (node (node (lf 1302559) (lf 100062001020956) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 7453178237092054122508) (lf 105015911309487) (lf 105015911309487)) (lf 128108474425541) (lf 3408241))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8043618184630142189620) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 101165405241370) (lf 110514274869385) (lf 110514274869385)) (lf 1859795)) (node (node (lf 1695889) (lf 128651921014880) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 119854821228608) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 7305703380186586021930) (lf 14027448521) (lf 14027448521)) (lf 3227927)) (node (node (lf 10256777044239291965446) (lf 1026938372986011734) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (lf 999919527894007962) (lf 3227975)) (node (node (lf 12819095707) (lf 119852807749660) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1044928581433901068) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 1237127) (lf 963872580610506763) (lf 1237127) (lf 1237127)) (node (lf 15637880997) (lf 1035926877187604532) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385788735498) (lf 127555698163744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 25233924214)) (node (node (lf 3288473609) (lf 98966247473180) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 109959216627784) (lf 12819226795) (lf 12819226795)) (node (lf 14161584277) (lf 909831590682116158) (lf 14161584277) (lf 14161584277)) (lf 3195173)) (node (node (lf 101715631349911) (lf 1053967667331678308) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 7674737322161552801800) (lf 135801968320663) (lf 135801968320663)) (lf 14967038159) (lf 3359063)) (node (node (lf 10805821584) (lf 1035945568885194780) (lf 10805821584) (lf 10805821584)) (node (lf 11953940559313576148996) (lf 828750302298767380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108608659657) (lf 10201653344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096296988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 8053981212) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 7305793441184017317910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999)) (node (node (lf 1155211) (lf 109957605818375) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1035927976699232310) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 127555698196516) (lf 6376005711) (lf 6376005711)) (lf 3449251)) (node (node (lf 1812127763) (lf 981883685014552628) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1053967664244621408) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 909835982286176326) (lf 122609976533143) (lf 122609976533143)) (lf 3391797)) (node (node (lf 981886983751221386) (lf 963869282075574300) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 7453151215494289850380) (lf 102816351084699) (lf 102816351084699)) (lf 15369789603) (lf 3408231))) (node (node (node (lf 1089541) (lf 963864884028997643) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 981879283209945132) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 7453232287984164061210) (lf 40136939708425) (lf 40136939708425)) (lf 202317723713616)) (node (node (lf 253963) (lf 119856096346202) (lf 253963) (lf 253963)) (node (lf 1351106279510458380) (lf 1053944574500405306) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 999900283486847014) (lf 16040714439) (lf 16040714439)) (lf 3162383)) (node (node (lf 99516071190675) (lf 126454038577216) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 7305586267904576503816) (lf 169328347742228) (lf 169328347742228)) (lf 6107586635) (lf 3440961)) (node (node (lf 6375612447) (lf 100063074762780) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 7305631306099873546252) (lf 12819325087) (lf 12819325087)) (lf 1044961022799544484) (lf 3539313))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 981883680853590068) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035269) (lf 1044943975536443418) (lf 128107132035269) (lf 128107132035269)) (lf 2023543)) (node (node (lf 1302663) (lf 9060679776) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 125351842578496) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 7453376411968333201450) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 100615985504407) (lf 117657945702486) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512780695877238806) (lf 1044926382142177288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 191321466421276) (lf 3457353)) (node (node (lf 14966841503) (lf 128649974513692) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 936849886958714892) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 117656804573195))) (node (node (node (lf 1188959098322862084) (lf 102263910301754) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815433) (lf 1026919678603984948) (lf 15637815433) (lf 15637815433)) (node (lf 15772246211) (lf 891800693055733792) (lf 15772246211) (lf 15772246211)) (lf 2023615)) (node (node (lf 5436219409) (lf 109961363914780) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1026938369496318038) (lf 16040583343) (lf 16040583343)) (node (lf 14094467220) (lf 114361558040656) (lf 14094467220) (lf 14094467220)) (lf 3260711)) (node (node (lf 720660063086346376) (lf 810742494416699420) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076626847213796245654) (lf 936823495189987336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018337) (lf 3342681)) (node (node (lf 2617548835) (lf 1035947767908483100) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 7674737328758622568468) (lf 1614019) (lf 1614019)) (lf 128108541542600) (lf 10201653360))))) (node (node (node (node (node (lf 90117) (lf 98959536390155) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 128649974775836) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 7453178242589612261398) (lf 15369576645) (lf 15369576645)) (lf 1630363545428901930)) (node (node (lf 110511187370117) (lf 109960223064128) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279761125512) (lf 981884780365217846) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027415693) (lf 127554086961184) (lf 14027415693) (lf 14027415693)) (lf 16577847487)) (node (node (lf 10805715081) (lf 128653061865500) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 1026938370301657174) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 7453376422963449479230) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 5534689831825006821388) (lf 12416639129) (lf 12416639129)) (lf 53332287299617) (lf 3318163))) (node (node (node (lf 1597573) (lf 126452897726492) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 8043600165833586163756) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 936831191771381782) (lf 127007486189767) (lf 127007486189767)) (lf 110620845065368920025317422)) (node (node (lf 80999653353768227677749252) (lf 1053952273028038728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 102261024358458) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 936838888352776228) (lf 6375989319) (lf 6375989319)) (lf 3211529)) (node (node (lf 14161191059) (lf 100065759461430) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 128650377511008) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951382) (lf 999907975236354118) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408183)) (node (node (lf 15944730714125) (lf 1053941275965161500) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 8781316788803793485836) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442787) (lf 3441003))) (node (node (node (lf 1409392645) (lf 819754091852234763) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 981879284820557868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 7453250302382673575962) (lf 44535120437257) (lf 44535120437257)) (lf 811091)) (node (node (lf 647199) (lf 119854284357643) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 963880277192015936) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 7453376409769309945894) (lf 62128917192777) (lf 62128917192777)) (lf 3326223)) (node (node (lf 12147957909) (lf 981894680130830408) (lf 12147957909) (lf 12147957909)) (node (lf 101167217918116) (lf 7453178234893030866952) (lf 101167217918116) (lf 101167217918116)) (lf 122610245066907) (lf 3178821)) (node (node (lf 6375596055) (lf 102261024309276) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 8781388846397831544844) (lf 175926223028272) (lf 175926223028272)) (lf 61029808136231) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 100064887046198) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 7896107282434980642868) (lf 12416508041) (lf 12416508041)) (node (lf 1044945627757707400) (lf 1044926383752790048) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 125353386180708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 8634040106774604464200) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 101166881636400) (lf 1728707) (lf 1728707)) (lf 3326235)) (node (node (lf 7896026202252887867526) (lf 119856968958042) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 127555697967112) (lf 101717107859607) (lf 101717107859607)) (lf 12913153249393488019486) (lf 3178833)) (node (node (lf 10625612834976808796176) (lf 1026930672914726940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 891789697939456012) (lf 14161633475) (lf 14161633475)) (lf 135805189808295) (lf 94568201674796)))) (node (node (node (node (lf 155655) (lf 100059182235659) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 1053967664244621340) (lf 15235080355) (lf 15235080355)) (node (lf 1613957) (lf 7305649325995941199894) (lf 1613957) (lf 1613957)) (lf 131407411765419)) (node (node (lf 13490135177) (lf 6442975243) (lf 13490135177) (lf 13490135177)) (node (lf 58827831877675) (lf 8486466144289054965814) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362766885004) (lf 828755800930730020) (lf 114362766885004) (lf 114362766885004)) (lf 3187075)) (node (node (lf 14027071633) (lf 94568201060396) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 119854284406874) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 936853182003937342) (lf 65426780905495) (lf 65426780905495)) (lf 3522861)) (node (node (lf 85232590831888008332066826) (lf 1053936877918584860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3539297))) (node (node (node (lf 1204363) (lf 128652189450268) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 8633913990591875072044) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 828750302701420570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943847)) (node (node (lf 11611021453) (lf 117656804655190) (lf 11611021453) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 8412679170193105797178) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 7305703377987562766374) (lf 14027448519) (lf 14027448519)) (lf 3326217)) (node (node (lf 12013756563) (lf 100065759592502) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 5460866824533992112136) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 999913472794493008) (lf 53332287348809) (lf 53332287348809)) (lf 3440955)) (node (node (lf 2214830093) (lf 900819985864507420) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 6272586616372495335436) (lf 35738356211743) (lf 35738356211743)) (lf 195719848542244) (lf 3309935))) (node (node (node (lf 4630683653) (lf 981883683873701940) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 94566053838892) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039078920) (lf 7453277323980437848090) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2023651)) (node (node (lf 1187975) (lf 125353654517856) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 119853210615872) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226540187664) (lf 936839987864404006) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3277077)) (node (node (lf 10256632915856606773254) (lf 109961364308040) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167217803412) (lf 7305649318299359805448) (lf 101167217803412) (lf 101167217803412)) (lf 122060489244826) (lf 3342661)) (node (node (lf 12819112095) (lf 102262098051100) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 828755799320117260) (lf 4765294659) (lf 4765294659)) (lf 131407277777123) (lf 3473785))) (node (node (node (lf 319495) (lf 100063074762763) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 8486466143189543338036) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 891813892027105312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943)) (node (node (lf 3288473613) (lf 128652189499498) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1035937872303882312) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1044943977012838448) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 84122774184073) (lf 10201464928) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8191237149027105013768) (lf 105015642841239) (lf 105015642841239)) (lf 122610245099679) (lf 3293521)) (node (node (lf 88521290481808) (lf 981902372551442460) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530236715075) (lf 828747003763834900) (lf 55530236715075) (lf 55530236715075)) (lf 9076843046387410583718) (lf 117657945858134)))) (node (node (node (node (lf 286739) (lf 4295196683) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 126451891093532) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 7453250300183650320406) (lf 56630687899719) (lf 56630687899719)) (lf 130857655943338)) (node (node (lf 221195) (lf 9060679744) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 981884781841825846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 7305703376888051138596) (lf 1695823) (lf 1695823)) (lf 3318163)) (node (node (lf 1543675923) (lf 94568201453612) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1026940569861783642) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 936856480538820676) (lf 122609976631447) (lf 122609976631447)) (lf 3260721)) (node (node (lf 837756402512576650) (lf 837768490630152220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276715) (lf 7010429357724455305228) (lf 105015911276715) (lf 105015911276715)) (lf 15504023779) (lf 3457381))) (node (node (node (lf 1597587) (lf 810742494416699403) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 963864884700430380) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 6272640667264605274138) (lf 1646665) (lf 1646665)) (lf 16040911023)) (node (node (lf 253969) (lf 117656804851798) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 981886981401952314) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 909828290939273254) (lf 14966972619) (lf 14966972619)) (lf 3260685)) (node (node (lf 29139004465171) (lf 119856968712256) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856932) (lf 7674512142180183867400) (lf 169328347856932) (lf 169328347856932)) (node (lf 1549291054346977352) (lf 130857453863000) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3350935)) (node (node (lf 2214846491) (lf 1026920777309929500) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 8781343810401557757964) (lf 105015911309471) (lf 105015911309471)) (lf 128108474179749) (lf 3441009))) (node (node (node (lf 11074084997) (lf 98965107114036) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 837768493180338228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 7305793443383040573466) (lf 128107132035271) (lf 128107132035271)) (lf 1859763)) (node (node (lf 1302667) (lf 128649974775819) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 125351037239360) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 1044931881982099498) (lf 14027399313) (lf 14027399313)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 1035945572240769110) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 7305658325498614562824) (lf 65424633159703) (lf 65424633159703)) (lf 794715) (lf 3260743)) (node (node (lf 14966579355) (lf 6442975260) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 7305703363693911605260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 135805324288199) (lf 3219847))) (node (node (node (lf 1368199) (lf 981886979388424203) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 1053941275965521972) (lf 15637717129) (lf 15637717129)) (node (lf 14698537163) (lf 7305766425083811184672) (lf 14698537163) (lf 14698537163)) (lf 206716307161176)) (node (node (lf 5435957257) (lf 100065759117340) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 981902372954128470) (lf 16040452267) (lf 16040452267)) (node (lf 1720516) (lf 936857586492899398) (lf 1720516) (lf 1720516)) (lf 3162407)) (node (node (lf 101715094462601) (lf 125354527031396) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 891787498916200456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038111) (lf 3178841)) (node (node (lf 88521290481808) (lf 117655797940252) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490495683) (lf 828753600833699860) (lf 13490495683) (lf 13490495683)) (lf 15638257893) (lf 10201333771)))) (node (node (node (node (lf 1106053) (lf 9328918556) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 810742497369554988) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821732469624815622) (lf 7453376400973216923670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856929895)) (node (node (lf 1269899) (lf 109960223260744) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 1053942375477149750) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 7305766427282834440228) (lf 7449747535) (lf 7449747535)) (lf 3482023)) (node (node (lf 5570256915) (lf 98966247833652) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 125351842578528) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 1044946177512521798) (lf 135804653068439) (lf 135804653068439)) (lf 3424565)) (node (node (lf 8043618172539877081226) (lf 981883680853491740) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 7674512144379207122956) (lf 104466155454634) (lf 104466155454634)) (lf 15772475619) (lf 3424615))) (node (node (node (lf 872488965) (lf 981879282806915083) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 8412697176895033917484) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 6494019610548032061466) (lf 48933703852103) (lf 48933703852103)) (lf 202317723713584)) (node (node (lf 385035) (lf 1026940568519524359) (lf 385035) (lf 385035)) (node (lf 1351104630041640972) (lf 102262098362426) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 127555698212902) (lf 16040845519) (lf 16040845519)) (lf 3211535)) (node (node (lf 10268876947) (lf 128653061865536) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 7674521149379438624776) (lf 101716973740197) (lf 101716973740197)) (lf 6107521051) (lf 3473729)) (node (node (lf 2080595991) (lf 102258876825628) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 6272631652368769122316) (lf 12819292335) (lf 12819292335)) (lf 125909249589412) (lf 3359091))) (node (node (node (lf 13221601413) (lf 900819985864507403) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 98962489475124) (lf 15637733541) (lf 15637733541)) (node (lf 114912455598217) (lf 7305649331493499338784) (lf 114912455598217) (lf 114912455598217)) (lf 8121147495)) (node (node (lf 1695879) (lf 8053850123) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 1053968763756265536) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 7674737340853250474026) (lf 5839151171) (lf 5839151171)) (lf 3195163)) (node (node (lf 118209782161559) (lf 119856968761434) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 792708307113869320) (lf 101717107957927) (lf 101717107957927)) (lf 1826911) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 7516717084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 101164465717260) (lf 15235326147) (lf 15235326147)) (lf 127008828350631) (lf 9060483083))) (node (node (node (lf 9740205138888510980100) (lf 1026922976333217803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 1035926877858742324) (lf 15637880969) (lf 15637880969)) (node (lf 15772377291) (lf 1044943975939096608) (lf 15772377291) (lf 15772377291)) (lf 1958111)) (node (node (lf 9731940489) (lf 117657945423900) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1035945568885276758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1605780) (lf 127557308973136) (lf 1605780) (lf 1605780)) (lf 3309863)) (node (node (lf 828750302635278484) (lf 819749693805658140) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 1044949471886704648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332689952801) (lf 3391835)) (node (node (lf 2885984291) (lf 1053962166686400540) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 891794095985967124) (lf 15369543875) (lf 15369543875)) (lf 1925227) (lf 10201686128))))) (node (node (node (node (node (lf 155653) (lf 98965375057948) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 7516979228) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 693636811892932630) (lf 13490495621) (lf 13490495621)) (lf 1630361895557480490)) (node (node (lf 13490004101) (lf 119855827861568) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432230536) (lf 7896107283534492270646) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13624713357) (lf 1071984265401319456) (lf 13624713357) (lf 13624713357)) (lf 16577716415)) (node (node (lf 11879456905) (lf 10201464860) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 1026940568519573594) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 7674737351848366751806) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 50031738724379) (lf 94564442800156) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 5682263784414951669772) (lf 12416622745) (lf 12416622745)) (lf 12986944728738332016672) (lf 3342687))) (node (node (node (lf 1204359) (lf 126450682527755) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 819749696624312364) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 8191291199919214952470) (lf 127008023060679) (lf 127008023060679)) (lf 13503521126143666798638)) (node (node (lf 9887580933094851559428) (lf 109960223391816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 8043681238323460374586) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 828755801064947750) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 10403111059) (lf 1026920780799967286) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 128650914381920) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 127556637098054) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522871)) (node (node (lf 1946378261) (lf 98963563118620) (lf 1946378261) (lf 1946378261)) (node (lf 1564735) (lf 7305586270103599759372) (lf 1564735) (lf 1564735)) (lf 8634112179769926238370) (lf 3457387))) (node (node (node (lf 2483134469) (lf 837768490630152203) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1026915279752134700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 7674611231267590848538) (lf 48933166948361) (lf 48933166948361)) (lf 811059)) (node (node (lf 647215) (lf 119856096542810) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 981894675969933376) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 7674737338654227218470) (lf 53331750363153) (lf 53331750363153)) (lf 3178773)) (node (node (lf 12147925125) (lf 109961364111432) (lf 12147925125) (lf 12147925125)) (node (lf 101167217918100) (lf 7305631303900850290696) (lf 101167217918100) (lf 101167217918100)) (lf 122610245001371) (lf 3195205)) (node (node (lf 6375858207) (lf 1026922976333217820) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 828753600296828940) (lf 175926223028256) (lf 175926223028256)) (lf 13208400242012121219142) (lf 3408249))) (node (node (node (lf 1105927) (lf 1026920777309929483) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 900818887963639860) (lf 15637880999) (lf 15637880999)) (node (lf 1044949476249731208) (lf 7305676353091263610912) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023639)) (node (node (lf 1187857) (lf 125351842578443) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 981894676372734024) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 7305766433879904206896) (lf 1728659) (lf 1728659)) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 125354526933088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 1071957875511640072) (lf 135802102669479) (lf 135802102669479)) (lf 12913148743045081579550) (lf 3211601)) (node (node (lf 10625756950164884652048) (lf 1053952271081603100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1044943974596919308) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266394310) (lf 109961364430920)))) (node (node (node (node (lf 155659) (lf 100064886702108) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 125351842578460) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 828753600967917590) (lf 15369543813) (lf 15369543813)) (lf 129207851638955)) (node (node (lf 7379382255801213173892) (lf 128652189450304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 963870383332311094) (lf 58827831894059) (lf 58827831894059)) (node (lf 13960298636) (lf 7305676355290286866468) (lf 13960298636) (lf 13960298636)) (lf 3195139)) (node (node (lf 14027202705) (lf 94568201322540) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 119854821277786) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 127556100227134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 94565516541980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 6272559594774731063308) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6778806339) (lf 3375461))) (node (node (node (lf 1335435) (lf 9329049628) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 1053936877918748716) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 7305631313796454940698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943823)) (node (node (lf 11610988677) (lf 117654187327499) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 981886979791339578) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 855785095410728998) (lf 14966989007) (lf 14966989007)) (lf 3178765)) (node (node (lf 14161240211) (lf 981886983549435962) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 7305541231908302716936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 127557308186704) (lf 66526963769431) (lf 66526963769431)) (lf 3244351)) (node (node (lf 1946329101) (lf 963870381587218460) (lf 1946329101) (lf 1946329101)) (node (lf 11732417495893667069982) (lf 828747003226963980) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1603336999258325028) (lf 3342703))) (node (node (node (lf 4630814725) (lf 98965106982964) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1026915280557473836) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614661) (lf 891813891624452122) (lf 114912455614661) (lf 114912455614661)) (lf 2023635)) (node (node (lf 1302673) (lf 126452897726560) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 1026940568519524416) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716473473078771728) (lf 127554489614374) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 981902376712224854) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 7674584199774221926408) (lf 1499191) (lf 1499191)) (lf 122060489179290) (lf 3162439)) (node (node (lf 14966595743) (lf 102262634922012) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 7305676342096147333132) (lf 5033730115) (lf 5033730115)) (lf 128108608643271) (lf 3506553))) (node (node (node (lf 581639) (lf 100064887177270) (lf 581639) (lf 581639)) (node (lf 15637815461) (lf 981883681256456244) (lf 15637815461) (lf 15637815461)) (node (lf 12175328513094792527882) (lf 909828290536620064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577650871)) (node (node (lf 5435957261) (lf 9060679792) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1053952271081799752) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1044946176036126768) (lf 14698569923) (lf 14698569923)) (lf 3277089)) (node (node (lf 101715094462613) (lf 10201530464) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 1044942874816839688) (lf 105015642742935) (lf 105015642742935)) (lf 14967070927) (lf 3342673)) (node (node (lf 88521290481808) (lf 117654187327516) (lf 88521290481808) (lf 88521290481808)) (node (lf 1459221259681833026) (lf 7453178241490100633620) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9076870068535266164902) (lf 119856969113690)))) (node (node (node (node (lf 548883) (lf 109960491499548) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 128650377510940) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 7305703369191469744150) (lf 56630687948871) (lf 56630687948871)) (lf 129207784521898)) (node (node (lf 352267) (lf 963880280480464968) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 981884782378696758) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1044931881579446308) (lf 5436465227) (lf 5436465227)) (lf 3326211)) (node (node (lf 1812111379) (lf 900818891721736244) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1053962167626055770) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1044949475913236548) (lf 118211661586583) (lf 118211661586583)) (lf 3309873)) (node (node (lf 981871590588432522) (lf 98960341893148) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911276699) (lf 7231790286609372577804) (lf 105015911276699) (lf 105015911276699)) (lf 15772459235) (lf 3539301))) (node (node (node (lf 1597603) (lf 819749693805658123) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 8412679162496524402732) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 828753601236353050) (lf 44535120453701) (lf 44535120453701)) (lf 1076488969238724782)) (node (node (lf 385041) (lf 119853210615815) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1026922976333529146) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 936849888703545382) (lf 16040714443) (lf 16040714443)) (lf 3293453)) (node (node (lf 1243008891726479364) (lf 10201333824) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 169328347856916) (lf 666607517547266056) (lf 169328347856916) (lf 169328347856916)) (lf 1549304248486510664) (lf 3375425)) (node (node (lf 2214846487) (lf 1035927976698888220) (lf 2214846487) (lf 2214846487)) (node (lf 12819325111) (lf 6272613637970259607564) (lf 12819325111) (lf 12819325111)) (lf 127558718603460) (lf 3457393))) (node (node (node (lf 13221568645) (lf 98963563118603) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 900818886352961588) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614601) (lf 7453376403172240179226) (lf 114912455614601) (lf 114912455614601)) (lf 1728691)) (node (node (lf 1433739) (lf 7516979207) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 126450683084864) (lf 3288719399) (lf 3288719399)) (node (lf 114912791167120) (lf 855785095679164458) (lf 114912791167120) (lf 114912791167120)) (lf 3293463)) (node (node (lf 100615582834835) (lf 1053959970750283862) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 7674593206973476683784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 745501) (lf 3293511)) (node (node (lf 12819095703) (lf 125351036977180) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 1044931879968833548) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 1630343) (lf 102261024309255) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 98963563479092) (lf 12416589961) (lf 12416589961)) (node (lf 15772278987) (lf 1044939577892519968) (lf 15772278987) (lf 15772278987)) (lf 25233924184)) (node (node (lf 3288604689) (lf 102264782405660) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 8412697199984778100822) (lf 12819226791) (lf 12819226791)) (node (lf 1720468) (lf 108863999901766) (lf 1720468) (lf 1720468)) (lf 3211559)) (node (node (lf 88520954912905) (lf 1053968766843306086) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8191246156226359771144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1004422578034032798) (lf 3227993)) (node (node (lf 10805772432) (lf 119853210615836) (lf 10805772432) (lf 10805772432)) (node (lf 13490495683) (lf 7453250299084138692628) (lf 13490495683) (lf 13490495683)) (lf 15638257865) (lf 10201686112)))) (node (node (node (node (lf 1138821) (lf 125351036682247) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848774) (lf 7674737329858134196246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129856929871)) (node (node (lf 1400971) (lf 109957605818379) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 100063075106870) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 7674737337554715590692) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 10134659219) (lf 1026919681288339508) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 125352379449440) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 936857580050448454) (lf 135804116066455) (lf 135804116066455)) (lf 3473717)) (node (node (lf 18143888236565) (lf 98962489376796) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 666609716570521612) (lf 104466155454618) (lf 104466155454618)) (lf 15504007363) (lf 3457383))) (node (node (node (lf 1409359877) (lf 94567328907308) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8486484153190006341676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 828755800259641370) (lf 44535120453641) (lf 44535120453641)) (lf 202317723467824)) (node (node (lf 647179) (lf 1026940568519524363) (lf 647179) (lf 647179)) (node (lf 1351106279510409228) (lf 102262635233338) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 1071957877524906022) (lf 1712209) (lf 1712209)) (lf 3244303)) (node (node (lf 12147925139) (lf 10201464896) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 675614716802023432) (lf 101716973740181) (lf 101716973740181)) (lf 52232909840411) (lf 3522881)) (node (node (lf 4228112411) (lf 900822184887795740) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 7010501415318493364236) (lf 12819292319) (lf 12819292319)) (lf 127558718357668) (lf 3391859))) (node (node (node (lf 11074183301) (lf 100062001020935) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 1026919677798383668) (lf 12416589991) (lf 12416589991)) (node (lf 128106595131529) (lf 828753601639006240) (lf 128106595131529) (lf 128106595131529)) (lf 8121147479)) (node (node (lf 1433759) (lf 9329115232) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 963880277863219272) (lf 4228243499) (lf 4228243499)) (node (lf 12470404365078690807826) (lf 1044943976610185258) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3244315)) (node (node (lf 118209782145171) (lf 1035947771264024666) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 891813890416492552) (lf 101717107957911) (lf 101717107957911)) (lf 53332690034775) (lf 3195211)) (node (node (lf 1318945) (lf 963880277192015900) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 127555697999884) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 9060614155))) (node (node (node (lf 9740205138888510980100) (lf 1026922978950807610) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 837769592691966006) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 1044946174962384928) (lf 129207314768067) (lf 129207314768067)) (lf 1958079)) (node (node (lf 10805715085) (lf 10201333788) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1053959967663194198) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 15570763864) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 828746454143238280) (lf 94562295316508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 999873890375893000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288977) (lf 3178845)) (node (node (lf 2886000675) (lf 119854284357660) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 936830092259754004) (lf 15369543875) (lf 15369543875)) (lf 61030076604459) (lf 10201653368))))) (node (node (node (node (node (lf 286725) (lf 100059182235655) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 8053850140) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 7305631311597431685142) (lf 125907571875973) (lf 125907571875973)) (lf 131407411962059)) (node (node (lf 110511187435657) (lf 6442975239) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432214152) (lf 900819987475267638) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027366541) (lf 828753601907441700) (lf 14027366541) (lf 14027366541)) (lf 16040845503)) (node (node (lf 14026940553) (lf 10201530396) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1035947767908532314) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 891817185730150462) (lf 47834326425623) (lf 47834326425623)) (lf 3391789)) (node (node (lf 50031738740763) (lf 1026915279751708700) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717040857240) (lf 5903624713299868942348) (lf 101717040857240) (lf 101717040857240)) (lf 1859683) (lf 3490145))) (node (node (node (lf 1335431) (lf 126453166161948) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 8043618180232095678508) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 127553415872534) (lf 127008023044291) (lf 127008023044291)) (lf 13503521126143398363182)) (node (node (lf 9887652990688889487364) (lf 109960223457352) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695816810634) (lf 900822186498523194) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449862223) (lf 7453250308979743342630) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 12013723795) (lf 1035927980054724662) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8053981280) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 1071965570348023878) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359035)) (node (node (lf 18143888187405) (lf 98964099989532) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 6051225687487578062860) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 3260783))) (node (node (node (lf 4630618117) (lf 900818890580885556) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1035922479141093420) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852041) (lf 1044928582373425178) (lf 48933703852041) (lf 48933703852041)) (lf 679987)) (node (node (lf 81605370723245044590002182) (lf 125351037239303) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 109957605818432) (lf 96768634470564) (lf 96768634470564)) (node (lf 62127843385361) (lf 891803991590617126) (lf 62127843385361) (lf 62127843385361)) (lf 3195157)) (node (node (lf 810731505810817156) (lf 1026930676404617288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828761849185206420) (lf 7674566185375712411656) (lf 828761849185206420) (lf 828761849185206420)) (lf 120410684874907) (lf 3227973)) (node (node (lf 10805829787) (lf 1035930175722176540) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 7305658327697637818380) (lf 175926222913568) (lf 175926222913568)) (lf 13208400242012121219110) (lf 3424633))) (node (node (node (lf 73735) (lf 1035927978913873974) (lf 73735) (lf 73735)) (node (lf 15637733513) (lf 963869282746941492) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 7305703374689027883040) (lf 1663051) (lf 1663051)) (lf 2023607)) (node (node (lf 1140957193) (lf 125353654616164) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 981894677983346760) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 7674737344151785357360) (lf 14698602707) (lf 14698602707)) (lf 3178785)) (node (node (lf 7896026205551422750854) (lf 126454038577248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 855758701897170952) (lf 135802102669463) (lf 135802102669463)) (lf 122610245099727) (lf 3244369)) (node (node (lf 87046201075363972919820304) (lf 109958679560220) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 127552744783884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394278) (lf 109961364463688)))) (node (node (node (node (lf 286731) (lf 102258473926663) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 125352379449372) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 7305658333195195957270) (lf 15369543813) (lf 15369543813)) (lf 130857656139978)) (node (node (lf 1138699) (lf 9060614208) (lf 1138699) (lf 1138699)) (node (lf 58827831861283) (lf 981884780768084022) (lf 58827831861283) (lf 58827831861283)) (node (lf 13557596300) (lf 7453250307880231714852) (lf 13557596300) (lf 13557596300)) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 1026915283241828396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 8486529214475047567450) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511405016791359471638) (lf 8191246189211708604484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569)) (node (node (lf 120407194820755) (lf 94566053412892) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629402) (lf 6493920523659648335884) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7181492323) (lf 3391845))) (node (node (node (lf 1597579) (lf 9060679708) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 900814489917128748) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489772093574) (lf 7305649328194964455450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040943791)) (node (node (lf 774698310208405636) (lf 1026938372113596502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 8412697184591615311930) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 882806693175001126) (lf 16040730831) (lf 16040730831)) (lf 3195149)) (node (node (lf 7748434236364146507923) (lf 102264782716986) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 5534689829625983565832) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1071971067906162768) (lf 66526426882121) (lf 66526426882121)) (lf 3309887)) (node (node (lf 10477894764999764770828) (lf 981884780365135900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732412989545260630046) (lf 7305604284502109274124) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 195719848296484) (lf 3375473))) (node (node (node (lf 9463472261) (lf 98965375418420) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 819754094670823476) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 909828290133966874) (lf 128106595147973) (lf 128106595147973)) (lf 2023603)) (node (node (lf 1433745) (lf 126450683084811) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 1053962166686400576) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298454544) (lf 828759099868315690) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3211543)) (node (node (lf 10256777044238822162438) (lf 117657945505878) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 738665111585325064) (lf 30239992635415) (lf 30239992635415)) (lf 120410617757850) (lf 3211591)) (node (node (lf 10671579287) (lf 109955995140124) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 7453250294686092181516) (lf 5570601027) (lf 5570601027)) (lf 131407277777095) (lf 3539321))) (node (node (node (lf 1122439) (lf 963872580610506759) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 1026919677798645812) (lf 12416491657) (lf 12416491657)) (node (lf 12175328519692063694858) (lf 101165807894560) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 206716307161176)) (node (node (lf 2214731785) (lf 94568200896540) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 109958679756872) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 936845485422542896) (lf 14698569875) (lf 14698569875)) (lf 3326241)) (node (node (lf 88520954929289) (lf 1035953268822163556) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 7453376393276635529224) (lf 135802505322647) (lf 135802505322647)) (lf 14967070879) (lf 3277139)) (node (node (lf 10805821592) (lf 1026938369496236060) (lf 10805821592) (lf 10805821592)) (node (lf 1459205866317692932) (lf 6272613642368306118676) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 9076870067985174806694) (lf 10201333767)))) (node (node (node (node (lf 548899) (lf 117656804573212) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 128650914381852) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 891813891356016662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071985919098699946)) (node (node (lf 614411) (lf 963880280748900424) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1026920777310273590) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 101166076330020) (lf 5436465223) (lf 5436465223)) (lf 3350935)) (node (node (lf 5570207763) (lf 963869286505037876) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 119854821408858) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068487) (lf 127556502880324) (lf 135804653068487) (lf 135804653068487)) (lf 3375413)) (node (node (lf 981886983952621706) (lf 900818886352863260) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911211163) (lf 7305577262904345001996) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8486466138791496826924) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 7305658335394219212826) (lf 48933166964805) (lf 48933166964805)) (lf 62129856716849)) (node (node (lf 647185) (lf 119855827910746) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 1035930175722487866) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 101166210547750) (lf 14966972615) (lf 14966972615)) (lf 3326221)) (node (node (lf 1243022085866012676) (lf 125354526933056) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1387137825643986964) (lf 5682272789415183171592) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1794139) (lf 3408193)) (node (node (lf 4228128799) (lf 1053942375476805660) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 828750301761896460) (lf 12819325103) (lf 12819325103)) (lf 127558718603428) (lf 3482023))) (node (node (node (lf 10000375941) (lf 837769590141796363) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 963869282075672628) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 7674737332057157451802) (lf 128106595147913) (lf 128106595147913)) (lf 135255098540210)) (node (node (lf 1695883) (lf 9060614240) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1053967664244621376) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 127555698245674) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 118207768879251) (lf 117657945636950) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 747672310840082440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 794653) (lf 3342663)) (node (node (lf 14966579351) (lf 126450682822684) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 891813890684928012) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 3383707))) (node (node (node (lf 1122313) (lf 102263641866298) (lf 1122313) (lf 1122313)) (node (lf 15637881009) (lf 98964100350004) (lf 15637881009) (lf 15637881009)) (node (lf 14698504387) (lf 7674737335355692335136) (lf 14698504387) (lf 14698504387)) (lf 2023663)) (node (node (lf 5436088337) (lf 10201071644) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 8486484176279750525014) (lf 16040452263) (lf 16040452263)) (node (lf 14094467220) (lf 127556637884486) (lf 14094467220) (lf 14094467220)) (lf 3227943)) (node (node (lf 101715631349909) (lf 10201530480) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 1044943974328483848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690018385) (lf 3277145)) (node (node (lf 1335331) (lf 1026940568519524380) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 101165002588180) (lf 125907571876035) (lf 125907571876035)) (lf 15638241481) (lf 125354526933003)))) (node (node (node (node (lf 1204357) (lf 125351036682251) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 8486313016404165951532) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 891795195497594902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856897103)) (node (node (lf 1663115) (lf 109960491696200) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 1026920778115612726) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 891802892078989348) (lf 6375989323) (lf 6375989323)) (lf 3383707)) (node (node (lf 10403094675) (lf 900819991233364022) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 1053968763756265568) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951430) (lf 8191291226307494019142) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522869)) (node (node (lf 18143888236557) (lf 1026919677798285340) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 8191020978444014092300) (lf 104466155389082) (lf 104466155389082)) (lf 15504007331) (lf 3359083))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8634058105779951190060) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 7231889373497756303386) (lf 48933166964745) (lf 48933166964745)) (lf 974947)) (node (node (lf 385031) (lf 1026940571136852058) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 7305766428382346068006) (lf 53331750412361) (lf 53331750412361)) (lf 3260687)) (node (node (lf 99516071190661) (lf 10201530432) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 6272586614173472079880) (lf 99517816152213) (lf 99517816152213)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 6375596059) (lf 963872580610506780) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 7453223273088327909388) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 3473779))) (node (node (node (lf 13221666949) (lf 100064618610742) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 1035926877187342388) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035209) (lf 7305658338692754096160) (lf 128107132035209) (lf 128107132035209)) (lf 8121147447)) (node (node (lf 1695903) (lf 1035953267949748324) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 8412679177889687191624) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 1044946175633473578) (lf 1761491) (lf 1761491)) (lf 3277083)) (node (node (lf 6715326495144419672198) (lf 1053962169773539418) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 936849886690279432) (lf 105015777091751) (lf 105015777091751)) (lf 105784551419033653416149022) (lf 3244363)) (node (node (lf 35736342749213) (lf 981894675969933340) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161600707) (lf 7305766414088694906892) (lf 14161600707) (lf 14161600707)) (lf 135805726941351) (lf 10201653276))) (node (node (node (lf 1188989885118226438) (lf 1053944576715079738) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1044936280432230564) (lf 8412553067204515938358) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8634058124478159274122) (lf 936836689329520672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1827007)) (node (node (lf 11879456909) (lf 125354526933020) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 117655798022230) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587207) (lf 130854232637528) (lf 48934106587207) (lf 48934106587207)) (lf 3162411)) (node (node (lf 828750302635278472) (lf 900814488306286620) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639157) (lf 127552476348424) (lf 12416639157) (lf 12416639157)) (lf 6510288929) (lf 3162463)) (node (node (lf 11208532131) (lf 119854821228572) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 6272586621870053474326) (lf 1646789) (lf 1646789)) (lf 1630363545429098570) (lf 94560953008139))))))
set_option maxRecDepth 524288 in
private def p28699 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b2217c075085d10a603a84289abb0f746ae4ac980e62b2273ac2f91c2539ce03881c902e2057a03fc583088e01fa738c5a1006d39be01e8e0381e2380c363c6a30fa61b1c09a4e6d81e2380a735c071039205bc0af4c7d85ae03d41e083068e1f0f0463e47018e1e1c02218c07508611cbe368872c8df71e0c39746e18dc21bea3b0c7330ec11b663e886d89cd3024407582b5008a028a733c1130295399604d81d31cb9398e03981c906c6057a6e5c1c901c5352e6e582949a8f02746a346bf80aa352a122c06b0489031e35f80c69cc301ac1a88de09cbf043425580e29cbb043472dc4ad01c51bce37980a68d971ea436541e38782078a366c6cd0fa21b1409a4e37812a383a35cc0c71c6e1ae272cc74d0d411ee63dc873f0e7a0f1a72bc6db0e9d39561c183749bc701cc22985d5085d1aee1e880c71bc61aea70fce1f03d137866f080c69b6f0b6c6db4e53821a391a3aec7d30eb9391e04e82e701c501f603380c70d721f44350807d000e36e26f1c7d30eba11aa3a8c0c71bc6053235ec0c70d721af43e887c10d421d44723841688ff027c23f4e518ec61322727c07305d2038a726c443099101fe03f8e4b9c2207a2721c1bd0126390a724c6370995391e004807c9c8b0d446e24e4382320d447074e418076029a71fc6a50e0538f624a806707a210f420c4dbd9b7a031a361c6c3018d38ee06386b90fa21a8403e4e3980ce0532712c57b1c4938de3e88763099538d635287669c671ae40634db99b7209123dec7d50f7a1922716c0671c591c4635287109c6303bc717c06700fd38b601f80789c5703bc16a8dc49c53019c6ea4ded8af6133a6e2c0671bda1e0c37d82430026001c6e24ded80ce1aa436a8dec9bc337841234dc7818e371c0f447058f061c126e7c09d1b9d1d1e3e087468eaf1ccc3ab46e18f061b82379c6f3018d389e35d80c68a4f031c29384c89c4b031c26785278a4e1ae2711c739078d388635286b08523025414847298faa1ca270fc6d10dd538763b687330d6d386e38287830d6937f604c80ff058a37f239cc7c70e711a4e349876c8ef71f543bd47c78f921f1a360c6c1018d1cd618a83348e4f0f0c39a87269c3336941994e17862a0cca70ac7270fae1f0c3384e13895e038a34bc0fb0d2d1ed606680d30f69383618a8e0c9b97031c6e587008dff1f4437f46f78f821bda708c6eb0d4b1f043524e0380d6380a707c069018e378c0a94e0d8666082c1c74e0b81220ad40534e098666381e6d286709c0b1c0438783089adb01446b64e03807a01e2700c3151b4f369c33846af8fa61aba386c70d061137fe1f484f29bfb01640574df1812a01ac0fe8df105261bd46fdc7d30e0137866f086f69bbb01ac6f846f38d721f4435646978132013c0574693818e1a5c361468b8de61bec34586930d421d546ee4df98d7a031a6eecddd00f937de06384190d7a37d63e087509be71bec3c187549be307f41224def87a2142420f4ded80f200140a54deb81460c1c357870f8fa61c3a6f4c09f1bcf12a40714de59bc6031a6efcddf018d1b463e086d09bc71b446f0c7c10d79377e35f8d6902951c5634987149bbb002420c4ddb81321ed26ecc7d10d99375e034803f01de375603c8db3818e36cc35046df8f521b7a6e0cdc10de5374e0dd814a9ba31f4437946db8fa61b6a6e7c20105551d363e8874c9b9b031c36d8dcb8fa61aea6e4c6e703c936f66de86c09b8f36cc37341978136065a369c6d30f521be26e2c14b00f2370e3668dc18fa21a826dfc7d30d8d356e04f8d5a9b7b090c6ddc6930df51e863ea87a09b731bec06386930d81066e04d819a9b6f07f4121419b824a066a6dac5f70b691c36063870d1b671f4435c47b580ae02ba34dc69b0f6936c620485b48e4b12f424447178136066a34ec69d0e49082e38b87268413082410586569b5f056c1bc4dad8cb619ba6c5cd8b0e4d36ae18a8da98ce6369e19a8da58f8a1c663ea87188ee313846ce46998f8e1a6439c83c28d3f1dc434f87c30ce5368e17e83c29b430c6c1a24d9f89c213d26cec3ff09e5366e09883349b3304c427a4d979abe00da39ac69f0e6936561e283570e6a1c863eb87208e2f1f5c38b4d93870a363a6c8c3130669363e18e8143068936362ab89869b171f5c3e14d898fae1dc2372c6e50e371f2438d4d87806200cc2d24d85841e0bcc1524d8385e20a8a6c0c2ef054935fe23d84889afb0e741d0809d04020bc41524d7b8a3214440974d79813e12c41ee847e9aef1bcc3e8870c9aeb19942924d73896e075c28c85749ae310ec5bb4d6f80ea10ac33484289adb01bc0818175011935ae3a98d698f521b4a6b3c42b1acb17342e986569ac70c741a14d6181ae036c01b4d5f8406081432b4d5d80ea12c42144d5b896611fa6acc4bb01c5355e32586510a4535562568d53839a15d26a8c49509991dfe3e8877e83eb032c06c81f083df07d406681ee9a9f12b426a45278fa21d8a290c5270c9a14826a6c4ab00ea11341ea842a9a9701bc083845b0119352611d8227006d351e17982a69a8b081c1514d438ce216ac6a0c7c50f1f1f543c74d3f825a065269ec65f0ce534ee27184e5006d34e6181863c9a6f0c641d3838c9593081c177825295872b0c296852f158d2b0e561853115912a1669b8a850a622a2269bc52d0a5e2a1a69ac303056d) (q (ReplayFast.packedGroup 6 0x3dd608580fd173538162fe8e049ee714f42354f718bc2094a7b7c3d509153db617583be9ed737b43584f699c42028a7b3c04b02693d9604e82f101c51b1e22286c700f53d8e09583950ad21c5a7b0c11302322e127afc12b0e2d3d7632a84f49eb71a8c35787a48ea301a43a84e3f9c7e0a427acc2b11eaf07f41484f5580c200da7a9c59d1ea319ac32b470185a60c1c380829085270b4c0fd82af05253d3e0e7812502cd3d062588f409bcb06d46f281509e9b07441cb82f1077d3d2e1cb8d829e9316242d54f4784520d0a7a2c4e70a953d0e08f81929e830f742154f3f8c9a13ca79ec71f06653cee1ff84fa9e730c741d04f3789c213e279ac40909f13cce26f84f69e63137c27a4f2f881213ea796c40109f53cae18d83469e5311ec2a74f27881216ea792c29d07413c8e23d85489e4319b40ad85229e3f022c2324f1d8e821d9278dc4e109e53c662cc8597006d233e2708548904b20944674603812e02543014f178e720f1278ac30305713c4e20484f29e230a743084f0f8b2a16da786c29d07353c2e18a83909e1308041524f07812e025478148258aae2092782c7c70f453c0e2c586049e0319943444eff80d61d546fa8dbb1bf2003c1224efd812e12843ad4efb813203f40714ef9821607c277bc6af0e9d3bd60e38e9c9de707340858e5a9de301a428487bb1ad6054a777cdd90d593bb60d380a29dd7166c3074ee988323b9e72c807a9cd704947354ee5804a06522b3c5671dc7139c2a44ee1839e04940c94e9d8a8634fa706c0a31d3a07926f9c38302cd36fe0e08351029504de6f982db03fa00f473681130d421a8c6e886ff1b7e36dc14a83511c1a04da76fc18102bd3a661ea85191d313b760768047014d3b6e0c98197025a152276cc6af014d381615781fb1c0936f6049806b05c206f46de4ed7839207ca738c5a31ce117762eb85dd0cad3b56270854e9da7169432b4ed187c20f7c32b4d4b812a0b741c58d4a9d9f37041224ecd895610aa765c4df09e53b262ae81e49d8f07e47168dc104853b1618d83429d8712dc2184ec1889e10aa75fc4990eb53af607f8dda9d7701c40ea80e286f700ec221837b00f505b60b681469d73075c0af4eb7833e02926e4cdd91b913ad62ca85b49b9701c46e54eb381ce00ec03c4eb18a6e0632757c2eb03b23972756c1d91ab13aae2cd86149d53137c6ce4ea78b061322752c3cb082d3a8e08e81669ceb07540388e749d4316fc2154e9f82c200cc2144e9d8d5e1ba2324c45305090f4e1e986489ab30be46ac4e9b9c6a1322708ce1103c93a6625b84289bdf03d40d380431bdd3a5e1bd8078871b0c541c64def856237ba74ac1a302693a4e25584289d230ccc38c873707853a3e2c181e483d705c40f54e8d83ba05e2745c4471c5d1b160a68dd90d893a2628481529d0f1d6c6e44e858d961a42741c6150b2a168c11e4e8187aa10c273fc1fd1ba21bfc1218295069a38ca73ec4fd0b7e10c20c4c389031139ee6af823c9cf31a9403d4e678ec61f42731c4b907aa10aa6f0c0f1088e378272fc5b3050937ce07882d3055e37ca726c3cb0831390e25584309c83075408e815e9c7319f43094e0585a638141494e3387120efa715c6a51c5d386e35280789be707ec01f82931c7e01e26f8c03d0d8e01e26f7c0a31c360a4a6f6c6c902690f661ed83d90cad37ae0df875a9bc318dc24d84ca9baf072c0f54d7181d6011415a8d7086f71a8c35780a486e70dcc327837a9b7337cc20c407f80ce01fa6b8c0911bd51bce04886f29acf01ac6dc47d780d637823eac0751acd1a2e036868a8fa706d46eb47d181e639323e4c4991bd91f0625385648f7f0b8472147bb893e37ba3dbc1b51ccd1eb603a8e5e8f5706d471c47a9836a38aa3d2c0911c811e7e16d8df08f3b111c6b8407980ce01e203dc06700f506260498188848701ac12140a78122029a149c0950525062e049818a831b024c0c6441b80da106a20cc06d0831028e04880a288db025c236441780da105a20fc06d083d1076036841c849301ac124424780d6091a0a9c06902a50536034814c829f01a40a7415180d205420a5c069029511ae04b846a88df025c23740a581220292054c09101510a5604a829488e3025c238479b82e2398a3c8c7c90f351e263e487908e0f1f54383468f8f821a3a3bac7c10ee91b263e086c88eb71f44719473f8fa21d6a39ec73f0e791c7e39f871e8e171cfc38547878f121e1a1e9c7b707a51e5e3db87a48f271edc3ce47598f6e1d623c2c7b70f251a563eb86948f071f5c3cf47818fae1e5a399c7330f591df639987848ef31ccc3bc476d8e661db23a5c7330e951dde3c187aa89bb1ea426e476f8f521e023a2c7a90eed1bb63d486ec8d1b1f4c34647418fa61d12378c7d30de119263df86488d2b1eec32445598efa156226ec76f09b90f4e3a083d280331a5400c46918d220062347c68f00311a3634680189b6f01ac6db4dd3823201a46e94de38956378a6c2c09d1b09360604e8d809b0702746c14e778216353a129c07304a50aae04e82aa8547027415142a5813a0a92153c09d054d351604e8d4485530274154442b80ea10aa0afc07102bd0596038816482cf01c40b3408d80de0232057c099015d058e038816282c301c40b04d3f813634fa0cac09b0329064e04d81928333026c0cc442d80ea) (ReplayFast.packedGroup 6 0x19bc3e287cb0f1e1a6c2d886630bde186431c88d68a0f01bc2838d2916fd141e68384c511b22cbc038806f1a522df459e889509e2348c4668c251156141c28586850cde01d403987c50f1e16c42f786570c560c4446887bd0b1610244644d238826344a616c439087a10cc6164d07898a1f6c597807500e201bc69784bd1a1a34a46928b7319ea348c60f827101e6342c13b8ce905aa223c63c81b50fa6391424d8d070d0e349a697c4c5199a34ba694c4c51a522362698c7c50e323642697c8d900ea3474694c52f1a27406c4554d0d80ea01cc6638d2f1989342e64f844719392fee69084471a492cbe597807500de2cc46668bf997f2111c5fd4ccd88664012597cb2f086640145fec43f087a2ff2597cf31165d2dae3378b358d2a1f0a599cb3508762cca597c06f00e22cbc2628b350a0a22aa2d8c3e90b0e16c42d488c88fbb1d4c6fa8d691bf200340a644c5898a10cc06d80cb09aa1f725b4c6510c96149244ac0db01b201bc27984df09c215d45be843716d51f7625f806f16d22de22f6c2e11c8913163ee843f0bda131425f843301b6032c039889509aa332c1388ca3007e07e413b8cef01e20b5403c8ec70d42342c6e88244985b401468947dd96d21f72417c557105d1f7625f84330fb917b625f84330bda208c3ee85310a5622cc612c6691849208e21980db019610fc26a8d2c8fbb036c065807509aa34722f6c5ed16d201d469245ed887210fc68b843f185a13142f6888f190517b621f84bf1a5a121c5f380e7090234a424e809700e633346988071184e01942f684130b861f7469986871a1917b62ab88228bd317b432585e8985b12fc21980db019601d461684d517f130b625f8433087e40145fe44c5897e10cc06d80cb098a2da6298852b203622ca262c4d519f112fe03a806f097e13145ae844719e923b60d38f6a90d321a461681a3177121a60d3819d175d1316434901b098a111c06d80d92022238e6cf857490d321a4447c177201921a62628447097e01d42c08c7890a7137c79a47f988f6183a3eec35105c23792262c4bf00ea01bc26285310b0614ac45987fd168a05dc79844c5897e01bc03a8b72897f10f421d806f16c2130c77288ed087619d43e7873d086a10f425f84c50ff21f74039807100de019459e8b5716d21024471838504ee09c41c1888f10a62d6c5a7886904320b541a8870d036a0f127d0c1f91ffd3b96037843d08762dfa5c0c3d108d52d9e0dd8fa090cf0364772468580e601bc5ab8071167a199c34086630d0a2e044338b66a037199461250198e320cca80bc5890b513ebe7d78674a02b08642d74f6b9ed60292447c8890986223a774c017000e3ba2809c04100f60fc61f887410d453bde77b80a490cf0d44433501180ea01bc5be843d1a451fe63f884c30ff13dee71686a104821d6a748c3131d2134be03a807300de10ec2238b529a3f3cf47a44b8180ea01bc5c085c316e5342e03a8071184634741a885c31a161a1c69747e58fe21f9429587e8984b01d40388f7a912b01c403a852101b6032c26a8d2b184a347c21f85051129403e12486d302a5403606c80cb03d931d61a88c74a01701cc03883b506460df2804c07500e6401e2c985eaa00b036c06584d4a0071a9c3a9843d2003105c004807a9fff0b546b3468b8d1609126cac1bb037a36527fec6510caa08427fdc2ab06460e727fcc3cb086e105a7fbc9ef0a5a28027fac1f91fe70b8c1224ff1899239e673c87669fdf013c07d808c8053008c014802f006a13de69d84f69fdb12547f5c46b07de1d1c3af4fe99ac210aa7f3c4b90855185e2cd86169fcb150c38b4fe38a7a06327f0c1c505ca0eba7efc1bb0232054a7eec0fd015d3f6e27483e50cad3f660b481609faf0b6c1244fd5825214540b34fd38382054a2b3c4730acd3f46207805d0b753f3e78b86749f9b01c40b0802b01c53f2e3e2878f0b513f2626f866d0cad390e2318e4308c93f1e2c585a89f8b139c2a48f410a510cde7e287850b5618fc32286711b4a0cda7e2c71d0f960cdc7e1c6410ce13f060e58f649f7f11ec2474fb58b263ed27dec321027a0d22203c61b0b1e17fa1fbc3f7080e00da755c09f013a3aaa7ddcca5196617f465e4fb98b1616ac79ecf3d0f293ede2c38d429d9f08a41a548dd9d9e01ea462c8dd1daa154c4624fb58be216d27d9c2b517953ec604f809b0a992fc611885b697d72fc45f5819f17213ebe3e287190e692fbe38d8e1697d3162c2d54bb5813a2fa45da819f03462fba5dacbe9013202745c6819d17693b5604f809b1da92fa604c809d01362eac61481a717d13eb611482cc9037197c1ab86730d3a1f3a40cc02b01a6059c7d6881b1032155c45c481b8aaa206a246c4d50919206e2a9881a9f5b027c04d84e70a9d3d6e01d8f5b00f52fde5fb8c5103462f6a7d5c20d041e195a7d4c657041e0e827d3c09505a61b02760c3d51d813e9625083d10b86107a7d1c5c308393e8608c87509f3f3d1423f4f9d812e127c3ad4f9b85c207146fc4f99827e0d2a7cbc5770ac53e560e8839703253e4e08481cb01c53e4608481cd01c53e3e25c842e9f1b0b9c15f820105453e2e029808c9f1316bc7c3cd410ce13dde0388f769f0b3d94071809b07413e0e78286009f0318ec7bfc69b0f953df678b8d3c9ef7137c2924f799dce105a7bbc0750a41))) (q (q (ReplayFast.packedGroup 6 0x33346128ccb112609dc6778e6d0d4237646df83c488d310cc06d80cb09aa406c00d83d3087a10fc0bb813101b60364234850911c634aa234c17707a6006c21e803d087e044c098807100de22ac3f4867502f21f340ee87870b0a04dc2ab86cc87a7006c0bb813107a614147988bfc87a707d4219900500de05dc098807102f22d245bc84bf0fe10d4e32884f4826f070c032c5090299009e39c8674803705dc0388027003601bc098817d2019009e362817700ea04dc1a9802719d2111c6738ceb00ea121c5e980e7007a0194351807880cb039c03a8071182a01cc655803d004a1abc05280a704e2068c6498c4905662dcc6688ec71f2a0d44672402788660d4c00d81770d8a01d40138065090e343416a8e6d0d4237441388d0b03f209142df84090bf1019603a8064804f036403a80271df22fea013c0f1007a01d41e98d0d1cda1a843518dd90d5e09c40138be1088e2f8a1e9c0d91df1009e03a8027014a029c0d18e0b055a0ac41e98c2f1e9632321e9c07500e2302c64d81131b7d0d4e5968176869f0c0c1e3413784ee01d4219900517f501965fd84871a45006e03a806518d6006c633807504ee31ea00dc17700ea01c40328c07022601cc62f86c501b2009473682d50d421bfc6ec8dbf18e604dc00d8bb910d23e540c98c6507123d6200dc1770d8a019403a8c6b00e6317c73686a10d461bc46e882d5007a10cc065801b015e31ec039807518be0d3c1388c5a869f0ab40fc821d048a169c2df85f8826f01d40388c07022601cc7378c5e80cb1b1403a8071199a019409b834f036a30742238c1e869f1b140bb803d00ea01cc038834f198a307467381131c050d3e362817701de00f425f8b70826f019436280ef02ee00f403a8071026e12fc1a7869f182d0d3e09b84bf0d8a01940bb80ef007a1a7c03a807104ee308209bc065199a1b140bb807100ea307408980ef1be1019666686c502ee03bc06c80cb00ea01cc03880250036069c0ce8065198a30745f08c57036a02bc0c982ad071204dc6fe82c1193a336c71681f905b638fa09bc02501b2064c1c4807100ea30740398cc519ce2dcc7368e450d42341437f8f951eae336a032c177034e1b140778075019601cc03880650036110c5a08137182e303c5d28c19184202bc24282ad04ee306c60a8b73012e125473686a10d521d6c38a81df83be0c1a09bc02501b205dc36284431682064c0d38075019601cc00d813719622f1c6608cc9015e09dc2428cab1986025c24a834f11520e5c6448cbf05ae1f4a1a7c27704e20b1a09bc1b502ee044c01286c508862d040ce81a701de00f403a806510462f5c5f2827717a62dcc73687a91c8a1a843518353069e2f7c6ec8f950f562f3404a813710ce1d6c26d84690b220f4a411c0d9004a065466686c502ee032c00d80af16de37f41608823088601d461b8c4d090a09dc5ba8ca119ba025c59c4c4d888601d413b8d10986f01d424c849516ea12142a28d0e96eb01d413b8d1a96df2dd45b980d9004a06542218075090a1514687857b09321f6c5b74b7596e6036401281b50326111c077807516ea2dbc24a8d1896eb025404b8cd9072e39146814b7380ea009416a82e105b633947ca8cd096df06d4077803d00ca37525a0c19d01de01d4039807100ca21a461b8c4d1802314c62c81b5090a315413b8097092a312473682d51b652ce616d87d28d3f06d45b8450d8cba1a7c2864b2d826213ea362c17716e61b1225fc57b097d205e0d388169153032c00d82c3015d219e04a81fd0d19205e07480a48d8b01bc03a813101b200946cf86c5032a2d02362c06f00ea01c459c81311b3e1b14596811301b606ec0a686cf0db6219c40b8f31115213ec0c2848516de3f8c6a98b74902f3cc440b486780de01d40388131168a05e40ce87de8d8b01bc03a80711672044c4338b4103761b140218e9499eb198c80448ed808603a44764b7380de01d467a8b729a3b194427c4cf58a5614bc46c4c2d86a21ea25b8ce1100f12cc63e58674912b0d343eb488f8d460ad476c47e58d2613323ecc28b1a6d131632a864f0a5105de2628895199a208c59887d9111e1f9406c80cb185a05dc0f947e5911e156c7bb843300de10ec28087e5115605dc67a488f80ea01bc2ad8f7700e22dc45b98b390aee140c45547d99046156c7bb807500e21f644478447183a140c5fec8b30a6222aa447c07517f634340388d1d19d2307c24c82d504e2342c4478c790af61f6c3e947d98ab63ddc0398071087e10f46658c2319de128c03281c30a121f645fcc0f105aa1d6c3a886a1000a01e2599c6a100f12cc603a8b3117fa2fe2598c07500de2ccc5984cf58af22d1a44ac43301b6032c44a84d5104533ce666882380ea208c679843f087a33e2679ccf5088e33ca44acccd112930960378b7d184a10ec5bd4d239a2211146924d07887210fc68b4b7d887e2df2616c55b1eee01c40378b4916f22cf42bd85091155225617e807500de09dc616879d1a0e22545b84d07887e2dea616cc2516fa2252612c06f16fd2df621e8d2c96ef07f46b34b5f85b63772597c62b1dd5225603a8bfb04ee339c2238ce8904701d40378b5d16c210ec5af4685856a1c322d8cb77086e2db2285c65f1c0e3642283c6672015131668384c511b201d40398507087a10fc6168d23119a208c61288ab0cba) (ReplayFast.packedGroup 6 0x2536296894ca0c334ec82fc3f909f14176110822f006d416e335824f0b3a10842f5503b8cda40ea82cc7070e6d415e2748f52a0ab38742644cd1884a3342598c785166112fe16984be96d7197c5b546018512186430050538cde35045f45051895a15d22afc0c70ede157a455c3231156301a827c467091541362c586009f533ea47d1504b84323ee23dcc7b90c7934c62688d30a0933b442184a218cba2882823c4e91bdd1c962338724a08b13a432b504388ce41061f48488a07f0c0c31d503d849a17aa81dc3831b5d40e60fd868f0e060a422dcc5930b7140de33584250bd53d462c98f50a06b08cc2de503386061a627c1cf830ce140c611f83130cbe0d52246c099013e032406b848ca05f407c1cd502d8b32088c2dd4a638a5a298a815c58f0c361802814c39d073e027480f5027813602741cf49418a5a14c44a0502589be37ba811c9450a5e253a810c0d10ae9407e194832b006d40762618d389b033604247501b86060f0a80cc65d0cbe2a2260fc39b183e195a80ac66b049e164c2f985e69b37135c3238d9a9daf19ac76b50118bd6179c806c4b90851366e6cd84f8a0170c8c1da839ca0130a24802c323076a0e6a801c30309862f8a5a0c66316813ffe01b8329168136166c283389fe7350c3e2864520313fc610c833702623e247f6c3e909f53e2610c8f89202a3cf63208f3c9ddb19442794a03940629ce2ab8eec94072c242aa8a029347268c2ab8a72936f155c4db4ae38a5a14c45714a178aae285a7f2c48509f53f8e3358fd98b3e195a7ebcfd7161a15545034fd78aa63f2e2ab89fe915722ac1cd4fb5881612427d1c3a1073a0bc4152499b933626764ce855514d9266e2a9855713353e6e54b85531521274e4e8855313a53e5e1918fc89f27194c1cd4f878a5e2be27bec4f307d23bc27bbcd410cdd3dc60988d908b6f166411185b69ed319a432b4f59870639b27abc3e9026213e24d3ca770aae269a7a1c0f51f413cd60988d9e9e3b19ac5a04f0b89c23c16030805d09f11a6634c86709df30c8c1d14ef19f0e3f1a776c55313f52dae1898b6a9cdb093c7364ee985120b323c0c7810f853b962c4865b1a85368e1d28da29dbf19ac1bc4e0b9c1634f270cc3131c3219ca76cc4e71e413b5e1278e549d3b196c3384e9586260cca737c4b501c539b63358c069c7f0bf416343e587ca1692711c4ef0322152a708c3231ea538361cd81d10329382e1898e189c070f8c0968d6108fd37c624084a909e6138c270847e9bdf199432b4de5895213526eec1e112c9369633485ee950319d43e287190e6a0cd41898a809b0b369433a4d8188fe12a4248494792ca14c44a34d5983c2240a6a5c11f028d2bf6298852f15f935161d38f7c9107006c44148a38036228a699c3a506a934c626980e29a5f13a401b4d2b9c4619ca3d7c7830f5d34a632f86709a4f0f9423f4d23876a199c3444bfb896a0bcc5fd4d1b8cc617ba5fdc2ab006a11fa203c65b17f6101a68cc4011f6934461bb8d0f839e343609281949a17386433a4027804e0f1a683c0370656341627586568d7303e435c4d03884a2e92105cf0b0416385a679c4130b8933ae2f985b699cf1c7c19a4ce59a6234f266ec40d047216ea66dc7291a6d211e00d884699b308b42de46e58dca0ce2668c5f50bd1081e10382ef05553336228828099930c341674cc381e63fc2660c0e91c1932fe0eb8ede995706f46a5407f81e601fa459c4b511653286079900299370f347f64c9380d63e6a646c0ef03c9322624c8f9698f707647b14c7383863bc2635c2d31bdd2dce04c8b7298cf042476b4c65808a382a433c06b10cd317e6838d2298b706fc7f14c59894a3e8a62bc0ed0149314e1758f92989b010c776437b81da0dea3e4c0f70f911f060e287c08f7701b43dd4b35892a2cd2624c1d30b091ff607f87fc902f010c40b4c3783923f62617c2f71ee130960e68ef88f6f01a43db47a581ce1e92611c31d07352dd60e98b749843074c74e4c1f8c12361260ec2ef1a8921ee60c887a9837170c3454c19812602547854c1589760bcc0714c0b84320aea603c32306e92ff635e800300223de25fdcf050ce52f9632985ea97c718f47bf867497c319541bc4bdf9b8601ea5ebc31d07392f4e1e5841a979b0594751818097930abc63e4bc7896a0bcc30586348d173ba43454bb983fa3f5a5d2c66509ce15a428f4b7d8ad23d125bcc3a1057e35f23cecb7916f61e745bf4b7996fa2fea454c03b11512dd60968fe496e701bc07d8d5896e307e4170824296df074c7a14b418cae0f6459dc59f006d2ce61ea8e92966b0f3423548e38b9e3f9a459c60b1f3d117e083845f011922ae1038d809153039c7b48078912707441cb82f106c20efa434c5a108f2183a0ffc1ff04a5208e14e82c68de31bc437a47fd8582016c05747e987de3c7426447cd80aa1174046478b8cb616247e586708f0f162459a867082ef170c7f9401b80e210cc00d81770f0e10fc21e900518451e1e038806f167a10ec6668b3a8e73152c23f46cd8dea090a362c6f504891a7e0d481e48b231a6433a45858a8a065226dc1b501ea1d4225fc2910e0a3e9a234c34d1e990f4e0488097179105de00d846902ee156c2848f77116505de00d846911b20f4c21f8177087a044c679813100e601c403787fd02f207742c2878b0e7a)) (q (ReplayFast.packedGroup 6 0x43d61708246a1e711dc1f350858c9a4212623c0950126311a60dc4a518350fc602083cd07e243c6073807aa1df06dc07b86c2a1db0bcc15550eb895610ba393cd37074e1c9a874c24f04fd2ede5db819d175936e60fe84a51b7130ae0d18c2a83eb07d431e50e7807e01ea389c6ed0e2543960188146a1c300ec05150ab82320532838d083028d3fe67d582a29db707441cb8eda9fe71bbc602c76d09911c46388830698030b5c6e34b37966e301421f8c009eff113459c416d823a05b27bdc319071d3cf60e981929e23075c0b24f0f812a024c5d5470183f60abc3804eef85b61b1270fc1b51c3e052a771c74b0d6d3a3e07b8e8e9bfb37f416082109d4f04948554e8989620f742184e5b9dfe1064724c0111c77005c6b34e1988763a9a675c59319d5219e253862886b301a403583588d8b219c3624e098592379e7f7827c9b5b07540b24da982860d2a6a0cd410c7e3cf26a0cff30ce134ae24a84ca9a2734ec2794cf58e3e385a64dc4eb0a491e5e2c587850f2e43842d54c2780c2428260bc5691dc5304629e8c34981f071c04d810b1bcd2d7607c8e4896b3019c71d4b3d8386140c84f48d989463fe246bc10700de076472d48d1813a0bbc07148cd893a0f4420b48c9889a3a62363c03d0d8d22de0e18e8891370f2c21b83ee8f6f205c77787b6911317dc787485f8b2a1842426c0f100f520be0988f3690131a9c03d47f18b363c423efc82f01b51c8e1d387228fb7036c2ab87de8fa712940fc8db88e470c541c7461f8bf618d22e0c5571011036e06d8d128a0f139c2b4852883eb3dfc33840db80e6036c466807511b2006c44d85f50bd207d4464865d00de18ac46890711de107d606d88cd0be633d206dc8d90cba141c42f85c1109a19c43e7873d0f961a6c18981f501b61f6c039806f1c12084c14082fd11120f1c46b869907520d4431d8b590c3e1f4a2e0c0db0fe207d446c807500e601bc1c28283042608c465d8cf7119214142e08b308a0f141c1c187f08a0f07d446c865d00e601c4037828506e60bf41d28699111107d60fa885f11b2197400d889b0bee23243918507109921de18a86948e4701cc038837f0636199c1bc450791b219c43e2878f0b1216a41f487c30a0e21dc29cc719062a366c34a41f591b21974038806f0fe214e41c28671109a1f141898719066a04c40fa81788a7314e446c865d00e601bc13e82fd11b201d4039806f003619c444d87c50f9617dc3c7869b11ae23247a4863b0f1618f430f804d19862d442e18b5c8a73236432e8213003619c444d87c50bee1e3c7a488c889ff14e464d44159e9235046d640db91b201d403880db0fe2197460b8383070a217c426831309fe04c46cf841509b222da27fc7f100e201d460b8385109a0e0c42f83131b4e236206dc8d90cba1c8c3f88383070a217c426831301b613fc20a81311b4d105600d889b11b201d403984f51e5a193432888c90f0e23342fa85ea81b71c8c3f88385109a0e0c42f83131112006c44d80db11b219743ed807100de2cf470c881b1b520eac0988179184e07742fa8d2b119a03c420a8f7a8e471fc434ec07100de07d40bf40db80e601c460687f100e201d40398c0f11b2197427e80db01b20e0c1c2885f109a0c4c1ac87230d3a1c643e783350ce604c42808d9f0aea3042871c5091ef10d5618c83a706a94386826821305120b1a7fdc2f31f563fea650c4971941416e2fa905a97f7182c5fd4b7383b22dca632c0eb18c931360748c4c986f047461b4f7b80d63dea6efc0691bbd36560d98d949cff0b6c73f47dd80d21f726dcc5c31b7205da86fc1b5213d4376221804100f5436e37c86a700f2001c1224f79994210f46b487ab002a00147bc405380a6365a86cc0510119435e36187330c5143562da85b707ed434e0858e12a1a308a46b14f179e2e19c2867c4730a912fc62c98bf0a19b184460e85eea197026404f848ea193317c5bf50c782ba149484c8522a18b05741bc50c386ee095c1be50c1a112423285fc15506f142f61d383c2a17719ac1279010a1731fd429887e6a16f092c10850b58db61a8a2efc5df0cad42ce1938716a16313a41f350458cda4112857c31b1ea50ade14582b69f670abc1e14d058cd23412667c09b013a0e82645cccf1f66322a850c09f214142b617382a6a157073c0b04c57808e315a854c2010551429e18e8344a14b073c092815ea147074438b50a187ae00da398c6250e661cc284fc1130299427617882aaa1370de41ba81d502c1426625b842a96cf14245b3509788ee122284ac66b2112195a811c113036a1d424a0c9412045424e1bc90918252195a847d08906e942363368d04a1170c7c1908036a1130c94193803697f301ac5fc50879f7a0d2418f80369b5f19b427583270cad2f6e3368dae96c3056c1b948a996c222a45ed50858caa0dd25fec06d17f9420e09081230cad420618a831314f932ae0fe8caaa0ff1a0c32b4fb98b1608646a186411f7141f632a84f28a3f149475c851ea0f718dc3f2507987aa10b22ffc58b0bfd3e2e1428f8b04fd41de82e8342a0eb0fa43c54cf38c3633ca839c52d12a141c61f48462a0df0fe42794f3d9e7a16aa836c65109c64042835c6690cae2cee2ce8b3aa07b167c81e506989c6417a833cfe3006d2cc659885aaa0cb0c0c69c8581078d418e1da86671155) (ReplayFast.packedGroup 6 0x10fc5ce47038e062e1c0b881ee8e0706c40d981b9036e2e145cf8b93214a3d3c0b984fd0a322cac5ce8b97087e1c0c6fa86a520011c0e4498b8d0e0636e45c582f504ae09745c48b8f077e07ec1578389052136e67a7851911262e345cb90a502e62cac5ce843f09fa36e4773c687174536e66dc8c5900123b9a8a2c177172d450e13d8b908f4f0b9424d8429085613f428c85bf173e2e740e2862719121dbc3d3514182e62e4289fc5c30796129420f4beb889e238a042c08508c9172674e87810b912ede5db8beaa27b144428b82088b9316242e4513b8a3a195a89cc4e71e4544de33685229cf30e2c14a4d2b81e639e46955135836a14140a84f5b81ce3d6a899cd2b0bfa1d943ae846c9d9306ec6b486df0dda0534764818aa26303cc2238e79099d31d63a887dd002a105a631c3a103a20e6a604cc0918ea318a897c12b032544b608390d8a25741741a3512989be3da26f9c1811be605e2893c3811e55153e04f809d01360e8c32a854e976b0a2c1818726905b20b44758bb49a7b34f46c58d369f5b026404e8faca24b1024865512388063b2a45fc8bf0aaa2082890c099013a0b2a88fc3e91d95447604c809d0599185e04f809d0c2d446e32786530bc9035606a80d3077d2f963278be49df3027404d83b51df144660cf81e49e73027404d8f389caf1eec72b8c5a91d72104475828b1101445e01a8033065934762048d1d1e4d444e3318fd899cf3f1c77887950c82339a885c65d21a1441601984ed1e7b153c79e8548a1af02ac16682cf053204347da8036a1a33ddc7e350bda17a2ab42ab89c0a17b15542a989c293a7274c2ab8555159540a67dc8299205d3ee601b819120513e261fc8477091d08962cc82251e4d3e0e11482c69eaf0c5c09983349e2f17d46ae4ef79c421e92762cdc3029d3a7e089814e9c7f197c7038e949c2b19141994d358e9a1dca686c04d12cd336e72c88cc99a309846d24c9d892e132260fc0ed1dee233244dc1c1213d1fd607990dc8fe7197c78b47ef8096226a3cbc66b06f91e362c7861b1f051e0e1cc8c21183d15062cd811b8c561842026c9350a8225a431585bf221a25944b5804d12da166c30882890f0624343f8892f02360dfc3c6892319b61cda08dc54112d218ac2df910d12ca25ac026896d0b361e0c48687f1125e246c1c3824f220617d44a287970f8a19d433891050c7e046a3cbc54112d218ac2df910d12ca25ac026896d0b3618441448783121a1fc449783150e321ca439a8391034a23f23c6c37f0452248c362865f1c291e0e3f787f31fe2246c1bf8923126a197c18186710f961f3c34d873d069e34e431d83c3036e03dc24d83a921ad1506886896512da01342a0837f1246197c7c48ef08d8b0e9c69b83c3051238fa2a0d10d12ca162c4b6804d12360e1c7dc824f121a1e0c49786c50f0a15042d483e90f1a1f143e187190e6a04c429c84f90cba137c4a7478d8cea19c464e865d128a33444a74783923644344b2804d12da3ee44868387049e198c1da832320160df4753878d0ce219043c18d230a821c7488383348f07073c3c1478da0160c8c1278663076a0df40e78ea70f96150469187838ad23432362c71d0d89150634d896b221a259430c862b0c7625a417e8796809b01344b643e387c6150423f404d8cc61fd406d804d12d2166c31586111dd61e0c48d878d12460c6c32b83e31d8a368402e8201210600da3c6c783123601344b4862b0b3618444b589350cbe0a2433887c50e0e1ca469b892f053a358c48682131a691e0e02689690c56166c3088289221a25943c1892322163fc43e2890d0e520a744978d3712691e0e02689690c56166c3088289221a25947f8890d053a24bc3c183a5071a1cac38d91128f07093c315859b1d3e0dca08dc9450f061f1433a878d0f2a1c7c08d478d8b520fa464e47838f1e1c642d48f570e690136026878d123501363c1890d21a201323c6c04d221a25943c6858b1246442c32f83130f8a1f0c77886950e323bb61f48d9a809b44344b2858b125e013448d8eed1246442c32f87c50f8641f677883e90a713bb688689650cc642f4127907d1f8e0fa4776911586ea0de40ea90931f92058283ecfc707d241f2889c7c702353a7e33185e70bde1a242fa8519096e075c74f50bd809a246c49787950f0a1c7c362c7cb02371cd433881310cba3cc44a7404d8f062434026892306363d1a026c92f221a25942c585bf22261e147e385ab042601341a189350632197c1d386710f8a1f0c3e787290f7a1c8439e8d371ef60f3c1aa90bd05a607f408d86c4a227197c3e586708f071e0c7c4c3e911fa39b62aa8f1b12b51e361da8e6c8f0744344b28fc70f1a1e0c2c58f89125e0a2c302846711fa15544ad911189c213d4887c54f16de15227c4d10d12ca1fd406d88fd0aaa256c2708f1b09ea0fe4205901f168204f47c4891a993b44142794b4d969a10fc64e510d8be6164c6d8510b9a52248a884c10303d942f618d831d124642f4497510782623cc2860d0c1006d441621984df1281440e331862b0bcd3c768448f1c83cf15ec0f3510180ce03c416980c69ae30f0416b8d708e231c4471650ff89be19b40ad85249e43137c79050f79e6230ae02f84f2976f43dc6158bb6a1fb126c5ae50fb823e048c2a550f986fe3b12869c09d05e6434a87bc1a7176d)))) (q (q (q (ReplayFast.packedGroup 6 0x3222032cb9d08b22e6c24b9149171614140328b87193a071c0e58b2b170a2e4c07987be80cb11645cd843b092e03dc2c18065180a1b5a032d149171644d40328eb088b32e8422c9143165511668a48b8b00d606c45d088b31726072c0ea81d103b22e1c5c18b851ec22e7c077809308b2464c5cb8dd3237635a43d58b9109fa09dc59c8b8f172a0b540208dd4a3772e844598b9303b22e7c0ea8b8303a23d840e58b8701de11648c98b971ba62e140499149171601ac0d886a71c5a2e248dd80c69ba7129c24f8ba31ba62e628ddd14917160b548e3519391662e4c0e88b850126072c5c380ef03b22e7c0ea8b831ec22e848a48b8b0362128c284813717f235a45c786a71c5a473222cc43308b2114c5ca8b9700822f7c09b48b3974222cc8c94dd387ba238a459cdd3170607245c380ef03ae2e7c0d883c1116607a42bc8b9c9167374c5c181c9170e03bc0e78b850126075c5cf914917160b8403581b10dd21b9c3768dfb0eb6436c8dd84a30b7e2e8c4598b969ba745245c5835105c22e848e58dd3170e03bc6168ec7239147361368b88a3971b546dd914917160d445d081b10bda2dc407891c99712471e1368b8ea38b370c71751b9a2922e2c03581b11baa024c5c281cf03a246e28e1cfab055547062cd860b0bcd46fe8a48b8b0362075c0ec8b83237b17b45c951bb816e03148a48b8b0362129c5cf81d703b246e67228b929d630d445c94e79855611fc1c48eb0916702dc0629149171606c406f855b093e2e641ee8e891c8a073c5c28f9f116617ec5c681fd1cf146de07891b280cb06c40ea81d103b22e0c7b08065173d374e0e481c71ba546d60ea81d11ba7374c5c15169a2d22e4a5e9cbd3172946ce64e8b2aa3631dbc3a951af84ca2e2a8d6d195165546ae8d38b8ea29345245d04dd39ba62e128d4ce2d1711469e12e8b90a34b140c5ce51a381e62d628d0c4b90861467e0ea8166a33b0b5c1728b8f174604342578e4ea33704246e55199892a0f34236519788ae2e828cac2631721464e5c7919184ee2e428c7c38b03191e9e5d18637093603e42df82d101c213f421287a7170601a40e0801317160bbc5c68fa70eee189a009c1c100d20d448078df91c1e1bdc0098248a01f0034007900e9aef18dc07c82d105ea0bc45c58b8d22ae2e245af8d7722e11e9e21387a6a31b0b4417482eb17162e4c0fe835104921b4c7ef46b98c6e1ae28c5c50921231a1c5cf4fd5824e42426e0c105165600fc0868b9b01ca03340628495092e126424d8b99172e2e7c5d183dd0a32403474484331faa17841a68b8b0486370403d5189892a125c24c8b99172e2e7c89e8e8882f313f45c38b9d02f2160c28c8b9f093206e42b1429185a60abc71982909b7b36f459551878ba22e828c2c519173d389624c8e24a30710cc0728b9b020e38bc595517d9722095c5c451798bf60aaa8aad155171144fe7d2913f22b345645cc47558ea61d546b48dbb029a45060098244a1eb01bc08280e299272e7c8b68b9f20021d3404180e5082e00440048b9100f60d8c1b086a51716324c5c9508f836e0b5c3ad4df3812a0b746fc4083810637cc729c1711721056616a82db171e394c5c6408382de020c0ac8b9a810705cc0ad8071092e125424d8b9717322e8c04f83dd1d1235748bc866b0bc2020c8474df383020d8c5c58b2b02b60d3405b8493173a06041b3835d06c22e4c0ac8b9b092e111c5cb8e2f20921a842df90f482b3056c0aa81592282041c6f9514182b60564038834d173a4504595818106c60d9c1ae8b8b22fa2e5c76891819d2645fe2298ba0a1eb374487a517d816e0314249843f093a12945cc8ba3013e038c1798b8d03fa45ee1218dc11c5d45e6249809f092e126424d8b97173e2e8c1ee8429010e3ab27e6cb9106c62e2a7aac3d91ea939ae0eb8160993b450c5d0416583f20b5424b806d01f212ec25a8b9f1732025c0b28b87037215ec3ad876322e632720b2c097092e01b48b981650eaa37d46dd8df90486070c0df834d170639ac5c2416582ca2e826ded173171e03e401f807b0d421d348a58ba3097612d45cf8b9922da233246bc2af1719099e25188d7173d05961e8849d119a10640b28ba30b86099c5c5416589fa45e422f8b830392059222fc50517390596081816f02c23a9c0b28fcd003e2e141a682ed05f20bcc17b845f171e2e4c5c68b8b173603e40fe8dbca2f312ec8b68b9ea2ef03cc03d5175971e09d45c8517388762e728b8c2af061145be1b18b90a2db14045ce516ba0922e5a8b4c35f1721459e03586c31ace1d8400b8470a2cb034417882bf061d2dde04a8b76a2c72e348b0cf4d17092cce12387d71ba2000c5995157a2b6455a8afc5c3094a37d437b841922bb005c0bb515b81f20b8c21e8c1a8f3f0abc3cf48d7893a125c5cc8b9b013e235a8acc48117293d2e2a28d788e1b0b540358d670d821c340fb81fd0eee0ab45c686231e96360c2fd83931f45455e595915584de2e428a9c1c5037a2e7c2a28b84a2a31ddc3b547338e66189a46ec003001e23727eac1671faa049c2ee4e459c8a2e0a8a7c7031721452e5c782d901f210f460d8b8b2296453612b8b90a2972e3c21e849701f22e2401f807b0d561db45ae514984ca2e428a3c1d52002057c00f8b9d087610fc5cd8b2b08be2e82800cb911e9f05cc6dccb2b1127) (ReplayFast.packedGroup 6 0x1be436f83a5022200c45cf8f11173214f462d838b171a177c30485fb0cae11c41e88b970a3a4682788cb850e723b3603585fb0c1632ae6558b8c916722cc5cf84a3093e2e5c5cc8ec3a3423e7c89d48b3912a2e5c761849d1731225628c91a08df31b8c3e08125170a06f40ac8b8b00d6024c0948127016a00cc012802b00ca1a9c063849301c622cc5cf86f9092e12545cb8b990a32177474446f98066049c09486e30d4e04945c281bd012602d40ac8b8b00d61f04063802b004a019424980e311662e7c37c83a5006222545cb849d17323b0c2df8b5f171a182c2ef4ec38c6a38ee3038d318d02195a459c49909462e5c44ac5dd23063f9a3e0c02500560194072824101c612bc5cd46e3824a2e140ac8b8b004a00ac0328ba30dc6039412080e3173612ac25684a9172e2e7c5cc853d22da1f02433c5fb0bbe2e323e0cfa523621f02371cba3024a2e140de8159171601ac04980b51ede3fec0638df90ede37d437184fd10ce2e5c2e18e3b083d219e27e8125170a06f401980250056019428c8b9f173a32245cd8d311d991b8e0928b85012602d40de8159171601ac7fd86c30ec21b043bb8033112a2e7c37185c3172e2e84744842d226a2e642278b9b0a7a2cd45ca46e3816a219c2fd86e2912b3fec0198ec3172e2e440ac8b8b0b8601ac0928b85012602d40de8df90d4a37d444a8f1102e63d3c4598b2a912b05645c585c3024a2e1404980b5037a22527fdc127024a129c25284a1173e2e5c5cc8d7b1d113dbe3318f6e8dc704945c281bd074a05645c58127016a00c43714f6f8b7e2e8c0928b85037a0e940ac8b8b0252049c05a80310cae166c371c5df171a2ddc2f1c127024a00cc012802b00ca129c24d84a5173e2e6c5cb8d311af63a4a2efc39d055505668b78129024e00c41298159172e176e2ed85e30cad056609481270062094c05f8ba3024a2e1405a8159232a2cac37185df037e2e7c2568b9b16f3469c8a546e381e246aa318c471071245e22efc0bf232a2cac5d184a500da024c15f4159a35a00ac012806501c6039409481270062094c05f8ba3094a01b40928b85012602d40ac82bf9baa00fc8be41598056009403280e3037e06cc5cf8b871eea3e448a540b585a2056415f8ba3006202d42ef862b04a5177e05a91a7171e0b5c8b445d9806600c461785e10c0e0c9c2ec42bf857e02d22ecd08d23410dc61cb8b8482b302d40ac8ba3057f0b648d54159816a0b44088803102b212bc25c84bb096a2e6c5cb8b9f17320afc129834d22e60dc45c18509116e35ac4664371806202d416882bf04a60494094837106da2e4c7fd8f6e857f18c40acc0b505a2461c31a40bf8bb2177a05ac0b505a20444019801f004a00ac0328b8b05c60b8416a82db17462e4c5c78b8d02b22e6c05f8c5321ea2e1c59582bf0712407c1cb8b850dc62de45c486870c6a00fc5cf857b21c613bc23f8b991c5a42d462d50e3818a17745cb843d19851b8e5c582e117260b8c5d1909117160b6c5c682e31746182c5cc85fb05c22e4c15f8397170a0e2406281110a7a316c371876108dd0afe5c582d5171e019401582d1017e43d459582e1172600946298b8702b22e6c16d8b8d05c62e8c06280b5006600c41558609077e0c9c8468687233a18ac5cf812923422e0c8718b96817f2e2c1718ba3096a2e6425c8b9707a212ec5cf82db171a0b545c782e1172602fc05d82d1022200c431682a505560afc1c4839717122e140fc8c5b0dba1a3c01f91b282b30b8c5d18065095e05628cec6830c12195a8c9c76f0ac93e7e25a86071f3d45d606081c50e060d845c94c05886615dc24c82411809399e0338577093209043ad8e669c4b06e471251438082330a89ac4531d251cb624d84a509422e6c5cb8b99013e1eb21d6cb87036a0d3407280c9171e019403b810f17220d7c5c9919d07820eb439686a504ae46a27b7c2dd17193b2624d82e51bf1386624b8e189c270bb47094e6181de01ea70fc619082246442f447dd8fba105a6e9cb8b0bab17545d04dbf8d0e2e4a22ccdbb177101968d9806508b22e6c5efc4471739019622c8b9b0482019424c8b9f17be46fc5954bdf973a45245c584591736019424c8b9f03b22e4c0eb8b8306a207345c381d31ec209042c18ec91c3d019622c8b9b0362374c5c38065172607540e881d917063d845cf857b173a140c0a686d70ef214ca032c459173609040328bdf165636fc6e98b8722922e2c03581b105c2031c3768e611706075c5cf857b03d23b261e091749cc345245c58459173609046df81b105c239826dfc459173609048a48b8b012602ec5c281cf03a2074c5c18b93173e46940094bdf88b22e6c120914917163b240498003001a2e140e781d117062e4c5ef8dbe9d93374c5c38459173609040329149171606c48df807d173e0b845c981d503a22e0c5c28f611c5e1a9c0d08ec89ba711645cd824100ca45245c581b1193a071c0e58b2b170a2e4c04982e100f9090607991b280cb16fc0328b9704822cac8cb8065172e116406f842b1e823dba120cdd322922e2c1708241172647148da4dd38b7e01945cb80df1ba63ac65ca8ea59d822e826e9c041237122ce03d800908311efe21a8ea480cb11645cd849700ca2e0c0e78b85012606c48a48b8b00d607245c380f703aa2e4c17080c70ede075c5cf8b9d0a02)) (q (ReplayFast.packedGroup 6 0x6d40dd8b9f170e2e1464e8ef502562cac2ed8431085613f42198ec51c5d11c68d38b8a83e712545d18b990bc2176431a41eb8da21bdc0a98e7d177105661298431069a13f47ef41298dba1bdc0fe83510485031e05a8111006604940938129170a024c063815903d62e8c17682f905e60bdc5c78b93171a2e2c8db838b00d611c40f98b97112a2e7c7618b9918b6127c6e641f3818e07ac5d182ed171e04945c282f917260bcc5c6838b236e05640888b91174209ec59581f31e9e05c47178b870d421a9c1e086d90dda07a42a9818c83e7031c0f58ba305e62e3406782ed171e2e8417c8b93172204945c2838b236e01941388b890e020f040f98b8688e3031c0f58ba305ee2e2c1798b8d03fa0bb45c791b705f22e4c0708125170a04a409380b50b7e17745cb86810dc209120f5c0c703d62e3c17382e9171a2e2c23886f50aa216fc5af455188e21bd406381eb171e0ba45c582e7171a07f48a280c703d62e3c09282eb024e18640708033086235ec7804471824a2e1406381eb171e0bac5c982e7171a0e2c1748b8b03fa056407080b5022200cc6fd86db052a06342fd85fd0a6e11fc5cc41eb88e22e2c0928b85018e0bd45c982ef171a0e2c06780650aa20f045c381eb172115468db870122f911c68db8159018e03840928b85012600cc2388b9f094e15445958607172e178c2df8609a32e10aa2f1d1b70bc5181e8db85c30bc73e848aa455182b201ac0928b85012602d43608dbb0aa22e5c0bb8565800e37522a8c159024a2e1404980b5018e03840948127006612cc29dc4330faa2e82259c07d16b216fc0208eb088e300cc238849b094a2e6c5cb8519230111c68db91b302b201ac0928b85012602d46fc80c701c200cc2388b971126457a238c519086210a42df843300f9056606380e1019e04945c28129024e02d40198025005602cc0df81bd173e2e4c7568c9d05ea2e8c5958b8b02b22e5c0aac8931835031e0928b850252049c019815509662e5c06381bf173e056628c8564818f00ac012806502aa038c0638b871eea11c45d1919b171e18dc24d80e50a762e4c0ac8b8b024a2e1404986070e19031e2388ba30bc604945c281b30c0e15445cc8471174600ac012806502aa038c0728159171601ac04980b5022200cc01880c70d821b7c3bb8b770c522e342fd8e788c0f12cc5cb8551173205540928b850126049c05a80330b7e3a242158ba11af63b042298457173a2e7c5ca8b9b1cce2caa259c471174600ac012806502aa038c072853b172605645c58125170a02d42e184a5096515462388ba300560094032815501c6039429d8b9302b22e2c0928b85016a12842a88b970b8612ce3038b87036612ca303c0e5193a3dd42efd17318362caa2a8c1550252049c01985510acb10c433186570b9a2e822a8c47117461284015802500ca055407180e502b22e2c0358125170a024c09380b509fa35ec5cf81bf0a7a464c06344b381261f5c72d834d228d11c6015802500ca055407180e50a762e4c0ac8b8b00d604945c280930252049c05a8111006600c434186870cae2e7c0df84b31732127c29e80c70d861b7c3b7876118b615941c484fd08e20aac5c68b770b7e18d2238c5fb0b3611c48d083d1172d12ce303873888330d845c8415582b22e2c2a88155171a124c0358125170a024c05a8419172e12dc25884b9173e2e645d181bf0a7a17f436187610c1110662ef8b9b02b22e2c2a88155171a124c0358125170a024c05a8419174612ec25a8b9f173206fc29e86ba883307f42498125170a02d40bb85c30dfa2ddc3ab81bf08322e7c1e884b31731177e2a88155171a124c068853b172605645c58125170a02d401584ab1cea12b45cb8ba3173e170c0df8b768aa305645c58125170a04a412087c117362e8c25584ad09522e5c5cf85511732170c29e8c9d165603c40778b8f170e2e742808e1f15ee055c6334155892614ec5c980b502aa2e441b0870282ab124c0ac8b8b00d604945c28093016a031c3608df90d861b7c6dd8df50ec2177c5d18155096212a45cb8b9b0b86457420cc49322e610620aac125170a024c05a849302b22e2c03580c70dbe1b0c3b085df174637e46fa80d10a762e4c088801f00622e6431882ab0712316c5cf84b7095a2e5c5cd85c307a238f420c8b2b0866451c0aa808c8c632e642498093016a01ac36187610bf6182429e8b9f096e2e5c1e8846c8c13124c23745df8926044401884b9097612d45cb8b9f173214f462d83d10c6114ee0ac8b8b00d604945c28093024e02d40888031074a06f437187c10df21b7c29d8493097212ec25a86c3172e2e7c5cc87610a7a316c1e8838b10ce11c229dc6f90dbe1b8c3e08125170a06f41d281591716024c0948127016a00c429d85bf0bba2e5c3408b8d0bbe18242fd860b173e2e64251853d22cd1a060de80b5022200cc0fe838b16ee2d7c0c6849d0dea14dc5cc8dfb08fe17ec14a46098bbe1824698453b8df21b7c37187c1024a2e140de83a502b22e2c0948127022200cc01888b31e2214ec5cc8ecd0bbe356c5c68537231d14ee01986e31e221f040928b85037a05645c58127025222cc37c86df074a044401886810bbe2e341c5853b03191a0603585fb0d02195c3048caa9e231b8c3e08125170a024c05a81bd02b22e2c0358033024e04a445986c30ec2) (ReplayFast.packedGroup 6 0x31c22f8b82887306345cf826700fa2e5c0638b83004a00ac0328b9b1de612b45c380e3036a041c595845f00fa2e5c0638b83016a04443a88bfd012e10e48ac4267804a00ac03280e50482038c2568b9a831b06340f5d149171506360c68b8704ce2e3c03e8b9709722e8c2e180c7170602d45c881eb01de12a20f5c1c30a12053a0c6c267171e01f45cb84b91746170c2a880c71706019429d818d03d60d341a883bf1725154603e8b97018e2e0c08882e705d62e345c983510c5222da29dc4b91746099c5c7807d172e031c5c18111071214ec1758b9306a23f8439788b68a7701f45cb84b91746170c0638b83038614240948b85016a00940c682411736303c5cc87550f7512e61338b8f018e2e0c0e1807d172e142405a811105da1f043a881f382522e140198031012a025c5c681f3173112a613a8b2a883f182c8764267a36e06360638b83038601f45cb850902522e1405a80330062053c2e18ba3031a025404b8b8d17320bcc0f9c4b50c160aac0c8847e831b031c5c180b5038601f45cb850902ef04443a8414f9dfe392420f4129825205dc5d191491716031c5c181bb012601f45cb80b502220094015806505da1f040a780e3021a2e6c24b8b671bbe17645cf414f82ee2e8c0638b830376024c03e8b9700d202d424984b5097612bc3618b99173e2e6c3ab83d10a1245cc20b4129818e2e0c8a48b8b02520d445c981770cfa2e8a094cb8f025245245c5807d172e031c5c18025005601940a78b93031a124c24b826701c63dd459587a9170d06365c7814f172646dc0bb8ba3018e2e0c0dd809300fa2e5c05a81112316383a0a7c129236e45245c5814f00fa2e5c0638b83004a00ac0328493092e038c5cd81071eea2cac6168b86825346dc0bb8ba322922e2c0638b83037601f45cb80b5022200cc07082f905e62e4c5c68351071604a40a7818d093a14dc5cc862f08fd05de8a48b8b018e2e0c0dd807d172e02d42e184a502ee07cc5c791b709720d442a88b9283e705dc03e8b9722922e2c2e180c717060b9c5c6845f231905de03e8b9722922e2c2e180c717060444012802b00ca07cc0bb80e5048207ac0718b9b06a212b42548b93173e2e647198e5682ef01f45cb84a522922e2c0638b830376024c03480b50d8236ec29d8b8f0c0e05dc2b28b2a8a77031c5c1914917162e4403e8b97094a06ec05a809300d21b046dd85c304d23fd45c444b980fa2e5c25280c7170606ec05a809322922e2c2e187d683e701f45cb84a522922e2c2e180c7170606ec04980b5069a1f5c0f5c07d172e031c5c18111004a00ac03280e50482038c5cd84ad09522e7c6398b98829f01f45cb80c71706024c0dd8111016a117c707407d83d6374c64e8b2b03d616fc0a7834d018e2e0c019835100fa2e4c05981c303762e7c5c284b7025604b47a68b8d16be3744350853b1c5d01f6019802b004a007c0638b83029e0d445c980b503d616fc0f98c9d165615441a6806509722e3c1df901f0f5a2e6c1208b77171a3d345c2812f012613ac6b3807d03f210cc5c49165085112e60638b83193a2cac0f981eb0b7e02d40888033236e174c25c90db1ad2053427e84290866237403e45d3816a46dc0f981eb0b7e2ddc5c680c71706053c1a88b930aa20d345d18ba10ba61c3404991608ba707ac2e985cd1746053c1a68033003e0094015803100ca18dc5cd91351a0e0efa2a8c2eb05e22e3c5c691b716ed07ce8d981f3016e030c24981eb0b7e031c5c180b5022200cc7178433085213f40a68d6921b6374a0f9c493029e031c5c185511736125424d849917322e8c5cf81f3171617661a88dbe8aa300cc24981110186031c5c186a11bb2053427e917f0851132e0638b83004a00ac0328eaf021a2e4c7278351171507ae01981eb08561a0c01981eb085610cc0638b83004a00ac1208551173e17645958631018606d40e08b871726314c5c78ba1089e2e5486e86ab0eda132c35dc6371dcd1a0612084ca8c6300cc0f58431018e17645958241085610cc27e8b83022218268e2814c8bb300cc0f586088aa3090401981eb0856031c5c181c3093215448cb8b2a8aa300cc0f5842b086610c427e80c7170602d4088814d0ea235a4001880883d7031c5c180b50222124c25b84b109562e7c5cc8b9b0386025c1208751018e2e0c25b91a5173d053e0638b83016a04440a78493096e12c42558b9f17322e6c0e1809704824694707414f8066053c7988428829f10cc0a78d690d4e32745958551171607ac5c783e3a36e38ba0f9c0c70062126c24c8ba3173e30bc2ec83271e960f8c09741eb805601940f582e90f5a1cb40f98b9a8aa33274595814f1ad21a9c36a8dbb086602d43188551171e02dc0f54551886602d42a8807a8c6321342a8c0070485053e0638b830c62030c0dd8b85025604b42a88b8b029e1a04341d17f1735053e0638b83022213f40a7468183d62e3c05a8033086216fc2ee824717461bf431b87328aa302cc2a84631818e2e0c088814a8bc723743eb41eb818e2e0c03480b5022200cc2f182e905d60b9c5c58b93171a070404a81eb1bf209045cd917f085210ac27e85bf1fa618a63698bb88bc7031c5c180b5022200cc012802b00ca038c87a80e502122cac5c381b50296377c6b4809300061a9c5c2807b025604b429d4551818e2e0c08880330386))) (q (q (ReplayFast.packedGroup 6 0x2e7c73b8b8685f705548bf8b9684cf05545cb845f229201940aa8b9700ea37a406382fd04ce0bec5c984ab005a2e2c16a8c9d165646dc00985bf095210cc212845311ba09ec0b384b30cd6454c8e08d78895305545cb84ab09a9099e0aa8b97095601d464e8b2b018e45245c580651eca2e345d084531e8216fc2408b5f172a374402086a1109a11145ce402d84ce00b45cd445fa2fe3d02133c45f173e031c8a48b8b05aa46dc64e8b2b04ce09ec5c98155172e01d424d849517462e6404f8eac805b05545cb802d174612845cc8f3122fe3572016c45f173e031c8a48b8b05aa46dc64e8b2b04ce09ec5c98155172e01d40168eac88bf031c8a48b8b05aa46dc64e8b2b04ce09ec5c98155172e01d40328499094e127c5cd8ba317320be46f4426782aa2e5c009806508be099c0b0445f82aa2e5c00980650106059c133c519173e12642538267173505962e1826682ab05945cd815504cf01ac5d14155993a2cac063914917160b548db815482cb1044063914917160b5464e8b2b236e01948ad8165087a125c5d1868b0b7e117c5c6809d05e6038c0388b83096a12a404b8266896b070425c8b9288bf45245c58c9d1656031c8ad8ba30822059422f8b9305f212d425c8b831d76026c5c281bf212112e60e19090896b45245c58095092e3274595843d018e0b548db84a980ce12a222fd149171607f404a8497193a2cac21e80c705aa46dc033845f09531d6c254445f892e3274595843d018e45245c582d5236e117c8bd44a98d4238ba22fc1c11706031c8a48b8b05aa46dc1a6914e88b32e448ba81c31705031e0638b8e87c710f48bb42ef888634ac1e691770c361a8439f846c83ff46145c14011892e06d421d850503fe004463a41ff887607fa120c193170907fe0da85050fb907de24b84351c9905965cb8b8b03ee2e240b28ba322b646ca0fbc24122ae2e8c25a84bb17322e7c8b98c9d22da2cac46687570d5638ba0b2c2fd02ca36f20acd1a7173a111c25b807300ce01945c781ff0862146489e8b8307c61a843528dd905de05645c2809b03ee038a177c24105ea0bbc17b8b93171a2e8c0e080951d9107fe1ea8b9500820f745cc8b9d088e12dc120807b1a5618dc5d08ba305ee07fa21cccbf173d07de21c8b8f1722031612b8b890d521c5435086ff002607dc5c9845917060d8c3cd80c5036e2e1a22cc6a10dfe07dc5c9825717121aa438a8dd901a20704062834d06ca0d6c0a884fd0a0a45aa062c0e5019e03141298ac923122e347ba8bc9170d07de0678257171201941af8253159207dc1488b8c887345f401f80e500f50eb68db8e2a85cf0f548db84cf174218dc5f58ba285272e5402084470d7634ac5cc86ab0eda1a846ec844705aa46dc0098f411d1213f46028b9f0a322e0c13d8b930d760a4c0a68c491ec10a4e061868084f72e0c0e08e4483ff1aac3b686a10e7e12547608b95079a2d74236861f174507ce21f8445172e2e542558ec082a716542dd406b97222e848d78ba1018e2e3c5c88153170e46dc032806b05aa09ec1388b2b171207e45ce8ec71c5a0d3435086a70dfe3744376824503fe07cc2df8b930d0e0a445cf8b8d016a099e5e38b9883ff46dc17c8b9303e706dc1e0857f03d106360db807c82a72e7408591b7095e06340ff8b8d0d421bfc0f98b8b05ee054a0ffcc9d165612bc7178445087e2e545cb85cf1d8107ce00980651ba22d7c6db85bf069a39cc5c1835117260be431a85fb1cfd063664e8b2b021612bc032809d05e6434c6e5807500362e0c5cb8b9d0a0a38bc72c88cd17322f1c0bbc5bf09022f4a0a9c06500e61744468825b0c6a2e345c485fb052504a61ea8bea818f46445d040c580ce2b240ff8b8d1712025416e803f1ba902fe7ca8b84816f1c5c5c240b583723e7203ec3c103d100be0868e12804b2cac0128dbf016e030c03985ed171500960168065004a0bb472e402d802600b400e802f013e2e645d0849d172e173c2298fe8804b2e1c5958b8f004a124c03280e300fa2e2c34383ad17260f0459580b7018a45345d08b890ba21c4456488d680fb30b46df402585ee0be45c58c2d1725004e019807d172e04a45c2812b025a004c24984a5094612745d18b9f1732151471d847e802704a45c280c7170602d40888025005601940c68b9f0952004c05f8ba303e612ec071815317363dd47328b8709b62e3a0a9c07d172e45cc05f8ba3031a2e7c64e8b2b018e2e0c05a80690952004c13381f309721af205fc013031a2e7c0128129170a054c5c78e65173601f45cb80bf1716099c05a8c9d0bbd054e03e8b97017e2e2c2e1818d173e004c13384a9018e2e0c05a80250056053c0da8b87193a3bcc595915b1735004e25480bf171601f45cb80c7170602d40a981771746170c0098b9305d60bc45c78b8d1aee2d7c5cd86fd0eae44fa0a9c0e1095202fc5c5818d173e01f45cb80c7170604440598241236e2e6c5c784cb05da0b9c0a98ba3171a1b542e1845882ef12a405f8b8b018e2e0c05a811105f20bcc5c98b8d03820d4471b40bf818e2e0c03e8b9708be02fc1748b8f236e031c5c182f5172607041778b8d012a02d40bb40bf831a2e7c0948b85025a04ac0638b83016a04440188267095210e45d180bf03e6094c1a68e0f097307046df443988724654595807d16f22e5a254c07d172e) (ReplayFast.packedGroup 6 0xb40728c9d165604245c381b51b8a0d3406280950126458a062c017170600b40848b87036a04345cd80e5193a2cac033875b05f502de64e8b2b008200b40728c9d00f22caa041c017172600b40728c9d1656452413d8b8a80d7052c6e18e2c802f02dc0628b8b018e005c17083b51725005e0628b8b0106374405b834d1b6e2e340168017018e01ac33680cb02122e1c0728c9d1656019c76382431712003c134875b180e06cc1b840cb805a005c0868b9b00d6125c24c9185172d031e0628b8b0106374405b834d1b6e2e343bf802d002e04245c3810d173601ac27e80e5193a2cac7c68b8903f23b1c5b88dc101820b8c5c98ba30d0e2e7c2bd8562818b45bc05bc01708e2020c3bf802d002e04245c3810d173601ac27e80b7172e14645ce8b9f0372322205bc0830e9a00b400b8109170e04345cd806b09fa039464e8b2b002610f424b8c59119a10745d18b990b7e2f1c5c682db17fa06e4381843881071a840168017021a2e6c01cc0e5193a0a4c595401780d632745958b8f002e2e5c28a851d0a322e745cf80830d421d8c5d080391736126422385770fea0b9c5ca4039805a039406580c9193a2cac0098e2f1c5a01e40f98b890072109c6cb4083973a327459580b7088e020c5cd40b780d6005c5cb8519173e2e7464e8b2b171e00b407283ad0ece020c5cd84990aee1322041c77f00d6005c5cb8519173e2e745c7808317160b5464e8b2b09fa00b4072806702162e1c0dc8579016a2e642b18561094e45fc29b8ba31e8218ac6bc4017971e020c5c582d500d613f405b86a10e9a374406280c702ca091400b841a818f01ac27e80b70d421d340628b8f01062e2c16a8c9d005a37440098b9b021e125c20b801704860d347398b90818b32746dc40b7993a2cac01680e5173a10fc717408380260194041916f02bd020e035802d019e056c0418b970a2a147410485d504a5020e01680e5193a2cac04186a11c5a45f2041c06b171e13f401680e5193a2cac009874d17221e6c7a78257021e23345ce8b89173238b40bb80c480d7004c03281671f9a02dc5c7806b172e004c032816702c2020c1a6802d01ca32745958067047e0b5406385c302ca2e8c5cd810f087a05c471783ad0d4237446498243001e1a1c3338df91726301c0de8240818f02dc5c782d5193a2cac0358b97002601940b38161010600b407290010d1502de009806502ce02dc20c8b92816f00b4009806502ce0d340728c9d165602dc5c582e11d8e2e241368ba0816f004c032916f02cd01ae009806502ce0584041834d005a03940688c9d165601ac5cd8f75021a2e1c0c08b8f06c60d841b3835d17162e4c82482d5036e16fc599406b973a004c032816702c2020c1a6802d01ca034464e8b2b088e01ac5c78109170e060412e836106ce0d745c58b9320920b840db85bf0bc501ae64e84bd002601940b0802d05fa394c087402d818e46dc0aa8b97005a02dc03584b708b22e7a035c155172e031c8a48b8b016e05e45c181c1172601940dd8b85013601d40e18b9f1d5a2e8c5d0806b173618dc7b28b8d05aa46dc1a886a90e2a45c45c88271171105e60bc806b173600b40aa8b9700ea031c8a48b8b05aa3274595801300ca059c1a683510d4237446db8243048e2e3400385bf013a3a2474080e317322e5417982ef17450d460bc806b173605545cb8c9d1656031c8db87f51c5e2e54219826787aa10a20bcc06b173605545cb8075193a2cac0639149171646dc032817917263d945c682670b7e2d7c6e882fb8d420a4e7458b9c84cf05e45c980b700d62e6c0aa8b97193a2cac0639149171646dc1338b8303862e7c5ce84471c5e2e84760829284cf01ac5cd802d02aa2e5c06391b7193a2cac28c8b9d173e111c2bb83ad03ff1d9c2644179816e05545cb81c1038a07fa05bc06b173600b40aa8b9700ea031c8a48b8b05aa327459591b7002601941338b8d016e2e5402084430fea2d6446e86a1012e003c2df8dd10efe2e64744824309620d347b28b9306a22e445c1815f1ce605e205bc267171a02740358b9b005a05545cb8075018e45245c582d5193a2cac8db806700ca0f5405b8df9012e2e642588f6501c62e4c17982fb0b7e1e9c46e84331ab90bee0aa8b97012e2e642588ea4816f099c5c6809d00d62e6c0aa8b9700ea031c03280b705f610ac7b280e308522e4c17987a685f702dc0aa8b9709622e6404b82fb085a16fc22f42fb89fa031c8a48b8b05aa46dc64e8b2b00ce00b40aa8b9709622e6404b86c30efa01ac5cd84b7173e32245ce426780d62e6c0168155172e031c8a48b8b05aa327459591b700ce02545bb8fa71bf216fc3bb86a50fea2e541ea80b71e823f9c5cc8ba30bfa18dc31240b7993a2cac0638433075901ae0358155172e327459580c7236e02dc2df8d4d172a01041338e1b0ebd099e17d8155172e12ac05b85bf08560f241338b991746019403a84a908a63d945c685fd005a11b20c3c1b5170d02de1338b99174605545cb84ab00ca01d417d84a908a63d945c685fd22922e2c0fe802d018e0b540098b5f0dea37ec3ae8295071211bc29b8187016d12a61338b99012e117c063914917160b548db82671732025c64e8b2b005a05545cb84ab09662e842df81f31739117e01680c722922e2c16a8c9d165646dc03385651acd114e5c981c5036e)) (q (ReplayFast.packedGroup 6 0x1cb62aa8ae48e570f5484c471ba11200dc2d18fc88e2f04c4429471391e2155448c471182ba04ba386d09916d11c0e5fb88a88e03087c1158036860f03d4183871303d11bfe0978b3a8b93196c2e446f9957a155c4e646f7874e3dea37acc3b185230cc5ff87a9167d1b8e537899f03c22972273c4e70ad22df43328ee10a450b86056814685bb0b8416e8ca48dc3174c4b446df92d624f40f089048db7193c32a91c28dab049c8cf46d38ca6193c32a8fab040e43b42f346c782560662361c13b028200da2f0c1b30bc1004607b80108d7b11dc88246bb812a4402345c49d1701136e08684da86db125c3df42f586da0bd2342c10d00491a0e2cd91028d0316546da463b807643c231ac50111b118c60488f0e839f137c87b419b839e066a029c06f00a518a60898dec8c4b0c9c84946218cb61e1a30fc94d12c5181e1928fe28a8f151c70145ed80ba365a2f1ceb91e02058a2f0c0e9223106ee0dd90aa8bbf0ac487045d981d61a12179c2f30c163c222eac64d17c1174e6ac893a8b8b050c79845b78602188431d456f89be14a2232c5f508c907de3ab81f684a3094410845658b0e16a2149c5f70525158e1fa84f28ac3199c8058323076a344229dcf810ce110d621a853a880310042fb8cd8875b17dc1d6455189c6090c82f453b8b12171228ec65b0f160fa474e87c50a721f0a26dc4af09a9132e3348524897311ec30a86130ca219ec2a444b58ade15342a481d10c9a1a22259c667213512c62cd859f055512a62c98f688947149408e851e88ff0a8410841fd83fa3bba238c5691db111be18c87bc88d315a489c445f808e0fbc77180a488b308643c787191c2a16aa229c10f0ca23ca221cc035202110be24b8f78883b06d40f2441b848616946c38021028d1066270847b221e13e21fbc47b221d031e2ca810f02a63efc10080590586031a1d6c4010b790e3e0c9819903a615221c0c0a10562322a1b8ced108510da625185790a02105c69a853285eb075417a83be86cf04543634363893e3dca0e5c1cb03e2033c1df40d38192034c0f8435d84962f6a1a8c1231a5d0bee1c2814309ea195427184e522550bde18d90af20cd0bbe08f81c703290b9e30a82e3890a0b3216dcf770b5d0b5601a82a305520bcc43442bf853a0b32149d0d50b6e3c641fb90348523102c27c413f86360e0409f834684f7137c79890ff09e6050409d84271e390916122865b160e197c547865d15e6093c026838316c1091613d8a390cb62c1c122865f151e4054582865d15e6093c7f88a6d0522256a13dc65f151e197457983b5155a091c53682930e6e1c6413d42938cbe2a3c56583b5155a19041d28293071e0f140d089f48527197c5478acb048e29b41da8aad074a1cac394871b0e6e1cd41e281a913e90a4618d838117b509ee8838734848b197432f824515e62a3c33d8f210099091e11490f8848b196c58342438066008c0a34241813e01cc17b8e6e805b00b45ea8bc1055e2f4211ac1d30e2d07e619190b283e70ffc24841eb880a018a0c3c61108fd05e62cd85950bf105de1f490d082e3137c78941658c3618e20acc29d0c29055601b85a30542043a0a5c1451e1600e2087c47b0c29032e11a81450691031e05780cf020235fc15240c5a0c200da05fc489091e040405740b7845a33aa041c499038a1d6a03cc11f032901960d38d70805b00b466982b3192900b615a82b119210096176830e802f03dc75f401383d62e4400982d5171e09dc5d04013802e00b40728c9d1656004c0128f750932126c05f8b9f17462e2c13d8dbe804b004c64e80c7005a043c0128b99170e020c5cb801717062cac0328b8b00f21a846ec8dd122fe35747a084fd0b7e45043d54025802e2e0c64e84a1093e009203ccb8700ca2e2c00b8b83193a2cac063802d021e004c0418b9701ca01e405b917f000a2e546a68b390b7e13f486d8d690f5501968be8c9d1656031c5c780c5005a039406780651c5a1a8435486ff0e2a032c5c68bc902962e4a065c0c50026020c5cb85d51591031e00980c3002e2e0c01680e5019e32745958065021a1cb45cd8ba3093202fc5cf8b8b0d0e46f2062c013069a03145c580c3002e2e0c01680e5193a371459540c5869a020c5cb80c3002e2e0c01680e5193a2cac8a68b89017e2e6c71686a11bb2054427e8de3174102fe0418b97193a2cac24c849b173e2e8c2f081588107005c5c1802d193a125c25284a317363dd4012cba3004a2e7a01cc31d0691004e00b8b830196061c06580171706070c5cf8083018e2e2c05f80c500260da401c8b97005a3dd464e8b2b22963b9a01cc02d1eea005c5c181c3173e06ec5c28c9d1656056477a85da802700b406580390d421bfc00b8b8303762e1404180c7171602fc0628b8f019e004c0328f95171a45f40a5c1fb0521032e04180c7171602fc01680e5193a2cac03382be817f004c04a8093017e2e32063c0c7171e020c065814b00721aac3b6802d002e2e0c0da8b871eea070c5cf808302aa1aec3404155805a005c5c181b5170e3dd464e8bdf165500e60168017170606d45c380391ee9052e0638b8f002e2e0c01680e501a2327459580670eb637e46ea8bf90d421bdc00384fd1c5e091421984130b7e10bc5cb40cb802e2e0c01680e5193a2cac04a809301722e345c284691b89031e04180171706) (ReplayFast.packedGroup 6 0x2bca5fcc55512b52f06569855713a90dc625583708333047c0cc4b0f8f8a1f0c1ff853892af25ac296895691af057446b4af5827a00da578c555161d2b7656e89ee955f15545574add8aaa2bd217bc66b049e0e0c56e813f05ed2bbe1fa86c295d327542aa8acc95bb0c9c85f4ac78aa62bd22b2c667076a15942b046258c4a426a517c24f206d04fe117813e91672e4445949e789d22f024f2c479017d224e4498cf893c73dc479849dd83421fca4e7c1431b3d26f60ed80e28db31b6477542a99f560aa24d5cd0f06f914762c4851c932f279c2ab8aee82ef26f40bb899715d215542ab8a6515e22b945178d9f1e3604c41f484b91355265e4de817713d2278c4cb8ff112fe27842a989df1b3e3c6c25c813107d2339c4f249bd902a364c0bb49ab99ce2bb20bbc177158e273a46ec13d1157137c5e048a196ce13d20bbc8dd15d220540bb88a1137a155c2aa8add15ca19746cf813102863804532417793c205dc2a984e713bd05de4f089dd0a5a05da450c5570aaa139c572481591f2155c4a24565914222aa2acc6631676195a0bbc9bd13d220544f089dd0cea19742a987c513be1e3c27086bd02ee199c2ac89971f5e04c414884f917220fa42b286568ab3050c893831b0cae084c7db417793c226ac0bb8131028636ac2ac4bf787860e3417e82891c112ba64f1855715d105de33a87c50e520e9c37b8fcf030606844f0855313be138479484f902ee2792563c557158d2a1e4d58557150d26f64de8557154d2fae148803691bb23745784be186160c3407145d1811a0a022e5c5d10b9644525efc6630c561a225eac57101c52f4e1098fed0b5d2dae1f48d9b16d51ebe145861b20561ebc81f4bcf88f62cba517ca651fe228ba575c24d1ff92b86575852d15c11df632886550ef9122e057848a91bb155c4f4401b8036237227bc01b09ed1f7600d87dc91af006c46b489580362252277c01b09dd1bfe00d86fe9167006c459470d80361c3238dc01b0e3517b600d85ec8e03006c38046c380361b0a17dc01b05f509ee00d827a978f006c843435180360d4259dc01b16752f0600d906a85ef006c17b4bb980363d525d8c01b184d00be00d802e818b006c0624ba3803640a25d0c01b21292e7e00d8fb8973b006c78c4b9b8036435a5ccc01b1a252e5e00d902e8527006c1494b95803642825c9c01b21152e4600d9088971f006c82e4b8d8036407a5a0c01b16812e2e00d8ffe9713006c7e04b878036391a5c2c01b1f212e0e00d8f649703006c7c24b7980363bea5bbc01b1d592dc600d8d4881c7006c0714037803600da5b3c01b1a752d860f0834e96bf16848234b5d863a0e147a3481b99ea1e5236ccd5d0bdd14a62eb85288ab3155c4cb431986c236b20c5c3190dee0e9c40d8d95078a04640d0818b0db2156259fc59b21992ce61d38e908e171c2c5f440a1897a02848274b33849e1a0a385c70b0f29056614e8f9302b11536791865108f6043c76d854c82ab006c794819102a912e614e84b8939b0ed47ac48a786560c740a348a5803639c209cc13911451fc631587f09147006c83b48a18036088482e85a1112903c600d8099006e34ec837406b81e201aa441c397032d216608e816090973f540b048478b1e33ca400cf5d068901ce03983488fb73d741a4469d8c3640fa27fc497082d036e01d8cc280eb025c0498c0280e7195427c401b80361f6a038c3a71f6634da00dc69d0706006a037c65b00e1006e00d80db00de229a038c61b0a7501be06d869d00de0e14423406f8036036c42c865f114a200445086710f961a6c039806f062635046d38213009201c417e82810bf213fc31c86190ce21f1438c87c300ea01cc4e68d1b1146161c7788eed0d2913fe32f86710f861f143d0801b0c6e2734451858b1de217fc27f869480e3006c06d88590cbe0c4c4418da7026219c43e7873d00e201bc74683c69003036c34e801b10b20e144238801042638fa400c69d0036036c42c8385108e0c4c32f8da70fbf04c468e40db8d3a0e1406d8f3b02621dc43ef865f0ce21f1438c8d91109620022e0c3e91e3502ce059807a81b7170406d469d8d3a1f6a425c55510952cae3e3867094db141465b4a33897a07d2442c4bd02c91a0620186809107036c44185531109220e3b88882939b01d403989638b3618ac68d47f98ff21944791494d85420e824a5c4e11a7d246632b83991ff11876519852f145d130630e84c10c71237684184f10bd91c2e38582b691b3024404b8bb08c4f219c8a8849b05b218dc31348d78cda14945b486551165234624a84c91c3a029a45bc0950122025c5e748b3a08a4302454c06d094a37da44ac65709df13bc2768036912733fc31b8ce28dff194437f4867893618dc267478d8cb61e322ddc5950b7521362d1829b0c21202614e82ca825f0644277812e8fbb027460a47d7812637aa3e0c1d1072a44ba3dfc0f100ce0b642528dd48e1b16842d186c28ad71c346ab418f831e15ac7a246c78bf233f235cc49b0d71036689786c701b21af484547bb9ad606ea3d5c09505a637e23d4c94112951e9e14e885e8b7708b42dd479b8536168c85b4787853608423bfcb2d0e691df61b885ee8edf13940a347619e26194479340eb81d61d423aac55714e11ce60e981968e57137c27990ff0e563c8239bca010e671554582472f93c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a16dc4a302ee013426f80d70142084c110822f0b96293430e8321067e13e41f48bb105b6305c32f8a930aa62a7230ed1290b0e2cc22e5cf39063a237485340d7894605dc02680d7063a353206bc4df094605dc02680d70142444c2e587fb15ea00e46a640d789460284117833b02ee013433a87c50f1e084c89485870b56239c52688ab01ae35f22e5c59d208d130621385ee89670c6c335837f049e0de40ae9057171d0fce09e88a2877b15543f640d783220a32050c0a106fe093c06b83bd05ef050c6d0413f86fe050c7958221027e2d9c17b43bd8636198c1ba83bd06f20bd6259884b006234ea06bc0a106360dfc1278bdb07e605dc026831b20ae0dfc1278bdb0cc60de40ae83750776068406480d7061e13547c585cb112506865c78d5881430bd41f981a101410c16499855511ed06860d0865d0cbe0c1480c41a1834219bc18e8f39098213840a58d9f1e3604f45a044c18f8a1e843c7831d1e72198c501828d17d23f1c300821307d2358c01c8fbd09e609940a28b3b16ce122e10882891e06413423386190efa17bc06884ab09150a3639b85530aae27da0d0cd931281028605082f507e606840bb861d02860a3479b83e9152e26dc8858a89060b155c4d6428d82860e147cd89d3136e178c85e880d06061c2c10983470caa417c6ad41a182ee187433185bf0cbe19bc3e2878f02860a3479b83e90342138476a86bd1ab6314c2c385a9178106860a18f3707d20e1432f81a116320b6c1098da8851f29242ab898a8343197c33787c50e5243442768a211a8a1bdc0d08986851b274c32f866f0f9e1cf43e187210f961a6c3e28729217a280c69e8d45074e1bdc1aa84c1012a0a3414783c303660c146b3461d95862a14297853115fa18745da8aa881430fcc0504a258aaa2b3a4e2caaf1389028605081769443197c33787cb0d36344469c84c31569028602680a11daa13846a48d9e8143274c85e8a030cea1f143e5878f0e0e1ca43d0869b1a8e2a5c2f1858b1f8e0a2c1818d3907d2181405082b885eb171417a434b95ea2e3c1a544e98066109c27442f589be0bd479c831d14411f8e57a8f3085eb0fcc0bb8d57009a1f8c02684df1702194c1908d5b084e34d417a83f90d7a42c485e84670cea1f143d08f030516178e4bd855714490bd621386630cbe19bc86887c50f860fa43d087212162119c2ff86190bde08fc17a856f0ad2274c1aa90bc85eb0bd42f14d5b863e2bd41488b92936f26dc54d4d5989be44a488983470b3a2bd26a6cd4d1aaf139c5014d4d9a9a1f8e76a880d13a642f468887e29a9b137c5c08c29863e0c8419e829120be00da5c0c4df144344a48898c28809b14c402643b787720edc5c045e99c5e125474d44cb8d7a2e4a1f9c5e909960fca3d8c2890421132e79c905b06fe368487c813d171d0fce2fa85e9063a364c2658f3907fe1ec42708f3707e6248e8898af48f63280c4e9831d1e7213ec2798145027a193432884e316ce2e3c12682110bce0a2430c89231f3641343d187a10f8e1ec4338903f1441248e6c9865f0ce21f143c787a11a6a180618e8f3917d2162c10980391f7a051459d865716ce093410886010bcd218e479855712452036406855710c5352635e814515ea2e4c8894d479a221bdc6a281a111dd34ee0158c288bd317d4666831f0b3e088412682110bd2351c79f85e6999b0ffc6ce8f3b2196138c57a45e99a8e42b466685e892cb41cc4b24c6798ce2be269ac9650aae23fa276c9c50aae2ad21f9c59d08420fcc27690f28477198c69a422789f208ec11349db9676314a4dcc55712d51f664dc8a15131a276c3ec89ca82730e1409c90a695b32b645b34d358c66179a399c7331a63267c2ab8a6e8e672a5c7548f3b0ee204c467287331fed2a3654e8d31153a14b454647338aae1cca610c1311e7526ce2a9855713ee267c61089b2940b28142aa8b0a9a63154c2ab89fd13722694610cf3702623392594c65d0cbe2a32170c3ff1b3a3cec3b884e309ca0b846c04ad985322baa2b1c4f50ac61b0a53fce171d2a29fa545c65b151504be195812e894719a421284df09463cc2274c4e90a3d189e07c8626899719a4212903d1f4642942658c210a412b0602e8036953f10242de4a8b8cba197c5454227844e2d9a526cb29153e29345608d1115b134be7f782809a57137c8378d138d863cc2569c55715a52a5e4d98557152d2c6658c8557141534461458d3c9a0f2e3c01c4cff823a39aa1fdc59707f507e60fc837c99f33a9c86143fb87f616d267ac593200e0f548084cf38ad23f12648c3fd192133662ab8a74846308c43b04cd389ca3252655c4030116327672184e309e513be2778548992b08cc1118036980b2d9c6024c938b2e166457a48b387f622ca648c593081e1012645c5951b5d322633690c692cf24040f0896698eb16643614c738b2e15aa4a9c52d12a52bbe6cf8aef1e35319e2ab89ee95db0ffc78f4ae395c62bb262dc4e1221d31665b3865698a7138432b4c3b97fe00da028c05109f110165b38ba0810b1014042417386ea05cc1be4c2f85e212c21d9c057059d0ec61d883b301c530b67538bd6985319442ce84f515eb051457a4c2787aa403260dcc1509ea13cc1fc86c2982b138c5b386c3081613ea607c59f0ca21674602c6c309e92ffe61584f497fb3aec0bf4af38aaa) (q (ReplayFast.packedGroup 6 0xc162f98db085d32e947a08c1684df066417480a104de3aa414682f58cca33cc8528b7c85d30664137891d0cbe19bc3e2871913c50b862ab88f084df197c33787c50f1e098e88f8fc684a715cc5ea41db85d2094a0ccc19910c507564c88557149d066617a81990bee076c2018c9d0b7a09bc67e419985ea076c54581d50332098c3b88ae884c719bc3e2878f1f8e0fa478d8304833306640ed866103aa2a2c33787cb0d36098c2ab890d0d3a25aa131c8ef0d3a24120eac9710cc2240c3c583e91e3607520ccc1db05ea19840cc82e104c623dc2ab893484c708a4545866f0f9e1cf43e2872908de0ffc03986c5028a24c41318d6288df2a2c33787c50f1e3f1c1f4858f09e613ec78d84d70caa05142378f4704c624b42aa88f483330664170c2e105e906664b886610b1208a417a81db151619bc3e287db028a1e2c1f484f31e36135c32a846f1e8e098c0cc8ab08cc3076c545897512de19bc3e2878f1f8e0fa478d89010aaa2572131c4f304523ce413182650c5318a45b3426389e632745b382630c530a647fe4435858e0b3c5648de685eb0bd448f81db151619bc3e5879305ea24a44938921067e24aa17ac629086a076c545866f0f961e4c17a86690cc21b5452a8a5714be0cfc530466183b62a2c3378629086a198417a83870f961e4c0f78c6f12ce07844a78945067e25aa36fc1a9069d19a60ed8a8b0cde1f1431484350cc20bd41c3878f03de19a43008c6e85eb268c17a86d59c16339410987de8cc310d431489030cc226544be8e0b19ca0c4c8258213026234744ea466183b62a2c3378629086a0e1c48189010f9607bc63788f90cc21b7a21ac23108691ae6793912519263472334cfc70aae0fa473646618d361e4c30d833f207e2602314c4350c3b08b43b0443582ee076c2fc8a8b0cde1f2c34d87930f8a1e3c0f78c830dc210d4300c8ff1bba24da21acfc70c0224e421a893c8c03259c36f84358c3610d40b245eb8caa356a09cc31d0271177e2c98c728bb317d451745d381f2219a2e5c0e70bbd0fae05d83ea8b1b03dc70c41e781ee079a217c0ef085d156676a8aee8a9f074444144c181262362251c36b0da9122e1cb878288731254899442581922e6a211c2d90d71108601e862887030bf41c043eb8172403a1c5c0f5211d005e0dc801686f3153c5cf41e78372079a1bad02717450d068138b96867f1984423421d8de20872186c3eb0b1a16a20edc0a103b617d41c38cfc83b702841c381db03de33f463785f30cea1f143c7830d05ea0cfc54b8ff112110cfe33a87cf0e7a339418588ff035225cc49b834f121d0c2e33a87c50e321e3c2c58b6b1f8d0bd64888ff112e1076e05b80a1070e076c0f78c6f0cea1f143e187cf0f1e1c6439487210e7a0bd40988d9f061a1b841858fed1f8d0c3619f89a285eb19d43e2878f070e07bc63782f5067e33947d789a90aae29f2185ca7f042627147cd8ae90e4634f41c5903117ed0bd654089a283b7076c27a84fb0caa13942718ccf0615076e05083870cea1f1438c878f03de31bc05b8131061a0cfc6c28ce5066a084c320892505ea3f1c1f484f3151a076c56c433f8dc63f1c190c5c113350c364d185d319ca2a6a185c70108162b6217ac01d114e333a06bc5f30b710286050822901ae0e146d442418156332211dc023015a017c6c041db815a017c167849105fa28ca06bc0a10452035c01c831d1e723ef40a28ad90ab107562aa895e834319a432984c11725058e16782cd06160aaa06bc0a11f5a02dc06b85f502ee08a47de81a109be058c0268f33028a2cec4558d5b0d7a109c1f38467048e08a405b89d3140642f433a87c50f9e1ca43d0873d0d8a2a5c78185ff0512186466882c6834302847d680b7048e035c2fa81770452058c02684fb1e3613cc0a286510caa138c5b3824d04220a2433a87c50f42274c50190bd1a7a2a5c781904d08ce18642448e931a3506662aa89c8827f195461440d78142035c7d6813f1d9e3d1c0a2865520de2e4a09fcfad04523ef409f866302c601cc0a2833d167622ac21c80d882c73ef41fc840b17262d042788bc6827f08a4103825d058d0366331833e81af02841148fbd048e198c06b816307fe01cc88e814503de2cec09f86550da62e4c06c82c708420c3488d85eb07ce090433d867d03b504fe1148fbd223a0ffc03981451676198c629865703323334271824d207a360411d85e7084602ac33d867d1379035e21284df0a3d028605085f317e1035632a84e509c62e3c1a340d381221762050c0d501ae02844e68143027e034c41640d581ae02841c28d9305f60274448886d110223ac06a83a719a9035e06b831b0cd60dfc127837506f2075405082f50cd60c6c1bf824f06f244542ce815d0ff6068216dc9610aa625aa06bc0a101ae2ca433189570cde1f14394832105b63ce418e90a71ac6051409e8221067f2cec62c43218142035c4ab8b290cde1f143d08663067e0c8479c831d068200e47de81451676314c32b828d140613c45b3824d09150d06110822f0682228219fc0a112ae2ca433787c50f421e3c2fa83211e720c741ff833f00723ef40a28b3b18a60a343008a02867f0884117834109ed0c864ab8b290cde1f1439482db92d6155c3ec40d781ae128c0bb80a109be013416d8d63068619d46c587fb0fb2356c2ab85550d7a) (ReplayFast.packedGroup 6 0x3aac39947598bf214e23a5c5b121911cce2cd8d0513ce00da38bc59b22511b7e36f8717088a11045bd471796da111c68a471382f63fba378cb5b19de10f467446df9a2e34b42218b7e8a571ea44a0852a8d73468c5ac80e717b10c6618c8c2c8d2b2d3c651843d193d19a60748dc68567321c5e282b3194919863308b5508762d4a330c43f088e3312310cb57198e10f466543e79f1e0f9a2ffcf39063a22522e2c0ef03d116c662f85b08a5725b429589588b5f17ac451453996c633ec21e8cf68a1b2e745c88fc888971fac29787e688931e0433843cf8a5e25421abc78f0f423f1c82185fe85eb3b5445f424d9ea62cec5d040719e0641341e684a11fd5006600c8071136d066610982ba80e301c40cc871300e2006417a8409049a3c6c17dc9b10aaa2a3a17ac07100320664204826304260bd452789b11b0a15540988f37151d0bd62ab8553132226bc4178d8484c7449468e8f27027605045ce407180e200640cc826300320664038814320d22a5c406858b166217ac1098385068d098e2e281431e762a12038c07100320bd2038c01900e2093454b8a4f136215543348a8e849b14c42a98557135e1dc45434071855a19d43e287c30f1e1c643d08a9703aa162c5988fc71e0e01c410b821b07d221744d88ecb1b3615547ab8a8920322a3c43b8771150e0c3434782270ebe1a2c235849f0a1901c62ab86750f8a1e3c038865d152e098c4d6423984263502038c5530aae19d43e287a10e321e3c3e182ad152e0754403880b135e162c5988fc7042e1dc410d83e9150e3b2c6cd8539061a26b434a8317044e1a3c233875f119e1a2c2ad850c803301c40cc87130032268c32f86710f8a1c6474a82130626369c0988d1d00e300640cc835700e2282c2aa89cf162101c611c801906ae197c12686710f9e1cf43e287290f1e066422483cf028613ec1f485af00e221fc17d44498cbe19c43e2878f02862f4c01c43cf931615544e78a3e86af197c11c801913460c4c6d3813106ae282c6cf855516210d5e189865f1b4e04c47f8898b1b3e155451f424d80322b5c1268199111a0bea126c019047228b47f889a2847308e43788198847306643918019033208e432f86710f861c843e2872913460c4c6d381311c7e084c1268d9f09ea13ec20583570aaa069437b8ab086af19546678660849b0c4c32f8da7026219c43e187210f8a1ca471f82131056282c27a84fb09ae194432a8c15081618843308a11139209343d88d368473268c4ec83130cbe369c0988d9f144901ce68e8409044a08e427b4019803205c40cc80190b8a01ca0a4c557134901ce32f86710f8a1c6426f84f51d9604c41f48d911de234c200cc19900321c4c03981990032197c0a184fb07d23bc40a442279e0e17fc78182df207101ce00c8199028601cc35c91250812089a039c3cf003206640a180730de20d5c6c984ec86af34446c68a4480e7197c868905307d2084c039430b8a6214bc57d401980321c5c0cc41499b3e3cec0bb852f15b900660a4865f0ce21f1438c801907fe3c6c79d81311b22266a0c5cccf0d8a1b0a0a4c65f079e19c43e7873d03160c2c633814914f22874371834e82931ccc0bb865f0ce21f3c39e87c30e421f2c34d87590f8a1c641898e3f1b220524024835714022c6c36f8a4483170c2c698865f079e19c43e287191b2204c41858f3b02ee197c33887c50e32364409890691c7e012418987cf0e7a1f0c39087cb0d361d643948c6702920d5c500855503522c140c58fcf09c213b41d2829106e90d5e2ab89b3141a207c1f484c317c6112431c87bf089505261d5814906ad1cde1d386f7033a1fca00cc65f046e3bc400c8320846f08dc57c853115bd0c2e32f90d106160c82391d125044a305478943cf83320f3c38bd12508123c4c8168c148e27050c797470b9d1211821e7c3cf0332050c27d89cf0cbe1c2a1e7c65f079e04c46cf84fb0e170fa47788ae8879f197c33887c50e320f3c6c88ef1132a0fa42aa8f1b14b11bc60a183851d9d1b1619482990d230e846318078846f14bc0bb41998d2208dc0cc89690a623aa44a44691846e06644aa852d12d108de11b88628cd3367c78d813107d2339a11bc199046e05c433482310d8919a632f86710f8a1c6420184f31e5a048c2718691224a19a2362c6c50dc338fc10987608d8b245c29789148d233cec3b881311b221c4a334cb710d71137657989ec879f364452e42378cbe066411b84df1efa34d211bc9651de20fa478d823706b3155c5fc423791fa14b447d4117846e1ae200cc65f0ce21f1438c8d911c7e01243e1872106260d643d0858b1e0e3bc410b81170f7a3d5c2aa83cf0d22006426e874b0a5e0fba08bc0490ce21f143d0858b1e0e3bc410b87bd022e0f3c7428f668cc32d9c32a8629053208fc699839a886b0fa479943c58b2644a213fc0b7045a0b1c56484350bee09fa17aca970bc63fc40ea41998332218a137c5f918e1066613786610332197c33787cf0e7a1b84334834f051d066617a82290d7209bc330819905ea1b846a281ef014211bc32f866f0f9e1cf41e283a517ae308c8528ac918123aa42fc46699646155c50a466184de24ea2c4cd871bdd11be4e4855715710bd632f826f0cde1f1438c819913c6268a137c26f046209bc0cc910d0cbe19bc3e2871922460bd44cd87171b21))) (q (q (ReplayFast.packedGroup 6 0x368487c811d0966364c84d403984ba04e40978b7d027204bc06c831d0142198c79c90a50322051401c41398142198c06c831d1e720e145ae8139050e358c85380350b3a0ae42ff885c825f0284331812f04ba036418e8f390142052c09e89da825f028433180d9214e0c640ed803981b200e411782211e7202842ff859d025d076e06c80a1063a00e411490a704ae35f411088471a7e13d20a2c145115503660ed825d1daa03641148f471f7a0c7c35e834a81b309746cf825d09c20284331820f05523b5409e814509960362107c25d09da028206cc0a11676198c06c865704422baa0edc1db06760cf43ed41db8142097435e84e11b3e3b544914195940a155c2a989fc81430bd405090f9045e0dfc123831d0cce0ed4805854d024a0dda050c25904620bd418e8f39014208a45ae824100721ef40ca86651d52137c6798def0d8a1a442d282971da2094c2b7419588d20a7434840a184b2199417a831d1e7202841c28139068a2d7c8238fdb182e083a050c2590cca08c417a831d1d52137c6f780a103b63ea48528cf3041e065401c8221108d028605084691fad0966050823105ea364c12c8f1b04b90d1e4c7855714950bd612e89cf05e909661ff907904b10bd617a80a106850bd617a822104ba1af476a8af51b3d0bd6050823106920bd412e8c5b1d121dc412cc1ef02ee17e4295834704b234921a4c0a1070a1f621a3c5f90a56320a1a1c4e71fad0c6e3b88fd685ef1d640bb42f59eba0d1a12ec0a11fad09664ac893f0826259a0edc4eb0b1106864168a18825f00e40978b8e827f192c33b860e8197428c5ba868881430284123822900323eb4065862b027e076c1a1413f8142091c00c80cb0c5621342cd86631f5a08a4434813f0d06097416780ad178e420c01b413f8142091c00c80cb0c5621342cd86631f5a08a42fa827704ca1b6416780ad03421cca065c0a10452032c1a1831f1d9e3eb43fd4117806e0d4408e85228197045c050824700323eb41148fbd027e0d2406588a504b209743c387fa84b3028412380191f5a04fc065838504520b3c7c1829b1592096469741178142091c00c8229022e3eb42fc8277059e3e0c056829b04b30ffc5cc4117822e028611880a081ab00fc1f140a1886a035418d80a10e160bd412c85eb04421f8c75490b884b310d406a831b0cce1c2c17a82f70bd6088411783bd222a195c2728b670f02112c1ff8258877b199c6c385a507b60f8412c909a85ef1c2c06a84350bd6088411785e51df21f841de8ed51b3e11f457a425b88f63cf212cc25904b616c4231817685eb035418d843505ea0286335824f0142166c17b911485eb035418d843505ea3ce46b190a71b1e101c1f942f581aa199c18d84150bd6084c110822f0aca0bd45b386571b0e0f945dc80be8acb1384629856507ca443a2b2ced518a63cdc6c38bb8882b15942f582130e4a0bd617a8415104e1554460472581aa17ac385822f044210d42f2c31b0bca2d9c09e84f48e1710d43f546738cba196c58045658bd608bc06a86670636159409e8d9e8bd743e406a45e78b520fa486545e58cce229432b911504962d9a2b2ced51095101e333906320160ed45af8cf882cb059439284068a9b358c79c831b0ac90d661f482db897a35fa104c70b091106ae2aa89ca83071bdc0c18d3681ab00640d580d50c56185c16d871703b721a42f540d5886a1fac2a6843503de0d6433284df1d5217e4638860103de31c44e989671dca1e2c10983e901aa1fb40ed82090505153600c81ab0b5d13b627087831daa198c2cd8d5b18a510d61bf8019070a13b421a854d0a560b6c3b8835995160d64338454d9d52137c79890b917fe0cf409e88a51bdd13b60d58018886b0dfc1c284350c0213b454b8d45178110d61bf8019070a10d416d854d0b5f11ec888454d951619cc1acc7cf0e7a1f2c34d89d306b223f42a9898320ca27f221ac0191d52137c246813f0cea2d7c6f787c50b0e168c3c78af5086a16a216dc6630c563bac2f38f17167d0ae62d086630c563b4468d825b0bc906ae18e81ab0a9a0e94853839b05420ae20d5c31d0a9a0e941c2839b054206ac15c803920d208bc1bc82da85733ce40a287bf15e906ae18e854d074a0e741cd82a110020e14144886310da197c18186710f8a1f2c3e787070d361cf415c9065069e06ac47e454d8a9a16bc6c788808b5f15346b1822f214e3ce44e9847b027a16bc05f454d870a1534440c8630cbe21b4819887f93722412436c90d0aae23ba2a6c31d0a9a0e6c150839d1003274c0c8814b0f7e20022a6c54d13a5095e13882570d05153633f854c90cf0fa420c41838512060c22947e389be41bc3f1420f8d22083c42ecfa3108e01e2425c8a518a5211e06e82a518c520b62ab8b268bcf166c3088c1d0bcd20ae7a08e630c1d1fee57a83f90ff51f7e3ef8906901b13d4798864d20d9201e0c88fd690033ce457a8d0681ab432c06a47fb828a2e6206ac0d509f11fce6f2848e8fdb1a5c89684908f033b446b0904885ab168416a87808fd7050c4004287845e3e620edc28703b60a0a3f3c0191fad1f7e4b681e1127d16be1fc85ae8fb3241c2ab896c8f7f0fe44f2478380661e0a3ded0a51c820e7223ec47d18b510c621884608f63155452047a98b421e023c1c47d1e791e0623c86148efb2c742ab8a0e8e67) (ReplayFast.packedGroup 6 0xdac2c48bb880370494064801b09fa146c2898417079217b200dc125020e042c06680c9179a128c1b78bb907b2081400d455f902e2fca0a2cf7f089a03441ea8d6f021a32a416c810716a204045e2803b0122042c62e81451d3230342af84a1090232ca2afc1b501ca38a20a2c10716a2042c62e8cb709fa043465482d900ce04045e2809101ca033465c8579094e06e4743855f033e14dc0a28c34856f0adc5f78708804f15fc2c0857d004d15fe5f1857f0f71187e30f8a1284b7138412d461f8aae2c82309c34f143917fe52d8a750606286a2fbc02121c910f62fb843d168e10ec5a4443d887a10fc63f45f798ee2d142238c788bd71984310425f8bd609e412f826b193232ec3e98d008bd72d942e18b6304c22d422f2c2e5094e1cc47f045b98b7213d22f1c5951e4d095e2ca825702a517662dd8adf112e13ba2e8c01920121e322ddc5a702ed16e6272865109f6102c15f45b18d2a2d34223843b1695167e32b8d5f02562ec22cec11d07b217b22c9c5110fa908f61008039047912e625c85950f4e0a7466e87a906822e347928c631a7e41fa2c4c5130a36357a28bc5170a22357a2b8c5cf1f1d159624a87d0872b0e547af45638e7e2cd2020c04100f61fd40778c6086e31b7c1b8874a8ac3381c19c44e78c9a139a028c08d0f9a01422accc81190a18dc634454d8ca233745b34529896a16542dd8cdd116513b633684ec86170c9c185440d9d1243ac83c8488860b165418281710819148e13d872a881b16542048263205a08cc5b384f707ce1b0a1fdc5f30b260fec85d42d585aa00dc64a840d02a513be1a8876119a63c4a18ec4e11e362ffc1fe8b91063910e6130843888f319ac23c44ed864e431225ac3250969139e32886550c4911fe193811d08fd138e1918f0c86af1e643c883570f66221226cc5a10ad510e6333843889970c8c1da8f0c896b087c3cd44b38a62154c4a18ea90c3d11fe1278ede88fb155c2a9852d13d511e676f811d21350d76192835c886303442698430860f0c8c183446389c2118c23c8e110c0e1b0a23cc4e108c60a44191824c861713ac388408186162b82031c08100c50be607082f9085217ba231c4e10d7a181c3618bea80c702b40a0840b00c50f9e1fc886908f20f9a225c7a907f211e4161848e88730ed46034435858e081c13e44159b3a1dbc79d43a7847a0804741439d88f200da1bfcb6304a62f721aac56d219d0afe4348611054200da09cc0390271075660a85628307086420341398032075415f818306aa197c3388ff11c7e084c06c837f080e1f2c34d87c50f1e11ec09c8b2f07d2405c2ab8a4686ff00640c182bf03aa38fc10980d90a1604c47f8835510821ec41acd06909c20a440aa43558cbe19c47f88e3f0f8a1f2c109878f0d3603644c6840708f604e459783e9202e26220c1c183057e075432f80190ce2142c3e2872906aa274c39b90bc86ab197c33887c50e52142c098853708f62cbc1aa87370aae2adc83a837e86ab155c551851d15a9060e15f81d50cbe00642fd86711c7e1f143e187290e42060c4e990bd074e0d5469b851d0f3e1a620c1c65f0ce21f14394847b165e0d640c189c710ce1e2a1acc9bb0a3a275a15fc1d50cbe19c400c82bf06b2266c3e5869b0f8a1e3c23d8b2f19b204e41f490170ea904e623d8d7f1f7e432c25e81010c7218643fc84b50c2615b409c4359857e075432f86710f9e1cf43e5869b003226544cd89a508f612e45978979073a34e41ac878a857f075400c82bf0cbe19c43e28729082a15545288a59074e277437b44158cbe19c43e287290aae294c0c18a5a857f075432f8019132a264c33887c50e52060c4cd41d583aa3fc400c8415086a3504109843901b2155451140d9853a0afc05680ab0f5202645c6834118c60edc06c84750c2510e67f880190972178a21ac01912f612e417d441585f6075420a801908f62cbc2ab8a7d0a3a2a6220ac9a905f6006423d8b2f0a3a26d21edc2bf07b602b45c643e58e7e394217dc2fb0aae0f92203c3f30aa615544c243f39472155c4c143e58aa626ba1bbc32906ed0f8e233822687c313843038558827b199c3158b33049e17d409e43db9e1a368c41143bd8b362e821cec9a114f6287c5b08a70870b166c2ec437f9e6e2ab21bbc5a308fd09462cf825086a3138c837434b807239ea078c05701e10d2607b8e2485070f3421c425d8bee32aa06bc2d920f5009612e866b0b2617cc12780d7202a0a0c67a840f1b5e0aa406480250ba10a5e76a84e11e36181c6484283870617cc14b824f202a0a0c0828024868b2e54277433d8ae22f8219dc0ed11a10c7e32e865b11610c7632b8c7509e90c6657e8ae2860f092c23f42f5876a0de42b042e789b221da15cc38319f907e60cd81f88553103c1fe850c853f137c79090ff21320ff4279429b8532101214bc5f321d109461928250850f3cc40e784df048632240a3425d880617c42dc4259820a0b3a118c2310a62298a12bc29d05cd094e77b8eb2848f0b5c1e083068463299c2978a64845f26ac1ce422985360b9a097c3d9025d08862e68b68841f18ac42f41db819a40820c8cf411fce184a0a5c6510cca14a434441459a7e343c291413d8b361b6209cc29f01c504be6af8ed281b318bc31680e28143194c37f40398142036479c831d00720dfc335824f1dbe)) (q (ReplayFast.packedGroup 6 0xf5421480c3889e32ea020ccb700122d441df8bc501fa317400d8cb50b0603fc65480830202010435386ab0dda1db42e98cbd0afa030c2e283c102890efe1f88caf0192034404180cf077e31745c28ca900122d4465b8101003632d431d8f5b0d421aac15682b505621cfc3b68c87194a37847848cbd0bf6182c8cc8cb287e303240688083019e0efc62e8b8519520024030cb5102023d6c15682b50562321c6528061047a16cc65d43e5892a32ca1dfc00916a200ec65b80830202006c65a85831cc21a8c35586af0eda040400d8cb501ca033440b80a509922fcc24a83be86c70fc45f94009996e020c080801b196a039406680fb02062f1462e8583001232bc1b181a7033e2fcc61a83f100f232cc29b849507ca2cd21b1c0fb178a006c65a8009195e32dc0818c5d0b0604040728c570d661adc376876d0992030c7474009801232c404180d107aa114421485931975002600d8cb5092e040c62e80fb178a32dc0418101019a16343b387651bea1d74357881717e607fc004841709fa1414606816b10b107fe07d8bc50206317440b8bf301ca033405281ff033e14dc142c079186903566548c8701aa388463241ff81ca033440b80a50d16129a085c4851965036e3438cbc816b03fc1424083803632d465c80830aee32da041ccb901b632c405a8bc501063174081851481070244036801b196a126408080e50216020c00d8cb5093204040ff8b51020a32a416b82d3195a32942be87670eca37d43ae86af083e32cc1e888cd06c611ac2848c350a6e30341cb819a883f0394067860b18ca321c1008f09083e0ab41cb854f015107fe00d8cb50932040407281ff069300ec08086a51cc1020e65e80831952041428a41df82021a9431d410b802e3942041c09100da006c65a84990202039416c86370ba60d243b2876318ba1abc3ad80830fae040c0e18cad186a2d44606803b03bd02d606d8cb11972042c07d8b51003632d465c8101099e02d465744cf8932450a05accb307a203f462e81b901fe32a4036801b196a126408080e5016a32943d58df5082e10ae2808cb6816b016c65980fd18ba03fc65480fb003632d405a80d50586397c11e40d596a2035464340b5837201b400d8cb50932040407286a10d4e1aac05a86ed0eda133c18081e88217042c355876d0202006c65a84990a4d042e07d8b510036042c65a40db803632d465c849901b610ac6598511178a03ec5a8857d0ece1a94085c4850215144665c801b196a126428886b70eda15f2288ccb901b610ac65983dd019214445a88105020632a462e82d905a632f4652860b1af2319440b8c8717e643ec1008ac08a9f067c61a442b803632d424c81010afa1d9c3b286a50eba1abc2158ca901fe04240828bc518ba2d4401d8e608857040400d8cb505ae0b641698cad197a32942bf8bc518ca321c100854f195e018431d8b51020610ac2af8c5c8a9f2cd429b853d0a9e30d2215c0d101920f542288037085635bc2eb90828aff03ec5a88cbb197a006c65a812902171fd465740db803632d465c849901b62f1407d80fd0afa2d4462e801b196a0404072810a8afb040400d8cb50a4f0394264410b80ce1d9c3b186a5002e000c03d40db803632d465c84990202042c62e810301b62d4228acb510a2300ec00d8cb509320404661410b997206e4048801b196a126408080e50a4e04040338b5101122262080c01b196a03442198cb7088e110421d8b51195e32c465d810501f6040c1ea812919522f1462e8429197a18dc2c182d90a2232e408081b90faa042c28a80691819144600d8cb5196e111c5a88105195210ec6588cbb088232bc0948cbd05b2126c219810318ba160c07d8bc5012218dc0728e99181a01a40da87e4894f2fcc1dfc3f11965040600d8cb5196e1104657844716a2015421d8cb107aa10cc0688429197604a40808f008217006c65a8499012203943f24107834e372486f4101819a033c0648b8d17220efa00dc101020e2f145a88eb3003632f40838b5102160bcc65b44459f2a30d2179c445087e32bc086ccbb025232c2085c6a30d5e006c65e810716a204045e2810d19520bcc08543f1833e30d408f858485e73d6c63282ad0562321c1798ca48217041c0868cb3021632c43248cb302160fc4658410b996e1a843a6801b197a041c5a8806702022f14048810b18ba0434654849d119a0e2c28084a687e332cc00d8cbd020e2d440808bc5021a0a140948caf0b760fc2253ccb9028b1a1c656401b996e006c657810d19520b640838b5100ce04045e2803b0122042c62e80e5088a398435081451972129c0dc875a828b03940838101178a042c62e801b195e2d4401d84451cc21a8c35781451d6e30d20a2c6a30d5e1a840868ca905b2041c5a8806702022f1401d809102163174072814507161d6c65681b5181a077e09281de894b0e5c65241df814e0ac47ca8ca4828b04340808bc5021631740a286a30d5e034406484a5094232c465983dd1e961514269881703b63d046b78bf30a221a0c2e690830bd9051635186af19523194643401b821a32a416c810716a2019c0808bc5007602440858c5d01ca051465884a5196e10fc73086a10d461aa43a6838b0eb61abc38a8cad037206cc0da8cb9186a303400d8c871cd20ad40ef401b824a041c08580c90036060465f8ea70cda) (ReplayFast.packedGroup 6 0x7a43e48c3506021f5a01dc067037212643d586a51c61005e0008bc501f62d4403380ff1952001c65c801118ba06e400d8cb50af6126400286530c9e195407280cf041a0a8c48c8393186a32b404983c1180100060038cb90022317400d8cb50af6126408080e5012213243b287630ed21abc376803f03ce029400080450076005c6438b5104d632a417f80a8807f00fc5f9801118ba0024066819f050900fe00d8cb5000e32e40088c5d0af6126408080e50086069c82a80a48023001c65c800501a203340678b7902122f14654801117e6011c36e8053055a0ac401f8ca5186a06fc10682a3034604540c44053808e1ac406680cf01a22de45e2810316a200ec07280a6808f033406780d116f22f1408181df16a10046004800719720bbc61a81bf000a004410180cd019e03445bc8bc50122040c5a8803b021232a400d8cb5000e32e424c81010c761ae435182d705a61abc6568ca507260a8c15687a48023033406780d116f22f140818b5100760424654810101ca321c447863a8013001c00286550a96006c65a80071972126400280cd02561f040c98cad073207146528009178a03ec07f80fd16a232a462e86bb0af60f0437685c4801300143e08cad025603340c98399194a001c65c81c5003632d424c80e5001232a4084810518ba2d4403383491be50026002812b019a064c1cc8ca5012a1f0465682dd000e32e40e2801b196a03940088b51020631742bd800900f9004600d8cb5000e32e424c81010076468a004c0071972006c65a857b093204040728ff2800f00240ed8f1b196e00445a880fb178a041465480050012011c62e80610202006c65a80e5019a160c029819f010630d4659803f225e125419d83890732000400384bf1949014e0088b51000a00240238c5d00c2006c65a8e8f0dde1db403b805307aa16346584077803632d40238c5d000a00240308e8f0dd21abc0088b5101f62f1407280a480c306dc0da8cad09463032029c0fb178a00143278655019201140218c8717e604840294011808e3174004801b196a0344066807700c230340da8cb70b0601e465883d50852113c00886a70d561bb43b68c8d00fe32cc04180b51789020e0d3836280ff006c65a84950af901e6282842e80c301dc0238009000a049c7358181000a0024066812702ce0404064805f17220fd41fe8176808f011c65780c901a2033c5c28ca9019a2de45e2810300c1011e06480d1019e2e1465480cd16f22f140818b51000a193c32a8101003632d40728047186a0dec7ad81a3055a0ad45f98c87024201742f6834b0792169c8094047819a033c0688b79178a03245c28ca902062d440808f5b007f0014329864f0caa033c15682b100f10026002801b196a13f40048caf008e2d443fa86a10d561d346ec873f0eda0db46588519196e303401f81bb195a30d444d812b17e601fc62e82ef0a6e151459a8cb280ff160c2b28c491965011e0048caf09fa040400d8cb501ca041407d8103008e32a45e28c5d1962024428c8cb7181a160c03481b5020e108c5f98cbd00fe1ac43ba853280ff0014327801b196a315c76e819f055a0ac461a8ca509162dba023c009195e03ec5e28047003632d427e836d0e9e1d7435781fe8013006c65a80090936125c0868cbc80f32464652401196a204047184009996e002400880050c9e1954080801b196a04140818ca918ba160c03c852507aa114484c85bf0d0e189c65e40798206317407d8bc5020a32a402a84fd000a193c32a8101003632d4064836b024e146428f8cb1010e05ac5f981a70086307c65983d7172a014c1068381059225fa008c00909fa040400d8cb516a2004462e858300f2303428c8cb119421d14299407980223174080803f1ad201063538e30807f13f400281bb18f630d2008c4fd000a040406880cd019e2de45e2863b0d421d346ec8011181a06ec7b18c34802313f400286530202006c65a80d106d6146465884ff119a072c34383c919660e4c5d28186801313f400286530c9e1954080801b196a034406780c9195a00445e2800918ba040c5c28b5119520b5c01f81bd038230d46068519196218ec350874d119a32cc2cf80d4807f2d4401d8091020203945ac4009995a32dc0048b51020a32a41e082d7036e00445e2801b196a160c04888870cd100260db8011178a024427e80050202006c65a80e500ce00ec65b85830012398435086a71bb21d6c37682dd075217840a88c35181a0e647704011803632d407d80ff01fa2d446548c5d078206dc03f8cb68013160c7258e60800b006c65a83bf178a01046578005092a042a002c3bf178a32dc0048b5101fa317400d8cb50b06040407280051d363982002c01109fa010465783bf178a03f462e800916a2020c00d8cb50192001401e803f17e6321c03c8cb1085e303428d85130b3901e600884fd077e2f1407e8c5d00122d44041810101ca146460681b50c1100460208caf196e00245a883bf178a03f462e801b196a160c07f8ca900ce020c08080e5019a03240a28cb1092e063465e82d90c6e174c00891310ec63034001803d007e0e2c3ad8bcd17e6321c65681b3023a0dbc61a83d90bda150c03c418d877e2f140048b5101fa31740808e31003632d41df8bc5196e03f462e858301fe32a404180e50d4e1bb4343818d195905160208caf01a2)))) (q (q (q (ReplayFast.packedGroup 6 0xb940db807f1966025c00b8bf3007e2d44033803d01de03466d98e60807f021c6578065195a0b9465b8cb903ba005c0648cb100da00fc066c487196900fe03f8cb3012e03dc2c1803f21dd03262288e990e2502d603f8cb3079a005c5f9804b07de1d0c3a4873f0d9611ac09a8537033a343c61a40a580fe32cc1e6801717e6012c1f7406580ca020e00b84fa80cb32e4041806516a232ec0ec8001095a2e0c652827304f2321c65480db03f601fc659801717e617f463580a3890e2f12032ccb903b2000404184ad1706329465b807f1966025c00b8bf301de019421f82f3196232f47bf88c905be13f48118c0c80cb03bc00b8bf3007a32e40ec8001010612b45c18ca51cc21a8c3578487178a069c05185cb056601946544083996e01fc659801717e632d400a80f70b062f140418b51007a01142238e61195e1aac01fc76d007d020e00a8bc5196e32d42c180f71972077400b8bf30152029465880b5195e020c3f740b59976117405a80c184f232ea05ac1dd002a2f1465c8cb50152000404c8b77197a32a431b8996814b000404c8b77197a076403f8cb3096e02940718b8305a20bac6528ca90ba618dc3b582830eee32bc31183d508a23a82054ccb7002e10cc220843b1fde32bc65880a79d3205ea052c07f00022dcc0ec8b831f75005600b8bf3034e0052043c0171fd9020e3a387670b1901fe03f8bc5002e3f9203fc01700fe020a042cb3d1ad618d2041c01717e606b400a407f890213ea03ecc87056a32a465d801717e6010c13c8b5101ce3a5a00ac015010501961368cba802b00541398cba802b32ec0418c87002e2fcc03f8115186a026c0898c0d002a32d40768043000209e43e68ca902de0ad47348cb718ba1ad42c18cc100ca1c5406081b9195a0c2465c8b7700f9020e5a8801717e632d407680431d2d01fe65a80ed002e2fcc0218f6a80fb18dc65e4015996a32bc00a8441196d005665a8caf002e2fcc62b86b10d9203b47b3801508bd01e600b8f3080ef14646ae4061902e2f12028c0f503c5011e00b8bf303ae07340e98c0d18ba30d40ce841c808b1fd471a8564808300e40a3403b886611445a880f3007500fe24283e5099100ee24285e91965006e7dd8948802f04c400d8cb5196e005c01f8cb100823034022805116a203cc01d83d5008e25140a1817f14ca27840ee80530a661dcc3a28dd90d4e06ec31d90e70dca06ba029c4fd0a0610a425b8cb8808f00fc658803b07aa13c400d8cb500a22d440798cb7002e010460680450002160c2bb8c5d197212dc0e69099085235bc27e8047186a06ec6b486a70c76439c5e28c870132145c68981ec808f017c04d811f17162dba01dc05116a2006c65a8cb7002e00fc6588041181a01146578f1b0fea1a846ec803b0b06011c62e84fd00a500ee3fa86ab0eda1a9c3a285330aca13f401d4051803632d465b8017007e32c40208c0d008a01a46b68c5d01ee160c0da889d19760d4413c88e3195232f42e9849b05b21a4a022c0690882111c6578cbb16a209cc13c81291ada321c6548cbd18ba03e424d82d90c6e160c0da80d3178a12143f280971965010600b8cb7003632d400080410882111c6578cbb16a213c40b58050808332dc00d8cb5002e00fc6588061197215dc4a2816b008a2d440208d5c80c33a6478d8d72808b32cc65c88cf15ca343c6084041996e006c65a8447007e32c400b84fd0a3232e42bb89450a6605a43a2804118b900fe65b801b196a000401f80450b0615dc62e8cb9039a05a40f6403f807e137c2088d7480a706ec1778c34808b00fc27e8cb7003632d421d8017128a14cc0b5874519422d4201fccb7003632d421d80170bb21404282803f1972303461b81d71d4631742c1889f13c21cb40bb86670639005e65b801b196a005c75483ff195e3c6c0298cb108c20114282803f02d63032029c45716a21fd4355876d008e15946598e890b9e32f424d87d0808b0ffc78d8caf1d52005c2198cb7003632d40228cb108ae2d443fa86a70e8a14cc023c5830aee317465c84b71aa501161ff8caf086632dc00d8cb508220db423087530e8a14cc2c1857718ba32e40ba81cd2211005e00b801b15d900fe2808505197233fc606401780360ffc042801680773574659401b8002006c65884ab00760ffc26a403b86a213cc26f91351975006e1a88cb7008e317400d8caf09e63c6c21b83cb09be0da401d8cb909a215d40d881d903a6075c1b98c35181a0464282814d0d9e1b5c3a08779007d006e65b83ff0812011400d816b0d7d01162408cb3093a121c1e98bc508120ffc023806d196e0004606850502ee32ec022843f0f9a2d42022cc5d181a06d4074813b02fe09cc13c8c871952011463282b50d621ab437986d107160b4c0dd8cad088a3292023ccb7008e121c1ff848108122f1465980531ada05a45a88c0d087e141466d863a80a732dc35f801b80362d42023ccb7195e13cc78d84df1aaa0bbc61b8cb9186a303428187bb0c6900fe1f681390a6900ee7498cb1086e17642828501181a32e40eb9050803710fc0bb4017807200460a3812309e5002679d8fee800f10547f74005888e32da000c001178a03ec5a8806701fe32a40038cb9002231740dc801b196a15ec0048499000a040407280cd0076329400b82ad1c62091c35086a70d5632b4376876d072a) (ReplayFast.packedGroup 6 0x27cc20989e8802b196c22485c68017027404f86148013084c68f4005805600c446b40018002002c04380c3195d0006002801700023cca002c00b000a10a41ef8001002e13e2002c001195e00a45a8800b00fe32cc25584b7196a32e422187f5008a1764350855d0ac500060148b5100160f5400084fd1efe10a465a8493096e32e465b84470aee0052000c00500522d440178cb501e601fc659800b197604a465e84a107aa005c5f9803d001231740008cb7088e01ec355876d21fa132465485771972073428c84b7213205f45c38eeb003500160178cb500522d4400285d8805f002c03c8f7e805332ec65b800b010611441ea800918ba000402a808d02de3034029801717e6044c03f8cb3005232d424a8097025209cc13c8cbd190e32a416c80f90c6e1d4470281c30382329465c8cad096e2e22014c00b002e020c7988f7e8017002c0048c5d000207240f84015802e2fcc01e8cc2801732c46068a6d0016303403f8cb3196200bc46680150d9e1d743458537008632e429e8c35001231740e381c3002e2fcc089807f1966127404b8197196e021421d8caf196a32ec13c8487005232a40758bc4808732c403f8cb3181a00bc466800918ba30940288cb480770e5c84e401580fe32cc6588c0d07a21274005801717e6044c036800918ba025c000909f1d3e04dc0dd889b03620d3465c8c35195a32ec1398c8700920054236875f0d1e07ec6528b89072e15b40cb40158002026c5bb807f002900be00b8bf3022601fc65983d1093a00043a787530eba35a42368e9f026e06ec44d834d197230d4656809b16ee00567a68fba80173034658807f1966005c5f98b51007a0054017800b119900be5a88cb1087e32da00acc0d14da32c2005c7530eae35a435580b3213d00260058043195e002465a857b002a019c0368b51196232ec13c8129195232f431b88d4802b00240058cb50af603dc03f8cb3093e06e404b801717e600540d48e86802b002c00a8bc5008632bc01d8017008e3034025802f009e32f416c82df19521ff4652402f801632d4658802f00a310ec65b402f80fe32cc1e88df5001632d401784fe809f0f54798900c8097002c00a8bc5008632bc02d8099001232d42bd80f70372156c03f8cb3002e2fcc00086eb0ece07940f48d51033a0c040578c3519520b0416281251a1e0d147fe8548808f002c0048cb50af603dc0dc801717e6011c654804f197a012c36886eb0d3d012e00b8bf30226010c657803b00960022027c2d1001600545e2800105be3294160830e808f005c5f98113008632bc01d8009001632d42bd80f700fe32cc24f81b9012e035c65e8047099a1d9c368804ba1be04dc27e8c271961011e00b8bf30226010c6578009001632d42bd80f703720c0465d81e902521bac65886d1026d010e005807f208100ee004800b196a15ec07b807f1966127c00b8bf3086600ec657804b079a1fa201dc0431962002c00a8bc5001232d42bd803a808710cc03f8cb307a200240058cb50af603dc24f84c90ece00bc6fa84fe807f252c27c402f88560022005c00b010500a604d800105a2038c2578cbd05ca0b7c2528cac801732dc0058009037215e401481e501d2028a014c6e90d5e121c00b806117e5002e00b8bf3034e028a004c1dd00fe32cc00b8bf3197232dc004849d092a12846588cb5197a00bc0058b51007a39843508dd9010e32bc2268e9907aa303402990de8017077465c807f1966002424e8cb1092a32d400b8455001600fc28c8028807f005c5f981dd181a05ec0898fef11da2f12017ccb7002e000421982f316a232ec2b888e30a32008c0bd808c8017029c35f4009996e32e40ee803f197a002c1798b51001232d400a80a91789002601f8cbd196e002c1798b51001210cc0328cad036e32e40ee807f1966025c00b8001010e32bc35f817b03ae3a643ee8cb1194a0b7403686c119761c541398279190e2f24654400b807e32f40328cad036e32dc65c807f1966025c00b8bf30002002c5a8803d01de398406686a30d4e0b7435786ed0fba010c02381d3178a160c61a8cb5033a0d9c2438cae801700fc65e8065195a0024005804f05ae0304654400b9972077400b8069001601b46068cb1005e00545e280c9016a32ba017c06d196201a46068519002e232422a802980523a4a004ccb903ba005c07b80e901ea32d45e28ca9013200bc0eb817b0011013e65c803f197a12ec0328cad036e32dc03f8cb3012e005c5f980011c4e1b043ad86af0e2a1b9c0218bc50132013c028819d015e30d415681d301c60bb463e8ca880a306dc03f8cb3012e1d6c3738df90e8e01447478ca9196a136c22d80a5195d010e0db801717e6069c00a8c4d00a20ab43428ca8807f019465681b71972077403f8cb3012e005c5f9861905ca021c657803f178a010c07481a7002a01f40668b510d7e05ec4648cb100da0f444548efd04be1b9c0288ca8819b019c068407d802e2fcc01f8bc5034e03a40438caf00ca32b417281b7196e32e403f8cb3012e10cc03e8b5100ce10fc6fc8cb108423a64606407d886600fc5e28015002e2fcc0d380e9010e32bc0328cad05ca06dc65c81dd00fe32cc04b800100aa02340bd88c9196201b47138cbb0d5e09cc03e8c4c807f021c6578cb71972077401f80d316a202a406640d3888e033201fc065195a)) (q (ReplayFast.packedGroup 6 0x7c1968def0522102c695802c808300e4032403580460a743f886651d52001c26f846901b21ea46af8f05068206442468d2b0cfe15bc14e8d0f1e4a0e7c19583b902bd008e0038019118a008a019c5730679008e011834318363aa426f8021006200d419484f5031622ac1744023800e02a402080230136199401c8ea909be15440198047028e00dc1c78f331abe3eac17140478072154485287df03de199426f8031023e04ac4298f331bde25dc2d280470ace063c2838569182e1f542eb814b09023db42ac40478e72065c0e8814a806700e42a8809b03de1f7c5c6880709be37bc4558b9d04dd008e75484df0042007c011840b006602b42488f05084a1fca020cb7d1fad00ee0ab8819006d001e003809f00ba013c02380250cda137c7e4812f0072106c27c400780ba08ac0238041005600ec0038eca8077011c7e4866d00ba137c6af8041049e05741be84ed0056009427c80a10076031460b848504d20b2a062c1d1200a065a020c09f00823cc204fc0471d521cac87f84df0bb640ea02ec05d02b6137c7548ecb09ea102c04f403b8cda0574185803b06f9017626f805d09e9027e88e80470cda137c292913707aa4264003c4df000e093202ececb00be00e402e404f808e3f242cb804f045a447404f815d0a1a0aa42de80c500ae09dc16740c5845a447404f815d05523cca04fc0471f9210042ef404f8802011c7e48599004a137c116911d013e007c207804f09f2015c0b18439059d027e02384df09523f242cb822d223a1434276829f0182009404f8261153d027e11685970b320bd421a405d800e051a023c325064e137c754848d008d00ce26f80ad052201740b14025807200943298325064e00cc0e7809f0c2a027401b8d2b0485027e04f839c8067137c1488025064a0c9c019911d018903067f78259011900ce0128653001600941928327089600da012c0251e6100b60a3805d00ae0b34306848e804b19b401c8fc90b4616840168025006600dc88e826904aa2f6c0a3403389be30aa012c4df22421b0c012402d89be001c2794025a242090c2f683b3028d001e1ff8007004a0574193866d2185009633680330056007c018867f022d001e06b84eb02ba0c9c00f80310cda00e464d82870e2e11fc6b285dd004a1afc13a8007011a040c16780cf054a00b40608559122500961938039050e05743368c9b09d600cc015801f0062045c127837d03b23594012811f05020bac3d682870b7e2df40bb887f1a1a130c69684b31fad035e018802b00661b0a02ac4fb00aa228206ac59b09d2137c798871717fe17dc8418b8d0659034e3ce90790dbd034608e856b2105033611a85208197032c298852d08fa1dc42ec40cb819613741a880390cba14bc033872f1b3a0ffc79d8123026219c46d387c5062a1c640308339042636043b080f1051a1b140c140cb9daa367c78d813107d21dc429583190286019c2858a8519ce032c3b0831d042619642b040cb9f0e05da064c73500c1031e01c806681870edc1cd40c191de242c0f0890c816f385c03040b58d020062059c0310056306a003c057000d02a601c838680b7016c03040a7802213ea052c81b1e91001600f8004814734641fd40998b361362043c5a3060d01ee326807a80e744940394085a24a13ba041c38306b901fe77c829a804b02dc012407d9f620d1203dc12d019501de1d884e280cf29dc0338a6f008629c403b858b13462f3c4ce407780f6019c537806f00ee19d43e2878f064216a203dc06714de04e453b4077808629c4427823104f6246a033c0670087010c427807714de0894204854d09e501de03b87850f963a7453b40778642405a037c7711335010e53b8a1b008629c403b8a6f00f6268c53a878d00de0abc772407b80ee29bc0218a710cb629d43c585ff07d207d416d899a80ef01dc4cd8409018d01de0218a710cb6286c4d18a5b0ce21f2c34d869d14e9010e8868a6f0272010c2cd824f109e2ccc4b185f500f604f4213811b00ee360c01080310e3501de1278b330bea258c5ef8b2f00ee0dcc1c1805080f718ac4b1866b076a0c8c6918b2f00ee0df2021c043139a0142021d10d008501e631590148087266c53789a30b16286c030828b09c201e43d1860508ce316c60b84f914ce0fa432e804280f3268c3c4803c80cf44345384065a22e2d7a030c0610ee242f2030cabd00ca018401c8a5300ce1b5453e406780c2443455b8abb157a019403080671552196c33787cb0d3621e42048165205a2ae42948c8b05a9019e55e80650cb619bc3e7873d0f8636243e587930f8a1c64383834d0072294c0308aa708260cfc55c85951e4e2a8c109822d06660ce4514864706060d3c28787b70579019655e8061154e14bc0b88aa880c32a9c43c8ab5157a04e449780610a5e148c554406180c200e455a8a53157a2a9c4e188750cea0cdc7f887c5043642f43c787190f42138418683351eae19142d483e909f2106462d83e31571018655a803914a62af409c892f02623cc4554865d0cde1f1422c8a290f1e21e427d83e91f8e2ae425a8c1a80b7155c47a4053880617c475a405185c2246a00dcfbf09c23cdc00d8f28809f16f42da85971929012e1d8801880930c8c117404786a230ea022c22d04ad010e77889a2807b17047e3402f829229d2014cdff1f8d006e02b8d4a802f) (ReplayFast.packedGroup 6 0xc0068213001e178c06a400f800a000c04c878f011e04e425a800f07d2102c1fc8b67077a405c412400f80061ca460c8419018100363948099065e1c6419c83330262191432080731a860352002c005065e000c0488095001a003c2058409074e08f42428bd104e22f2a007c719001a084c5968338801b000c002800d0816054c009847b0e0e024404a800e8027102c3838091012a123c02b8f37001f003c605883b0aaa1ffa007c8bd0aaa207a006c351011e1c64063800f000a1ca460c877b0e0e1e3c00185fb0126025c048809500b219143238313002a0a845b3800d1a3a13dc1f481550082004c19885ad177e2e9c41f88bd0c160e5c78a853f178617945de4041811e000c00a82a109ee2d9c0498097008212145f68331186100360478003001e005415080370626003405c8093012e04c408f811d0672017434b8ebd00be01d45a1806b1895017e001860d1e4e420c333807a80bb023c00182a1006e047c3618093012213045d6860b0c1a02a45d9840521063e5c41283651d12017c5d4401586261914001808f00ca028402e8631023e229401b8f27002a01ea050c003011e024c04b80951886185408f88a480bb000c0478475090a054c03d8015006e047c05787b50746033c02e407b81420262032c3130c8a02640478d1d00ca01ec24284f7002a028609c886480f7025c04a8c8f06622fd2032c091012a2eec1988012802b0264001808f00620ddc2d18251057e08fc41286190029016600287190e0e000c04783350262347402c8b67010e031c04c8091012a04e441f8f1511c9016638c8d99066901060478003054200dc2428059018e025c7ee8397024a1ff402080650c960df41328ced0e1e3422032c003027e195a02cc0c70126025c6278fdd072e1ff40324041811e3014054400f8caa0c4419a813120d20a445c64005818e1f3c39e87190006023c14e87a907b6000c063829d04260ce4199813106223c947868c63074a0f0c17e8809129613e424280408007000c04c80a11e0e1e8c3e387890cea3f1c88f80ca8007001441280030f8a1e8404c8095001e1e34050400f812e0254474858f0c09001600187c50f421dec39480990032199c01c8093012e025400788e101aa0c8c1da86030c32181400286890c86036c45e400f81320064007900b0132031c00c83231ea2401426b808f0ef61c1c04980970122025402c855b0a8614fc4618f1510760a642a64059813200643d08d230c32180c050400f8132006404b8095001e3d4480a8ceb0be608cc11190ed19be151c623400f801e17cc369400f81320064193808f012e0254007835b19d617cc64a8be507ba337a007c0950be6335a002c0030f8a1e8404c80190cce025c04a84e118a63d442c3860511c1000e04c80190ce219d432d80cb104a00140018323139a026400791230fed003e1e28946800b340c2388297128d000e04c80190ce2196c4128003049e026400c8675019619c432d865d069a025c04a800f033600146bc8c1307d6329a007c09900320d3400780bb0126025c04880951756310c61984851af2120c1248c3f188231140fb86fc8007026400c8667040e000c02c80dd077607e202cc19b040e0aac36d803121460df2001c20700b2026400c86710cb6209433a80cb069a01ec15384b1000635e45fd8da480070ab400780030176024c04b8c3118720874124407b81320064338865b104a19d4065865d069a02c405e80b90176024c04b80e1077618cc780807b18720fac601814f0a32315202cc099003219c432d88250cea032c33380590402081c8548dcf21da427416180dd01c207e4260807b9af2349c6d2405981320064338865b104a19d4065808f012e0254071819b000a109c6bc8cdf116e08842e7805900f62e82002c19b000a0332071c093012a30f41388c4681b7156c29f40d790ca3a5442840d590f62142068c8370e0e024404a81988193024404a82ba818f204c2ab888a818b04e404c402d805a019a060c8110aaa21ca050c8290aae234a04cc8310aae236a032ccf118da0f04670405f8b862eba023c091012a011a02ec08f01c60d3404980950c6230f45bc80fb01fe0d841af86f4809f1bdc42140479e2a41641a74041853a38e40ac40339fe200ca01dc029134500ce01a803b0cea1f3c39e87cb0d3600e4019899500724194017403b806a00e401985a70a5a14c40bb8ea9133100d601c8ff100cd00ce7f88557018d00b62ab880280570324033402380be05541fb401d80460074003802b224218ac42680391a56199406a401d804600ac8908007006a010433284df003a3b2c798804f0d85007601a80230056448400e80070082199401c8ea9015200cc8129071007600dc093802d1e6620ac262867b0c1e120420482f6805b02a4060827304fe00b201dc0230cca137c0278f328057001c01a80230cca00e475484df1d96011c027803b00664094015832c806716540bc802c805700ac0118ea9204a20ac0938033098900ee26f866500463b2c01a8047009e007400380411d523cc4068803a809f357c2d182288077010401c832d007602646f7404785fa00740038023006a0104332862b0a82185c38b859b109a0a2416080370256420c69580a903de2edc02d88f70e4e23ca016c0a903de31c43ef81390c01007601a80230072001c26f8021003a))) (q (q (ReplayFast.packedGroup 6 0x4c54b40258a62400a007c555001306544e9803913360024021855713820c5400784c313fe14c433a8faf1a161f143e587c30262084c34d8d391a3a260c4fb801d027214744f589f90cba04f401289fa8087002401c806713ea018418a8043160a01145868041048a350428e87c51b4e256c10d8b070f1e1ca40078133034a0e0c127830d072207f4000404580862c1409c8b0c808700240308acb161622e4007843300862c1c4ad872314721ebc1828b08808716fc01c8067008a2a3c2d38042808b1b8458640098012011c3f3400980720124023800915262c5c022802e801300e40048a5915a22a0c022c6e10025002617d800f001a0c4c022801316262c340f084c30f720bf41818a430fe2208c004861e808b003c3708b0d00a6130c022873b14861a6c69c4053961a0784022834f1485012602389d1135e27d44fe89ff0032004c32f8b2b0f6601144c1901d001d011e7eb80472016132c003819500a6011c2658195076a199c0248b090ba2093c5834053876a0c8c53985570ba2014c4fc40478712003c02087cf0e7a1f2c34d834d13a606542038d39207e0d3c80d901d0936131c17281b7075e22d4023404382e22c1c0518b0480270d3409c8013178100562d1803105420ca4032810f1c19004e1a681390cbe00e433887cf0e7a004c00e806b220e142a009c0730b7e00542fc80131842142a009c0730b7e00542fc8433007200bc3b880130aa6010a00ac34d027201cc01c8015133e01d42198039005e1dc42aa801280eb04e453485bf00e2103403a40158cbe0d3409c80190ce21f1439485fb1c7e142c109813100f22c0c4f788af0e6e2aac06c8359146a155400a407980e6142c09890690b7e3cec038842d00eb104c2978d2480e70d3409c80190cbe19c43e2872900e6142c098807511be282439b8abf06b22bc203ac34d0032142c098865f027219c43e287290a822f3c1448d37138a18ac75585b880e70d3401c81391a61008e27083590aa2008c00d4071810a05da035c02f0dc6184c52e40658652253202fce2300f9017605b806680a7093c76b8ea70f2d0106338867500ba010432d865d00a619cc57d808104ba254a029c0410cea0174338865d00a62be44b2823707c22b1a029c67500ba032c315820f0c2e1d84029820118362502020c0410ce2197402e8675019600e432d813d14d5010633a805d019604f47f8867500ba032c338865b0cba190431f831f146e12d402083350e3a1e142d483e91e362bdc2aa89f0808304c427d804109e901760b880070cea19c432d8ea902ee14c40278d0d0106306a02cc1b7093603dc1d780478df6011a027c83d0066232a026c04d0d99000e0018f42809b000c346404780061b02020c40b16cd00b613380df02c1009e62d8f36801f003c4fe85571615003e007861d0027003c7eb828d0272004c013801d217a132c065802d0cea1f143c78fc714e500b60068d410436007409c8027019619d43e287a1217a4014144807114e5009e006824500c219c426590050f8a350458482890f42086c0388ef0802704e40068013048a19c43e287c3003a1474583813d161200962c5907c802700340bb801318423eba009c52d0aae00744f5400f801e3f2c586400f801e00341f98013004e199c77c8323076a402c01283ad0526049486140279fe200642fd80b5159a2a4400ac0030cbe0c0c7f888bb071238fc34c850b0ce214ec0fa821505ca0eac3e287cf09361c1c39e834f01ee1b0438282951e2a069c4fb4013958a0c0c0138ae4801f003400780150026290c5898ab315a2086418a830316720adc68f8a95162a187c1c2813c802b00340078013002a00967f88acd06062b340138b04802b28ec513801502721474754813d1479005651f858b1d52032c51886750cba2c3a009c3ad0426004c5218ab315a20c0c15b86811629004e10980150026289a00ac01515420c0c0138060802b084c009ce170e3e1f3c34086752246032a007caa5001a2b9c0bb800f0426098c40a400f862a277c199871f0aae1f3c1228670801b00e44cd400585e202745c48bfc8007003c04c80050f8a0034338865b104a000c09e8099000a1f1400686710cb620940018013070a05da009c099001a00143e286750a6219c432d88250cba013404f88ac801f026400287c5001a19c432d882500f2000a006c0050f8a0264694800d000603144328045106a218400780c7008e0784405400f90d6003c04c400d8132003442b800f800a1f14694400d800a1f1404c8d29000a1f1400180990126025401c88430416084c33a8861027214c4432888910b5001601c800d0426003c00280d90005001639480c70126004c002804f1089001600980050e52026460c8d2910ad004e00780050e520264338865d0026306400e88708027000c0128848801b0034009800f0e32000c04c808f097204e406b4013801e132c001400d800a02640068670801f00e400980050e521c1c0018099001e00544198c191d3a20dc33888250cbe19742cd88351f2e20e200ac0c70122025478a885504322392007c707001d004e38380030b2a3c9c1098039001f03240028719013220cc7e18332801b1ca438c8093012a19041c883331089001600280390059001639487070006024404a832f183200140068837181603542ca80d11e4d0036002832f0e52) (ReplayFast.packedGroup 6 0xe946eb8013059e121c001401380120bf42c889368007093c3cb85bf058e0a046178d65076216c42f586f1087a124c0098002803f010c0028007223a003c20583f91722004412780150032000430e80410f8a1ca401c84f51142203427286291ffa09dc14482cf090e007c3cb83a500a20e3402d401f80e2002401681610392180421e401989ce11e427a40158002010c008824f223a003c20583f91722001c1568383183602cc6078edf04fa12d430384631a1e37f406584f10e0500060218011049e19ac2df911d001e102c1fc8b9104820014003808d02e60e0c60d80b3181e0be476f8001096a118c85d8d0f1d7605bc065827918a2124c6378c97002a338a008c00f0816090488e861d008600140038011011a0e0c60d84b501961b1a008c0050086001c20682ad003217e40084019800a010c0038071055a00241e785f900e2034c5bf848704a62f9a008c043000a01c41c18539090e0dfa007c61d223a0904021800f096a00440218005000e01c427984fb1836193432a90d90bf20dc2008c043001e001c09e400f80860014003800f1aba12241a88e92801f010c007824f0cd600e42798f1b09f6194432a823b002217bc33e8ed6801f18740028043000e10342fc8043000a001c065807100723c6c3a582b9003d0036015801880170d3402087cb0f9e1a6c39e903f1a720d3c80d82e500b1002609c800900463be4005800d00821f143c78d410426003c01382cf058e02b414c8b6709e60b3c05682c707d20fe42d490170b0e01fc5088557163d009e007800d0272008c004800b00821f3c39e87c50e321e3c17e802707d20fe420585a9202e161c3228335005201fc50881a9078e2b6a014c3231df20e841cd8c63074a252c1e18ba115b5009e01382c12009009e2478df10921003e09c80410f8a1e84011800d1a82084c3c78fc707d200241918ef90016003c013848f015a401414c8b98804f119c2418ee91e05003e01184890922119c05680ab1e06003c14486910742318c01f400980160014038800d027201043e18d890f8a1e8438c878f00460ab4004830d1a82086c0148fc707d200bc0038f37004e366c065813108ce0cd43208317044e01a4036850f10dd00be014813900821f14006878f1f8e0fa40048719105e1cd2014c13900821f1438c800d00521cd4098878f00660022014c00b08dd00260068139008242f4004800b0f86154c2aa802f005204e4011800713d900be2c58a02803f15447f78d808017003411c802301b2003409c8023000e001402087c50e321e3c25a801f00c6002c098813b066a191418885e7006e22945b3824d07cd002e03184b511420d4c005401f803e002c32886530076016a00fc00d065e154409c8023000e001403880410f961a6c3e2878f069a00bc00f811109ca0ef401e85af001206ac6a0830d0aaa086c10b89bf1376203c4e385b7082601342e4403d827200bc2728327007704e402087c50e32003439a813109f20fa43c785a90b0e199c32b402f801a0cbc2a88139004612d402087c50e32096c01b840b0efe42f2007d09706ea11cc025400d801a04e402087c50f1e00e4007803d1345003e01c802f013602744028453001d00ce3338044805f04e40208039005e0d4401184b50f961a6c019803b006e02b416782fd0c7a12f47da403b8046112c3804033807204e4019832700821f143c7866709ca195c03385870aa616a443380088067132c011c033004500a632e82e68047008c01d80610aa600242d7802300c204e40208553001213843e2878f005228aa01dc1390cce01043e2878f00720124027800909c2014c00280710a6201140988faf007501162708ed51e6e41a414883e9172201142d44053804616ba027c553009300cc4c2800f004604e4015c0410f8a1c6401c8f350055008e2d380490066014c02a804f0046101a02ac55300123b54011c0390045014e019828f0066101c09c80410f8a1e3c01e40498092014c09c8ef9010e306a029c033042600e409c80410f8a1e3c1918ee50b56350450f858712f219ac2aa8c530011012609c838320c5011e0c28008808b161c62940359e6a1cd200ac1b30005004e0da81b3166d001601c8013000a0c6c09c80528027004c1ff84f31e76029c3288fd080273cec0988013000a3aa418d80150092420480c8da6802b3cec0a1806e80270ffc002831b0032432c00a81d5000a04e401c83ff09e6029c32880131fa23cea009c0131249006e33c8656800b0ffc75490cb0636006c065803501160e0c78d8f3b02760ae42798351008e306c6c085f50c9a194432a824b1bb6082472a870109a20014108403580720ffc01a801f014d00d601c8f3b07fe006c0a3805703e637c4247401b863601043e2871907fe432c01c804509a61344032801b006a002425a80770aa600e41ff802b00ba04c410984f700aa02b40f5403586361a041ff8039003600d2022c06b07fe432c0f984891afe002423a831b00821f1438c803900e612d4055807709ee04c4022407387fe35fc3408035063501ae1ff81f30d020c6c0568d7f006b00242a9828d006a101a032c3ff2196022c1c18f3b0e1a050460d84f306a2011c12584b5210a17546ed80bf03e611d473a80050c21014e3b8828c8093154c3b88008808f0ffc754808909a6119421840458aa600aa021c0850272)) (q (ReplayFast.packedGroup 4 0x1c00a84c3048213546904003800a004c00b80710016155c004801b0b5e000a00dc33f0c360d5a00cc01f09c20d5400c802100620ca414c83750186006c1028424801b008c00980390022002c0068219004a3d22011d10d0002008c006800b179e000c01c80110b1608642d580258f2a1c7c79a83388047002c5e7800300720044011800f221a00042c58f1b07d216a43ca871f0069008e00f866309c200641948fd8803f001423b8f8907f2233c0558d4f212d006678d840b00be19fc1bc400180021df200bc0010341005600080168027000430f40118002269a007c0010df100360008346801700047eb400980022bfa003c001140d000e0008b25142e000604280430012000c1c48001000e275440e898700162832003c009001a2b4c00480070aae2c6a006c0010012155c52240078086001403880030712002401288c70015000e0428009051a001403880030b5e0032001c0010012155c4ea8987004a2832000c0050086001c000822d000601c400483cf0c0207bc63782711905000e0218007000208b410f80030706002460d809b1daa208477c887d008e3142001c00500e2002429788af183500060218011049e19ac88e800f08160fe45c882410c3a00140038071007200240008015079e006400f84f1028e05b4838811f0f2e) (ReplayFast.packedGroup 1 0xb09c2000c78980008007008c00980170072004400584e106aa001403885a70bf2003400e840d0032003c05282130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28699 : (runProg 6 (evenMask 217) (s28699,get4 s28699 0) p28699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s28699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4058 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R (R Z5036 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z7181,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u84 Z181 84),(R Z4412 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),Z5427,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1951 102),(R Z7481 u52 52),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z4746 u12 12) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z5802,Z1191,Z1191⟩,⟨Z2194,(R (R Z7768 u28 28) u52 52),Z2194,Z2194⟩,Z3519⟩,⟨⟨(R Z598 u108 108),(R Z4928 u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1423,(R Z6880 u108 108),Z1423,Z1423⟩,(R u46 Z2469 46),Z3754⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4100 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z5213,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,(R Z7276 u52 52),Z1794,Z1794⟩,Z2832⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨Z1067,(R Z5513 u96 96),Z1067,Z1067⟩,⟨(R u7 Z1993 7),(R Z7550 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),(R Z4804 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5845 u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u108 108),(R Z7825 u52 52),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3572⟩,⟨⟨(R u46 Z656 46),(R Z4947 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6899 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4244 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z5289 u120 120),Z935,Z935⟩,⟨Z1829,Z7336,Z1829,Z1829⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z314 7),Z4632,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5574 u120 120),Z1105,Z1105⟩,⟨Z2036,Z7605,Z2036,Z2036⟩,Z3388⟩,⟨⟨(R u106 Z481 106),(R Z4840 u12 12),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1328,Z6772,Z1328,Z1328⟩,Z2332,Z3627⟩,⟨⟨(R u7 Z722 7),(R Z4971 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z6957 u52 52),Z1614,Z1614⟩,Z2629,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4343 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R (R Z5349 u96 96) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1866 u108 108),Z7418,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z332 71),Z4679,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5675,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7691 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3447⟩,⟨⟨Z541,(R (R Z4880 u12 12) u120 120),Z541,Z541⟩,⟨Z1373,(R (R Z6844 u28 28) u108 108),Z1373,Z1373⟩,(R Z2424 u63 63),Z3670⟩,⟨⟨Z774,(R (R Z4995 u78 78) u112 112),Z774,Z774⟩,⟨(R u65 Z1701 65),Z7017,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,(R (R Z3976 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4062 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5042 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z7200 u52 52),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2758⟩,⟨⟨(R u84 Z186 84),(R (R Z4442 u96 96) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R Z5474 u112 112),Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7494,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z368 71),(R Z4769 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R Z5819 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z7785 u52 52),Z2207,Z2207⟩,Z3530⟩,⟨⟨Z620,(R Z4932 u78 78),Z620,Z620⟩,⟨Z1447,Z6887,Z1447,Z1447⟩,(R u57 Z2509 57),Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4107 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z5228 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1813,Z7295,Z1813,Z1813⟩,(R Z2851 u63 63)⟩,⟨⟨(R Z271 u38 38),Z4590,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1074,(R Z5552 u112 112),Z1074,Z1074⟩,⟨(R u71 Z2007 71),(R Z7578 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R Z4809 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5857 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R (R Z7838 u52 52) u108 108),Z2241,Z2241⟩,Z3591⟩,⟨⟨(R u46 Z665 46),(R Z4952 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,Z6919,Z1558,Z1558⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4279,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R Z5294 u112 112),Z943,Z943⟩,⟨(R Z1839 u52 52),Z7346,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z318 71),(R Z4650 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R Z5618 u96 96) u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u38 38),(R Z7616 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3415⟩,⟨⟨Z512,(R Z4845 u12 12),Z512,Z512⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6789 u108 108),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2342 u110 110) u125 125),Z3637⟩,⟨⟨(R u71 Z736 71),(R Z4975 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z6965,Z1659,Z1659⟩,(R Z2637 u52 52),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4358 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z5384,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1883,(R Z7442 u52 52),Z1883,Z1883⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z336 7),(R Z4711 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5687 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),(R Z7714 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨Z573,(R (R Z4885 u12 12) u112 112),Z573,Z573⟩,⟨Z1378,(R Z6859 u108 108),Z1378,Z1378⟩,(R u127 Z2439 127),Z3692⟩,⟨⟨(R Z783 u12 12),(R (R Z5000 u78 78) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z7056,Z1712,Z1712⟩,Z2662,(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4067 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5047 u78 78),Z859,Z859⟩,⟨Z1765,Z7224,Z1765,Z1765⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4460 u96 96) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5482,Z1044,Z1044⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z7510 u52 52),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3323⟩,⟨⟨Z387,(R Z4780 u12 12),Z387,Z387⟩,⟨Z1235,Z5824,Z1235,Z1235⟩,⟨Z2226,(R Z7801 u52 52),Z2226,Z2226⟩,Z3547⟩,⟨⟨Z644,(R Z4937 u78 78),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2524 57),Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4115 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),Z5277,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,Z7314,Z1817,Z1817⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z302 7),Z4604,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z5562,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z7590 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375⟩,⟨⟨Z440,(R Z4820 u12 12),Z440,Z440⟩,⟨Z1296,Z6741,Z1296,Z1296⟩,⟨Z2259,(R (R Z7849 u52 52) u108 108),Z2259,Z2259⟩,Z3612⟩,⟨⟨Z705,(R (R Z4959 u78 78) u112 112),Z705,Z705⟩,⟨Z1590,Z6926,Z1590,Z1590⟩,Z2589,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5332,Z958,Z958⟩,⟨Z1848,(R (R Z7358 u28 28) u108 108),Z1848,Z1848⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z322 71),(R Z4658 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5630 u96 96) u124 124),Z1129,Z1129⟩,⟨(R u102 Z2057 102),Z7636,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3425⟩,⟨⟨(R Z518 u12 12),(R Z4870 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,(R Z2347 u125 125),Z3645⟩,⟨⟨(R u71 Z745 71),(R (R Z4983 u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z6980 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4387,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1011 84),(R Z5398 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1897,(R (R Z7451 u28 28) u52 52),Z1897,Z1897⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4735 u12 12) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5691 u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2171 106),(R Z7735 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3489⟩,⟨⟨Z578,(R Z4890 u12 12),Z578,Z578⟩,⟨Z1387,Z6864,Z1387,Z1387⟩,(R u127 Z2444 127),Z3716⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5024 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1735 u38 38),(R Z7072 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2695,(R (R Z4022 u12 12) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4092 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R (R Z5054 u78 78) u120 120) u124 124),Z882,Z882⟩,⟨Z1788,Z7265,Z1788,Z1788⟩,Z2825⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4485 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5489 u112 112),Z1054,Z1054⟩,⟨(R u7 Z1986 7),(R (R Z7529 u28 28) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3333⟩,⟨⟨(R u1 Z398 1),(R Z4791 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5839 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z7819 u108 108),Z2233,Z2233⟩,Z3564⟩,⟨⟨(R Z650 u78 78),(R Z4943 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1490,Z6895,Z1490,Z1490⟩,(R u121 Z2542 121),Z3786⟩⟩,⟨⟨⟨Z35,Z4219,Z35,Z35⟩,⟨Z909,(R Z5285 u112 112),Z909,Z909⟩,⟨Z1822,Z7326,Z1822,Z1822⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4624 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5568 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z7594 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382⟩,⟨⟨Z469,(R (R Z4833 u12 12) u96 96),Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6757,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u46 Z2300 46),Z3616⟩,⟨⟨(R u7 Z714 7),(R (R Z4963 u78 78) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1595 127),Z6939,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2610 u122 122),Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z5344 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1856,(R Z7381 u52 52),Z1856,Z1856⟩,Z3018⟩,⟨⟨(R u71 Z327 71),(R (R Z4666 u112 112) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5640 u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z7667,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨Z525,(R (R Z4874 u12 12) u124 124),Z525,Z525⟩,⟨(R Z1365 u28 28),(R Z6816 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3656⟩,⟨⟨(R u71 Z751 71),(R (R Z4987 u78 78) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6996 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,Z3939⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4396 u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1015 84),(R Z5405 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z1903 102),(R Z7470 u108 108),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z4739 u12 12) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5796 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7759 u28 28) u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3503⟩,⟨⟨(R Z594 u108 108),(R Z4921 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1391,(R Z6874 u108 108),Z1391,Z1391⟩,Z2461,Z3732⟩,⟨⟨(R u1 Z814 1),(R Z5031 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z7153,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R (R Z2713 u120 120) u124 124),(R (R Z4038 u12 12) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4059 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5038 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),Z7182,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z182,(R Z4422 u96 96),Z182,Z182⟩,⟨(R u84 Z1020 84),(R Z5435 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1954 102),(R (R Z7484 u52 52) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z365 71),(R (R Z4747 u12 12) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,(R Z5804 u120 120),Z1197,Z1197⟩,⟨Z2196,Z7776,Z2196,Z2196⟩,Z3521⟩,⟨⟨Z599,(R Z4929 u78 78),Z599,Z599⟩,⟨(R u84 Z1428 84),Z6884,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2472,Z3756⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4102 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z5214,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,(R Z7283 u108 108),Z1797,Z1797⟩,Z2848⟩,⟨⟨Z268,Z4498,Z268,Z268⟩,⟨Z1070,(R (R Z5514 u96 96) u112 112),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z7557 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),(R (R Z4806 u12 12) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5847 u112 112) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2238 u108 108),(R Z7827 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3574⟩,⟨⟨Z657,(R Z4948 u78 78),Z657,Z657⟩,⟨(R Z1499 u125 125),Z6900,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2551 121),Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4255,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z5290 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z7337,Z1831,Z1831⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z315 7),(R Z4639 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5589 u96 96),Z1108,Z1108⟩,⟨Z2047,Z7612,Z2047,Z2047⟩,Z3390⟩,⟨⟨(R u106 Z482 106),(R Z4841 u12 12),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6773,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2334,Z3632⟩,⟨⟨(R u7 Z723 7),(R (R Z4972 u78 78) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6958,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2632,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4344 u112 112),Z87,Z87⟩,⟨(R u84 Z1004 84),Z5354,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1868 u108 108),(R Z7421 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z333 71),(R Z4682 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5676,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3449⟩,⟨⟨Z543,(R (R Z4881 u12 12) u124 124),Z543,Z543⟩,⟨Z1375,(R (R Z6846 u28 28) u52 52),Z1375,Z1375⟩,(R Z2426 u63 63),Z3689⟩,⟨⟨(R Z779 u12 12),(R Z4996 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z7018 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2659,(R Z3984 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4063 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),(R Z5043 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7208,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2761⟩,⟨⟨(R u84 Z187 84),(R (R Z4443 u96 96) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1032,Z5476,Z1032,Z1032⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7502 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3318⟩,⟨⟨(R u71 Z369 71),(R (R Z4771 u12 12) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R (R Z5820 u112 112) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2209,(R Z7787 u108 108),Z2209,Z2209⟩,Z3534⟩,⟨⟨Z621,(R Z4933 u78 78),Z621,Z621⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,(R u57 Z2512 57),Z3764⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),Z5231,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1814,(R Z7297 u28 28),Z1814,Z1814⟩,(R u127 Z2862 127)⟩,⟨⟨(R u102 Z289 102),(R Z4594 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1075,Z5553,Z1075,Z1075⟩,⟨(R u71 Z2010 71),Z7581,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3359⟩,⟨⟨(R u65 Z430 65),(R (R Z4810 u12 12) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z6713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z7843 u108 108),Z2247,Z2247⟩,Z3593⟩,⟨⟨(R u46 Z667 46),(R Z4954 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,Z6920,Z1559,Z1559⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4282,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R Z5296 u112 112) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u52 52),Z7347,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z319 71),(R Z4652 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5625 u96 96) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2053 u38 38),(R Z7623 u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3417⟩,⟨⟨(R Z514 u12 12),(R (R Z4847 u12 12) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6799,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2344 u110 110) u125 125),Z3641⟩,⟨⟨(R u71 Z739 71),(R (R Z4976 u78 78) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z6972 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2640,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4359 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z5385,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),(R Z7446 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z337 7),(R Z4712 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5688 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),(R Z7716 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨Z574,(R (R (R Z4886 u12 12) u112 112) u120 120),Z574,Z574⟩,⟨Z1379,Z6860,Z1379,Z1379⟩,Z2440,Z3694⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5021 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1715,(R Z7058 u28 28),Z1715,Z1715⟩,Z2663,(R Z4016 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4071 u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5049 u78 78) u124 124),Z864,Z864⟩,⟨Z1773,Z7232,Z1773,Z1773⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4462 u96 96) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5485 u120 120),Z1046,Z1046⟩,⟨Z1977,Z7515,Z1977,Z1977⟩,Z3326⟩,⟨⟨(R u1 Z389 1),(R (R Z4781 u12 12) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5826 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R Z7808 u108 108),Z2228,Z2228⟩,Z3548⟩,⟨⟨(R Z646 u78 78),(R Z4938 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1484,Z6892,Z1484,Z1484⟩,(R u121 Z2535 121),Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4191,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z5278 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,Z7320,Z1818,Z1818⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z304 7),(R Z4614 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5564 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z7591 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376⟩,⟨⟨Z446,(R (R Z4830 u12 12) u96 96),Z446,Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6743,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z7851 u52 52) u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3613⟩,⟨⟨(R u7 Z707 7),(R Z4960 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z6931,Z1591,Z1591⟩,Z2602,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4302 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R Z5333 u112 112),Z969,Z969⟩,⟨Z1850,Z7370,Z1850,Z1850⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z324 71),(R Z4659 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5632 u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2069 102),(R Z7641 u52 52),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3427⟩,⟨⟨Z519,(R Z4871 u12 12),Z519,Z519⟩,⟨Z1361,Z6811,Z1361,Z1361⟩,(R u62 (R u46 Z2351 46) 62),Z3647⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4984 u78 78) u96 96) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z6985,Z1680,Z1680⟩,Z2647,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4391,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5399 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1899 102),Z7454,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z4736 u12 12) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5789 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7749 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z580,(R (R Z4891 u12 12) u120 120),Z580,Z580⟩,⟨Z1388,(R Z6865 u108 108),Z1388,Z1388⟩,(R u127 Z2446 127),Z3725⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5027 u78 78) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u102 Z1739 102),(R Z7097 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u84 Z2696 84),(R (R Z4023 u12 12) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4096 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R Z5201 u112 112),Z884,Z884⟩,⟨Z1789,Z7272,Z1789,Z1789⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4486 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5490 u112 112),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z7532,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3335⟩,⟨⟨(R u1 Z405 1),(R (R Z4792 u12 12) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),(R (R Z5840 u112 112) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,(R Z7821 u52 52),Z2234,Z2234⟩,Z3566⟩,⟨⟨Z651,(R Z4944 u78 78),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z6896,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4223,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,Z5286,Z910,Z910⟩,⟨Z1823,Z7332,Z1823,Z1823⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4625,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5569 u112 112) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z7595 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384⟩,⟨⟨(R u106 Z470 106),(R (R Z4834 u12 12) u96 96),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1316,Z6759,Z1316,Z1316⟩,(R u46 Z2304 46),Z3617⟩,⟨⟨(R u7 Z716 7),(R (R Z4966 u78 78) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z6947,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2611 u118 118) u122 122),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4323,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R (R Z5345 u96 96) u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1857,Z7404,Z1857,Z1857⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4667 u112 112) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5643 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z7668,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3443⟩,⟨⟨Z529,(R (R Z4876 u12 12) u112 112),Z529,Z529⟩,⟨Z1369,(R Z6835 u108 108),Z1369,Z1369⟩,Z2401,Z3661⟩,⟨⟨Z754,(R (R (R Z4988 u78 78) u96 96) u120 120),Z754,Z754⟩,⟨(R u65 Z1695 65),(R (R Z6997 u28 28) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2655,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4399,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1016 84),(R Z5409 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1905 102),(R Z7472 u52 52),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z4742 u12 12) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z5797 u112 112),Z1177,Z1177⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z7761 u28 28) u52 52),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R Z595 u108 108),(R Z4922 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1392,(R Z6876 u52 52),Z1392,Z1392⟩,Z2463,Z3735⟩,⟨⟨(R u1 Z817 1),(R Z5032 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),(R Z7154 u108 108),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2719,(R (R Z4040 u12 12) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4060 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5039 u78 78) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1753 106),(R Z7184 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u84 Z183 84),(R Z4438 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),Z5445,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1957 102),(R Z7488 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4748 u12 12) u78 78) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R Z5817 u112 112),Z1202,Z1202⟩,⟨Z2198,Z7777,Z2198,Z2198⟩,Z3524⟩,⟨⟨Z609,(R (R Z4930 u78 78) u112 112),Z609,Z609⟩,⟨(R u84 Z1434 84),Z6885,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2479 u64 64),Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4103 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z5215 u112 112),Z897,Z897⟩,⟨Z1799,Z7284,Z1799,Z1799⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z269 u38 38),(R Z4502 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1072,Z5524,Z1072,Z1072⟩,⟨(R u7 Z1996 7),(R Z7568 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),(R Z4807 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5848 u112 112) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u108 108),(R (R Z7828 u52 52) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3579⟩,⟨⟨(R u46 Z659 46),(R (R Z4949 u78 78) u120 120),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1553,Z6910,Z1553,Z1553⟩,Z2556,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4259,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5292 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,Z7338,Z1833,Z1833⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z316 7),(R Z4644 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5590 u96 96),Z1114,Z1114⟩,⟨Z2048,Z7613,Z2048,Z2048⟩,Z3412⟩,⟨⟨(R u106 Z486 106),(R (R Z4842 u12 12) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6786,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2336,Z3633⟩,⟨⟨(R u7 Z725 7),(R Z4973 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6961 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2634 u52 52),Z3859⟩⟩,⟨⟨⟨Z88,Z4347,Z88,Z88⟩,⟨(R u84 Z1005 84),(R Z5356 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1870 u108 108),Z7427,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z334,(R Z4683 u120 120),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5680 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7698,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3454⟩,⟨⟨Z544,(R (R Z4883 u12 12) u112 112),Z544,Z544⟩,⟨Z1376,(R Z6847 u28 28),Z1376,Z1376⟩,(R Z2427 u63 63),Z3690⟩,⟨⟨(R Z780 u12 12),(R Z4998 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z7020 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2660,(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5044 u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),(R Z7217 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2764⟩,⟨⟨Z189,(R Z4456 u96 96),Z189,Z189⟩,⟨Z1038,(R Z5478 u120 120),Z1038,Z1038⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7505,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3319⟩,⟨⟨(R u71 Z370 71),(R (R Z4777 u12 12) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R (R Z5821 u112 112) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2210,(R (R Z7792 u52 52) u108 108),Z2210,Z2210⟩,Z3545⟩,⟨⟨Z625,(R (R Z4934 u78 78) u120 120),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z6889,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2515 57),Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4112 u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5243 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1815,Z7300,Z1815,Z1815⟩,(R u127 Z2865 127)⟩,⟨⟨(R u102 Z292 102),(R Z4595 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1076,(R Z5559 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z7588 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3372⟩,⟨⟨(R u65 Z431 65),(R Z4818 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z6724,Z1282,Z1282⟩,⟨Z2248,(R (R Z7844 u52 52) u108 108),Z2248,Z2248⟩,Z3609⟩,⟨⟨(R u46 Z670 46),(R Z4957 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1578 u63 63),(R Z6922 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R Z2584 u52 52) u58 58),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4286 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5300 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1845,(R Z7355 u28 28),Z1845,Z1845⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z320 71),(R Z4654 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5626 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2054 u38 38),(R (R Z7628 u52 52) u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3422⟩,⟨⟨(R Z515 u12 12),(R Z4868 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,Z6801,Z1341,Z1341⟩,(R (R Z2345 u110 110) u125 125),Z3642⟩,⟨⟨(R u71 Z740 71),(R (R Z4977 u78 78) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z6975,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2642,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4360 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1009 84),(R Z5390 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1894 u38 38),(R Z7447 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5689 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z7721 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472⟩,⟨⟨Z575,(R (R (R Z4887 u12 12) u112 112) u124 124),Z575,Z575⟩,⟨Z1384,(R Z6861 u52 52),Z1384,Z1384⟩,(R u127 Z2441 127),Z3696⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5022 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1733 u38 38) u42 42),Z7062,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z2664,(R Z4020 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R (R Z5051 u78 78) u120 120),Z869,Z869⟩,⟨Z1782,Z7241,Z1782,Z1782⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4478,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5486 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z7520 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3327⟩,⟨⟨(R u1 Z392 1),(R Z4787 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5833 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z7810 u52 52),Z2230,Z2230⟩,Z3550⟩,⟨⟨(R Z647 u78 78),(R (R Z4939 u78 78) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1485,Z6893,Z1485,Z1485⟩,(R u121 Z2538 121),Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4195,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z5279,Z907,Z907⟩,⟨Z1819,(R Z7322 u28 28),Z1819,Z1819⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z305 7),(R Z4621 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5566 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z7592 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3378⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R (R Z4831 u12 12) u96 96) u112 112),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6744 u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2266 u12 12) u42 42),Z3614⟩,⟨⟨(R u7 Z710 7),(R Z4961 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1592 127),Z6934,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2607 u118 118) u122 122),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4303 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5340 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1851,Z7377,Z1851,Z1851⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z325 71),(R (R Z4661 u112 112) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5633 u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7643 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3428⟩,⟨⟨Z522,(R Z4872 u12 12),Z522,Z522⟩,⟨(R Z1363 u28 28),Z6813,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 (R u46 Z2358 46) 62),Z3649⟩,⟨⟨(R u71 Z748 71),(R (R Z4985 u78 78) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R Z6990 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4393 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5400 u112 112) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1900 102),(R Z7459 u52 52),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z4737 u12 12) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5790,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7750 u28 28) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z583,(R Z4894 u12 12),Z583,Z583⟩,⟨Z1389,Z6866,Z1389,Z1389⟩,(R Z2449 u112 112),Z3727⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5029 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1740 106),Z7112,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u84 Z2702 84),(R (R Z4024 u12 12) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4097 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1790,Z7273,Z1790,Z1790⟩,Z2828⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4487 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R (R Z5491 u112 112) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1990 7),Z7547,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339⟩,⟨⟨(R u65 Z415 65),(R Z4793 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5841 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z7823 u108 108),Z2235,Z2235⟩,Z3568⟩,⟨⟨Z653,(R (R Z4945 u78 78) u112 112),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6897 u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4228 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5287,Z915,Z915⟩,⟨Z1825,(R Z7333 u28 28),Z1825,Z1825⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z310 7),Z4627,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5570 u112 112) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,(R Z7596 u28 28),Z2030,Z2030⟩,Z3385⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4835 u12 12) u96 96) u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1317,(R Z6760 u108 108),Z1317,Z1317⟩,Z2310,Z3619⟩,⟨⟨(R u7 Z719 7),(R Z4967 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),Z6950,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2612 u118 118) u122 122),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4341 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R Z5346 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1860,(R Z7413 u28 28),Z1860,Z1860⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4668 u112 112) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z5673 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2105 u42 42),(R Z7671 u52 52),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3445⟩,⟨⟨Z535,(R Z4878 u12 12),Z535,Z535⟩,⟨Z1370,(R Z6841 u28 28),Z1370,Z1370⟩,Z2402,Z3663⟩,⟨⟨Z758,(R Z4993 u78 78),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z6999 u28 28) u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4400,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5424 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R Z7477 u52 52),Z1914,Z1914⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4744 u12 12) u78 78) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5798 u112 112),Z1182,Z1182⟩,⟨Z2189,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2189,Z2189⟩,Z3506⟩,⟨⟨(R Z596 u108 108),(R (R Z4924 u78 78) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1393,(R Z6878 u108 108),Z1393,Z1393⟩,(R u46 Z2465 46),Z3742⟩,⟨⟨(R u1 Z823 1),(R (R Z5033 u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R Z7163 u108 108),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2735,(R (R Z4042 u12 12) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4061 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5040 u78 78) u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z7195,Z1754,Z1754⟩,Z2757⟩,⟨⟨Z185,(R (R Z4441 u96 96) u112 112),Z185,Z185⟩,⟨(R u84 Z1022 84),(R Z5447 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1963 102),(R Z7491 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4749 u12 12) u78 78) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5818 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,(R Z7778 u108 108),Z2204,Z2204⟩,Z3528⟩,⟨⟨Z615,(R Z4931 u78 78),Z615,Z615⟩,⟨(R (R Z1443 u96 96) u124 124),Z6886,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2507,Z3762⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4104 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z5227,Z899,Z899⟩,⟨Z1805,(R (R Z7288 u52 52) u108 108),Z1805,Z1805⟩,(R Z2850 u63 63)⟩,⟨⟨(R Z270 u38 38),(R Z4506 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1073,(R Z5525 u112 112),Z1073,Z1073⟩,⟨(R u7 Z1997 7),Z7572,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨(R u65 Z427 65),(R Z4808 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u108 108),(R Z7829 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3589⟩,⟨⟨Z663,(R (R Z4950 u78 78) u124 124),Z663,Z663⟩,⟨Z1554,Z6918,Z1554,Z1554⟩,Z2560,Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z5293 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1836,(R Z7341 u52 52),Z1836,Z1836⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z317 7),(R Z4649 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5591 u96 96) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2049,(R Z7614 u108 108),Z2049,Z2049⟩,Z3413⟩,⟨⟨(R Z487 u78 78),(R Z4843 u12 12),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1338 u122 122),Z6788,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2339,Z3635⟩,⟨⟨(R u71 Z733 71),(R Z4974 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6964,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2635 u52 52),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4350,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5383 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,Z7437,Z1871,Z1871⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z335 7),(R Z4684 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5685 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),Z7713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3469⟩,⟨⟨Z545,(R (R Z4884 u12 12) u112 112),Z545,Z545⟩,⟨Z1377,(R Z6852 u108 108),Z1377,Z1377⟩,Z2438,Z3691⟩,⟨⟨Z782,(R (R Z4999 u78 78) u120 120),Z782,Z782⟩,⟨Z1706,(R (R Z7032 u52 52) u108 108),Z1706,Z1706⟩,Z2661,(R Z4004 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4065 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5045 u78 78) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1758 106),Z7220,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z194,(R (R Z4458 u96 96) u120 120),Z194,Z194⟩,⟨Z1041,(R Z5481 u112 112),Z1041,Z1041⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7506,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3321⟩,⟨⟨Z386,(R Z4778 u12 12),Z386,Z386⟩,⟨(R (R Z1232 u96 96) u120 120),Z5823,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2213,Z7800,Z2213,Z2213⟩,Z3546⟩,⟨⟨Z638,(R (R Z4935 u78 78) u124 124),Z638,Z638⟩,⟨(R (R Z1470 u30 30) u61 61),Z6890,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2518 57),Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5251 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1816,Z7313,Z1816,Z1816⟩,(R u127 Z2866 127)⟩,⟨⟨(R Z294 u78 78),Z4600,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,Z5560,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z7589 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3373⟩,⟨⟨Z436,(R (R Z4819 u12 12) u112 112),Z436,Z436⟩,⟨Z1288,Z6731,Z1288,Z1288⟩,⟨Z2250,(R Z7845 u108 108),Z2250,Z2250⟩,Z3611⟩,⟨⟨(R Z673 u30 30),(R Z4958 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1579 u63 63),Z6925,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4288 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5320 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1847,(R Z7356 u28 28),Z1847,Z1847⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z321 71),(R Z4655 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5628 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2055,(R Z7633 u28 28),Z2055,Z2055⟩,Z3424⟩,⟨⟨(R Z517 u12 12),(R (R Z4869 u12 12) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1355,(R Z6802 u108 108),Z1355,Z1355⟩,(R (R Z2346 u110 110) u125 125),Z3644⟩,⟨⟨(R u71 Z742 71),(R (R Z4979 u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),Z6976,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2645,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5397 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1895 u38 38),(R (R Z7449 u28 28) u108 108),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4734 u12 12) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5690 u112 112) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z7723 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3475⟩,⟨⟨Z577,(R Z4889 u12 12),Z577,Z577⟩,⟨Z1386,Z6863,Z1386,Z1386⟩,(R u127 Z2443 127),Z3703⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5023 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7070,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2665,(R (R Z4021 u12 12) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4086 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R Z5052 u78 78) u124 124),Z873,Z873⟩,⟨Z1787,(R Z7250 u28 28),Z1787,Z1787⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4480,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5488 u112 112),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R (R Z7527 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3328⟩,⟨⟨(R u1 Z396 1),(R Z4790 u12 12),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R (R Z5835 u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2232,(R (R Z7813 u52 52) u108 108),Z2232,Z2232⟩,Z3563⟩,⟨⟨(R Z649 u78 78),(R Z4940 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1487,Z6894,Z1487,Z1487⟩,(R u121 Z2541 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z5280,Z908,Z908⟩,⟨Z1820,Z7325,Z1820,Z1820⟩,Z2888⟩,⟨⟨(R u7 Z306 7),(R Z4622 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5567 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z7593 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4832 u12 12) u96 96),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6748,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2295,Z3615⟩,⟨⟨(R u7 Z713 7),(R Z4962 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1594 127),(R Z6936 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2608 u118 118) u122 122),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4315,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z5343 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1854,Z7378,Z1854,Z1854⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4662 u112 112) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5639 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z7650 u28 28) u52 52),Z2083,Z2083⟩,Z3430⟩,⟨⟨Z523,(R (R Z4873 u12 12) u120 120),Z523,Z523⟩,⟨(R Z1364 u28 28),(R Z6814 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3651⟩,⟨⟨(R u71 Z749 71),(R (R Z4986 u78 78) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z6994 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4394 u112 112),Z141,Z141⟩,⟨(R u84 Z1014 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z1902 102),Z7469,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4738 u12 12) u78 78) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5791,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R Z7752 u28 28) u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3501⟩,⟨⟨Z584,(R (R (R Z4901 u12 12) u120 120) u124 124),Z584,Z584⟩,⟨Z1390,(R Z6867 u52 52),Z1390,Z1390⟩,Z2459,Z3729⟩,⟨⟨Z811,(R Z5030 u78 78),Z811,Z811⟩,⟨Z1741,(R (R Z7133 u28 28) u108 108),Z1741,Z1741⟩,(R u84 Z2708 84),(R Z4027 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4099 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5203,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,(R Z7274 u108 108),Z1791,Z1791⟩,Z2831⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4488 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z5496 u120 120),Z1064,Z1064⟩,⟨(R u7 Z1992 7),(R Z7548 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R Z4801 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5843 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u108 108),Z7824,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3570⟩,⟨⟨Z654,(R Z4946 u78 78),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z6898,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5288,Z917,Z917⟩,⟨Z1827,Z7335,Z1827,Z1827⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z312 7),Z4628,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,⟨Z2035,Z7598,Z2035,Z2035⟩,Z3386⟩,⟨⟨Z480,(R (R (R Z4836 u12 12) u96 96) u124 124),Z480,Z480⟩,⟨Z1322,Z6767,Z1322,Z1322⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨(R u7 Z720 7),(R Z4970 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u96 96),Z6953,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2613,Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4342 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z5347 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1863,Z7416,Z1863,Z1863⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),Z4676,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5674,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7676 u52 52),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3446⟩,⟨⟨Z540,(R Z4879 u12 12),Z540,Z540⟩,⟨Z1372,(R Z6843 u28 28),Z1372,Z1372⟩,Z2423,Z3665⟩,⟨⟨Z761,(R Z4994 u78 78),Z761,Z761⟩,⟨(R u65 Z1700 65),Z7002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2657,(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4408,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1018 84),Z5425,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1923,(R Z7479 u108 108),Z1923,Z1923⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z4745 u12 12) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R (R Z5800 u112 112) u124 124),Z1184,Z1184⟩,⟨Z2191,(R (R Z7765 u28 28) u108 108),Z2191,Z2191⟩,Z3517⟩,⟨⟨(R Z597 u108 108),(R Z4925 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1422 84),(R (R Z6879 u52 52) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u46 Z2467 46),Z3750⟩,⟨⟨(R u65 Z840 65),(R (R Z5034 u78 78) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7176,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R (R Z2740 u54 54) u61 61),(R Z4055 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28699 ok28699)
