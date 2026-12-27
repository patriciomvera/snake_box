import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s11494 : Store4 := (node (node (node (node (node (lf 155653) (lf 999920078253867210) (lf 98962892029980) (lf 155653)) (node (lf 48930482233353) (lf 1666396739890462770) (lf 954857684640202796) (lf 48930482233353)) (node (lf 1062946280693907620) (lf 3440993) (lf 963886874261880896) (lf 1062946280693907620)) (node (lf 1728707) (lf 774702706844860440) (lf 123153758945376) (lf 1728707))) (node (node (lf 9739988966106397196292) (lf 1585320401457315920) (lf 112155286831132) (lf 9739988966106397196292)) (node (lf 14966841503) (lf 7986667575) (lf 963864886311043116) (lf 14966841503)) (node (lf 11879702701) (lf 3408241) (lf 1053962166686400576) (lf 11879702701)) (node (lf 121509793849485) (lf 7896161310237346398232) (lf 792716001010696200) (lf 121509793849485))) (node (node (lf 5436219409) (lf 1612353545167495266) (lf 116554944118812) (lf 5436219409)) (node (lf 11476967587) (lf 3260675) (lf 98964100087860) (lf 11476967587)) (node (lf 1387137825643986964) (lf 3359103) (lf 128650377510976) (lf 1387137825643986964)) (node (lf 14295916739) (lf 8634085116382599184408) (lf 999881586957287446) (lf 14295916739))) (node (node (lf 99516071190661) (lf 69826572574823) (lf 1053965465221333020) (lf 99516071190661)) (node (lf 1515685) (lf 3309863) (lf 100064014368822) (lf 1515685)) (node (lf 12752076954) (lf 774702701744455704) (lf 1053958868151615572) (lf 12752076954)) (node (lf 103367511432038939215151126) (lf 981879282806915100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)))) (node (node (node (lf 1204357) (lf 14832853197) (lf 98964502642716) (lf 1204357)) (node (lf 10330573015638421438472) (lf 1728691) (lf 94564711399468) (lf 10330573015638421438472)) (node (lf 3288719399) (lf 3391845) (lf 1053958868151468096) (lf 3288719399)) (node (lf 55531042086981) (lf 819738699360550936) (lf 128650377511012) (lf 55531042086981))) (node (node (lf 112711552835717) (lf 140752589668512) (lf 123151745286172) (lf 112711552835717)) (node (lf 53328528793625) (lf 25233924214) (lf 94566053888044) (lf 53328528793625)) (node (lf 3691405331) (lf 3359091) (lf 1053965465221333056) (lf 3691405331)) (node (lf 1695947) (lf 8634031073187070640152) (lf 96762929217544) (lf 1695947))) (node (node (lf 12013707411) (lf 1630361895557480490) (lf 116556286296092) (lf 12013707411)) (node (lf 10773348927599370608674) (lf 3211529) (lf 954862084565925940) (lf 10773348927599370608674)) (node (lf 1098977826827436180) (lf 3473791) (lf 7896161338824648720460) (lf 1098977826827436180)) (node (lf 14430134419) (lf 1053925882802765848) (lf 999887084515426336) (lf 14430134419))) (node (node (lf 954846693886673028) (lf 61030076833871) (lf 8456536092) (lf 954846693886673028)) (node (lf 11611234467) (lf 3178801) (lf 963870383869182006) (lf 11611234467)) (node (lf 532509) (lf 918817891967795224) (lf 981902374564741206) (lf 532509)) (node (lf 66526426882133) (lf 1053936877918584860) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 106663500726404) (lf 1826911) (lf 963870381587218460) (lf 106663500726404)) (node (lf 2214830101) (lf 8523817079) (lf 94566053576748) (lf 2214830101)) (node (lf 16040468655) (lf 3408231) (lf 1008923970718318656) (lf 16040468655)) (node (lf 58829979623499) (lf 1008889885857677336) (lf 8456700004) (lf 58829979623499))) (node (node (lf 1433745) (lf 7181492323) (lf 7516717084) (lf 1433745)) (node (lf 53330676293661) (lf 1941725) (lf 954862082686713908) (lf 53330676293661)) (node (lf 12148170899) (lf 3408249) (lf 128649974808640) (lf 12148170899)) (node (lf 1728595) (lf 8265105198911463276568) (lf 720652912099065868) (lf 1728595))) (node (node (lf 15944596496403) (lf 15906726093) (lf 117654589980700) (lf 15944596496403)) (node (lf 12148056197) (lf 3211535) (lf 954863182198341686) (lf 12148056197)) (node (lf 11437512780695877238806) (lf 6845333515) (lf 963886875201421396) (lf 11437512780695877238806)) (node (lf 1531272257522515988) (lf 1053925884144992280) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 819742003801809042) (lf 16040706222) (lf 128650377510940) (lf 819742003801809042)) (node (lf 1417261) (lf 3359031) (lf 100063612108854) (lf 1417261)) (node (lf 1564735) (lf 83569729044504) (lf 117655798071382) (lf 1564735)) (node (lf 66526426882073) (lf 819754091852234780) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 10000375941) (lf 53332690001951) (lf 1053942375476805660) (lf 10000375941)) (node (lf 10671579287) (lf 8523800679) (lf 954857685848326188) (lf 10671579287)) (node (lf 62126769446959) (lf 3441003) (lf 117655261069376) (lf 62126769446959)) (node (lf 129207314800843) (lf 83570400428056) (lf 128650914431082) (lf 129207314800843))) (node (node (lf 113261375897744) (lf 128658095751330) (lf 1008918473160097820) (lf 113261375897744)) (node (lf 123156108132504) (lf 1720444884563509310) (lf 98962757910580) (lf 123156108132504)) (node (lf 1466531) (lf 3506553) (lf 128649974825024) (lf 1466531)) (node (lf 5839151171) (lf 963853891194765336) (lf 738672808166719510) (lf 5839151171))) (node (node (lf 83417800140907063963435012) (lf 62129856929895) (lf 1008926169741606940) (lf 83417800140907063963435012)) (node (lf 10846928735012479320070) (lf 3293463) (lf 100062403756086) (lf 10846928735012479320070)) (node (lf 101717040857240) (lf 6845628427) (lf 963886876543598676) (lf 101717040857240)) (node (lf 134154714497172) (lf 94562295316508) (lf 134154714497172) (lf 134154714497172))) (node (node (lf 18143619768329) (lf 974947) (lf 810742495222071340) (lf 18143619768329)) (node (lf 3288703013) (lf 3359063) (lf 112157031759936) (lf 3288703013)) (node (lf 12819292335) (lf 774702703086764056) (lf 1008926171352268890) (lf 12819292335)) (node (lf 66526963769369) (lf 963869282075574300) (lf 66526963769369) (lf 66526963769369))))) (node (node (node (node (lf 286725) (lf 999920078253867162) (lf 1053941275965161500) (lf 286725)) (node (lf 10330573015638421454868) (lf 2023651) (lf 963864884029161516) (lf 10330573015638421454868)) (node (lf 1062946280693907596) (lf 3490145) (lf 1008922871206674496) (lf 1062946280693907596)) (node (lf 1859779) (lf 810731500105793560) (lf 123153759010912) (lf 1859779))) (node (node (lf 1188959098322862084) (lf 1585320401457315872) (lf 116553870213148) (lf 1188959098322862084)) (node (lf 1318945) (lf 16577650871) (lf 981879284820557868) (lf 1318945)) (node (lf 1466419) (lf 3441009) (lf 119854821228608) (lf 1466419)) (node (lf 129757137707210) (lf 8265096191712208519192) (lf 101165136265224) (lf 129757137707210))) (node (node (lf 11879456909) (lf 13208400242012121219110) (lf 116555078336540) (lf 11879456909)) (node (lf 8338730055520019054755) (lf 3482023) (lf 98964502741044) (lf 8338730055520019054755)) (node (lf 99517816152213) (lf 3383707) (lf 128650914381888) (lf 99517816152213)) (node (lf 14295916691) (lf 1008889887468552216) (lf 738678305724858400) (lf 14295916691))) (node (node (lf 117108257235077) (lf 62129856897103) (lf 123153758814236) (lf 117108257235077)) (node (lf 1515697) (lf 3195179) (lf 8634031089679745056822) (lf 1515697)) (node (lf 11946770586) (lf 810731499300290584) (lf 116556286443604) (lf 11946770586)) (node (lf 12618104419557713788950) (lf 1008900880973791260) (lf 12618104419557713788950) (lf 12618104419557713788950)))) (node (node (node (lf 1597573) (lf 15101305045) (lf 100059853537308) (lf 1597573)) (node (lf 14698111123) (lf 1108019663920054450) (lf 94564845617196) (lf 14698111123)) (node (lf 7449468971) (lf 3424613) (lf 116555749425216) (lf 7449468971)) (node (lf 1761475) (lf 8633895965198249279512) (lf 128650914381924) (lf 1761475))) (node (node (lf 112159850864772) (lf 1859683) (lf 6711410716) (lf 112159850864772)) (node (lf 18143888220177) (lf 206716307161176) (lf 94566053969964) (lf 18143888220177)) (node (lf 12282405043) (lf 3391859) (lf 123153356161088) (lf 12282405043)) (node (lf 16040714443) (lf 954846691403137048) (lf 12348751880) (lf 16040714443))) (node (node (lf 14161191059) (lf 1071986469458690250) (lf 116556688949276) (lf 14161191059)) (node (lf 12148056227) (lf 3227913) (lf 963869283015376948) (lf 12148056227)) (node (lf 1098979476296204436) (lf 98959536390151) (lf 963882477289128012) (lf 1098979476296204436)) (node (lf 14698569875) (lf 1053925882802782232) (lf 1071946878650351652) (lf 14698569875))) (node (node (lf 30238650343447) (lf 61030076833839) (lf 128649974824988) (lf 30238650343447)) (node (lf 15772000427) (lf 3211569) (lf 100063612010550) (lf 15772000427)) (node (lf 434221) (lf 963853888912588824) (lf 1008923972329013334) (lf 434221)) (node (lf 48934106603545) (lf 94565516541980) (lf 48934106603545) (lf 48934106603545)))) (node (node (node (lf 1409359877) (lf 53332690034775) (lf 1008906378532012060) (lf 1409359877)) (node (lf 2214846487) (lf 8121147495) (lf 94566456229932) (lf 2214846487)) (node (lf 12819226795) (lf 3424615) (lf 117654455763008) (lf 12819226795)) (node (lf 120410282221763) (lf 83569595121688) (lf 128650914381926) (lf 120410282221763))) (node (node (lf 1433759) (lf 7181459523) (lf 8053587996) (lf 1433759)) (node (lf 35736342700049) (lf 140753864851676) (lf 963869282075672628) (lf 35736342700049)) (node (lf 1499315) (lf 3424633) (lf 7517012032) (lf 1499315)) (node (lf 5839167571) (lf 963853889852588056) (lf 101165002588180) (lf 5839167571))) (node (node (lf 46731190509587) (lf 15906726061) (lf 1053959967663112220) (lf 46731190509587)) (node (lf 99517413499013) (lf 3293455) (lf 963870381587300406) (lf 99517413499013)) (node (lf 9076626847213796245654) (lf 98960341893127) (lf 963886875335639124) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 83570937692184) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 963870386017198226) (lf 202317723713616) (lf 128650914381852) (lf 963870386017198226)) (node (lf 26941055131685) (lf 3391829) (lf 100064014827574) (lf 26941055131685)) (node (lf 69823350956087) (lf 1053925882802176024) (lf 1053959968065929302) (lf 69823350956087)) (node (lf 66526963769429) (lf 98960341893148) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 11074183301) (lf 69825364451415) (lf 100063074762780) (lf 11074183301)) (node (lf 12819095707) (lf 8523800663) (lf 954857687056285740) (lf 12819095707)) (node (lf 62126769446957) (lf 3457387) (lf 117655797940288) (lf 62126769446957)) (node (lf 981897982156300482) (lf 83570937298968) (lf 128651317149802) (lf 981897982156300482))) (node (node (lf 2214731785) (lf 195719848542276) (lf 112157031759900) (lf 2214731785)) (node (lf 123156108083344) (lf 2105568) (lf 98962892128308) (lf 123156108083344)) (node (lf 1466515) (lf 3187075) (lf 7517028416) (lf 1466515)) (node (lf 6107586579) (lf 963853891597418520) (lf 747680007421476886) (lf 6107586579))) (node (node (lf 99516071190675) (lf 69826572574827) (lf 119853613269020) (lf 99516071190675)) (node (lf 10847144907794593103878) (lf 3490073) (lf 1053942375476887606) (lf 10847144907794593103878)) (node (lf 12013887643) (lf 8053587975) (lf 963886876946251860) (lf 12013887643)) (node (lf 1098999269653364884) (lf 918828887084204060) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 48930482233367) (lf 974931) (lf 7822230229749414133804) (lf 48930482233367)) (node (lf 26941055082509) (lf 3391835) (lf 1053954470104891456) (lf 26941055082509)) (node (lf 105015575691422) (lf 7822194189957278826520) (lf 119855224127578) (lf 105015575691422)) (node (lf 1558297154224275530) (lf 981883680853491740) (lf 1558297154224275530) (lf 1558297154224275530))))) (node (node (node (node (lf 286739) (lf 15101305051) (lf 98963563118620) (lf 286739)) (node (lf 10330573011789929414664) (lf 1859795) (lf 981879282807078956) (lf 10330573011789929414664)) (node (lf 1062944631225090188) (lf 3514795) (lf 116554944118848) (lf 1062944631225090188)) (node (lf 55530505150531) (lf 7822230218754297856024) (lf 7517028452) (lf 55530505150531))) (node (node (lf 352267) (lf 1585320401054597152) (lf 117653516058652) (lf 352267)) (node (lf 18144022470681) (lf 16577642678) (lf 1008900882584829996) (lf 18144022470681)) (node (lf 3691421747) (lf 3457393) (lf 123152013983808) (lf 3691421747)) (node (lf 129757137707148) (lf 954846690597830680) (lf 101165807435784) (lf 129757137707148))) (node (node (lf 10134659219) (lf 1630363545429098570) (lf 1053958868151468060) (lf 10134659219)) (node (lf 1351717) (lf 3514795) (lf 954862083760619572) (lf 1351717)) (node (lf 1098979476296319140) (lf 3408255) (lf 8053981248) (lf 1098979476296319140)) (node (lf 14698602707) (lf 1008889887871205400) (lf 792721501253402656) (lf 14698602707))) (node (node (lf 117110136316053) (lf 62129856897071) (lf 128649974808604) (lf 117110136316053)) (node (lf 1400875) (lf 3244331) (lf 963870382661222454) (lf 1400875)) (node (lf 532533) (lf 819738698689249304) (lf 1053958868554301524) (lf 532533)) (node (lf 1108007568553951382) (lf 94564711235612) (lf 1108007568553951382) (lf 1108007568553951382)))) (node (node (node (lf 1335443) (lf 15101305037) (lf 918834384642424860) (lf 1335443)) (node (lf 119857371898002) (lf 2007253) (lf 1053936877918748716) (lf 119857371898002)) (node (lf 4228243495) (lf 3457381) (lf 116556286296128) (lf 4228243495)) (node (lf 1761487) (lf 954846689523925016) (lf 8053981284) (lf 1761487))) (node (node (lf 81605370723245044590002182) (lf 6913040483) (lf 6845628444) (lf 81605370723245044590002182)) (node (lf 35736342732825) (lf 25233924184) (lf 819754092523339828) (lf 35736342732825)) (node (lf 1482931) (lf 3252619) (lf 123153758814272) (lf 1482931)) (node (lf 62128917192781) (lf 954846691940007960) (lf 122052099637256) (lf 62128917192781))) (node (node (lf 10403111059) (lf 1071986469458690218) (lf 1008923970718318620) (lf 10403111059)) (node (lf 99517413499043) (lf 3293449) (lf 98964503052340) (lf 99517413499043)) (node (lf 34638307581975) (lf 4295196679) (lf 963882477960216652) (lf 34638307581975)) (node (lf 48933972254741) (lf 83570937610264) (lf 999890383050309670) (lf 48933972254741))) (node (node (lf 47832447000599) (lf 16040935630) (lf 7517028380) (lf 47832447000599)) (node (lf 15771984035) (lf 3244337) (lf 100063612026934) (lf 15771984035)) (node (lf 434205) (lf 1008889885857382424) (lf 1053959967663226966) (lf 434205)) (node (lf 66526963769431) (lf 94566053412892) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 2483101701) (lf 69825498701915) (lf 100062269456412) (lf 2483101701)) (node (lf 10805829783) (lf 8121147479) (lf 7896161321232462676012) (lf 10805829783)) (node (lf 16040452267) (lf 3457383) (lf 117654589980736) (lf 16040452267)) (node (lf 129206375243971) (lf 83569729339416) (lf 8053981286) (lf 129206375243971))) (node (node (lf 1695903) (lf 15772442819) (lf 8456241180) (lf 1695903)) (node (lf 53328528744465) (lf 1720444884563640414) (lf 981883680853590068) (lf 53328528744465)) (node (lf 12282388643) (lf 3449251) (lf 8053882944) (lf 12282388643)) (node (lf 6107603027) (lf 963853889986805784) (lf 828750302432985110) (lf 6107603027))) (node (node (lf 46731190542357) (lf 15906480301) (lf 117655261069340) (lf 46731190542357)) (node (lf 56628540137507) (lf 3277077) (lf 1008906378532094006) (lf 56628540137507)) (node (lf 12416639157) (lf 98960341893131) (lf 8634040113371674230868) (lf 12416639157)) (node (lf 1531272257522401300) (lf 810742494416699420) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 963870386419859607) (lf 202317723713584) (lf 128651317035036) (lf 963870386419859607)) (node (lf 3288703019) (lf 3424597) (lf 963882476215304256) (lf 3288703019)) (node (lf 69823216672815) (lf 83570400133144) (lf 1053959969005453398) (lf 69823216672815)) (node (lf 53332287332377) (lf 918833285130780700) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 73735) (lf 123710025195735) (lf 100063611633692) (lf 73735)) (node (lf 14966579355) (lf 8523800631) (lf 954857687458938924) (lf 14966579355)) (node (lf 62126769446929) (lf 3285391) (lf 117656200593472) (lf 62126769446929)) (node (lf 1053955576194228418) (lf 83571339952152) (lf 8456700016) (lf 1053955576194228418))) (node (node (lf 3288473609) (lf 195719848542244) (lf 112157702848540) (lf 3288473609)) (node (lf 2617548835) (lf 3195139) (lf 1053941275965259828) (lf 2617548835)) (node (lf 1482805) (lf 3219847) (lf 8053899328) (lf 1482805)) (node (lf 14430150867) (lf 1008889886126374936) (lf 792716003695263766) (lf 14430150867))) (node (node (lf 117108257235091) (lf 62129856929871) (lf 123152013983772) (lf 117108257235091)) (node (lf 1368229) (lf 3195173) (lf 100063074844726) (lf 1368229)) (node (lf 12752142506) (lf 8053587979) (lf 1008922872817385556) (lf 12752142506)) (node (lf 134155184283796) (lf 954857684640038940) (lf 134155184283796) (lf 134155184283796))) (node (node (lf 48929945346057) (lf 811091) (lf 819749694476828716) (lf 48929945346057)) (node (lf 97318390292621) (lf 3473755) (lf 112157702848576) (lf 97318390292621)) (node (lf 4362477601) (lf 7895981166252251250712) (lf 123153356210272) (lf 4362477601)) (node (lf 1558297154224275482) (lf 1008905279020367900) (lf 1558297154224275482) (lf 1558297154224275482))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14832853205) (lf 98964099989532) (lf 77978150488493595035746308)) (node (lf 10330573015638421454856) (lf 1859763) (lf 1008900880973955116) (lf 10330573015638421454856)) (node (lf 3288719403) (lf 3375461) (lf 116555078336576) (lf 3288719403)) (node (lf 55531042021443) (lf 810731502655930392) (lf 8053899364) (lf 55531042021443))) (node (node (lf 614411) (lf 123709958095008) (lf 119852807749660) (lf 614411)) (node (lf 35736342749209) (lf 206716307161176) (lf 94566053871660) (lf 35736342749209)) (node (lf 3691405347) (lf 3482023) (lf 123152148201536) (lf 3691405347)) (node (lf 6376005711) (lf 954846690732048408) (lf 90165859352584) (lf 6376005711))) (node (node (lf 10403094675) (lf 1630363545429098538) (lf 116555749425180) (lf 10403094675)) (node (lf 10773132750418740527108) (lf 3178761) (lf 954862083894837300) (lf 10773132750418740527108)) (node (lf 1098979476296319124) (lf 3441023) (lf 8456634432) (lf 1098979476296319124)) (node (lf 14430134467) (lf 83569729634328) (lf 101165807894560) (lf 14430134467))) (node (node (lf 117110136283269) (lf 69826438324327) (lf 7517011996) (lf 117110136283269)) (node (lf 10994466657705893576714) (lf 3309867) (lf 8634040096878999814198) (lf 10994466657705893576714)) (node (lf 532525) (lf 83567178907672) (lf 116556286525524) (lf 532525)) (node (lf 53332287348821) (lf 94564845453340) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 1597587) (lf 14832804045) (lf 954863182198259740) (lf 1597587)) (node (lf 2214830107) (lf 2007221) (lf 94565516705836) (lf 2214830107)) (node (lf 12819243183) (lf 3506533) (lf 116556688949312) (lf 12819243183)) (node (lf 1663051) (lf 963853888912883736) (lf 8456634468) (lf 1663051))) (node (node (lf 1302673) (lf 7181475939) (lf 128649974513692) (lf 1302673)) (node (lf 53328528777241) (lf 2105565) (lf 918833285130879028) (lf 53328528777241)) (node (lf 12148170915) (lf 3375481) (lf 6845923392) (lf 12148170915)) (node (lf 62128917192721) (lf 954846692342661144) (lf 675616915825278988) (lf 62128917192721))) (node (node (lf 1220629) (lf 1062978719843958954) (lf 117654455762972) (lf 1220629)) (node (lf 12148121765) (lf 3162383) (lf 918834384642506806) (lf 12148121765)) (node (lf 11437512784544503578646) (lf 6711115787) (lf 8265105231896812109908) (lf 11437512784544503578646)) (node (lf 1531272257522516036) (lf 1053925883205468184) (lf 999895880608448560) (lf 1531272257522516036))) (node (node (lf 84022336846697872777953286) (lf 16040935598) (lf 8456552476) (lf 84022336846697872777953286)) (node (lf 1053937981860438178) (lf 3391797) (lf 100064014680118) (lf 1053937981860438178)) (node (lf 368669) (lf 83569594826776) (lf 1053959967663243350) (lf 368669)) (node (lf 53332287348761) (lf 94566456066076) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 4630814725) (lf 69825498701911) (lf 100062403674140) (lf 4630814725)) (node (lf 12819112095) (lf 8121147447) (lf 8265096202707324796972) (lf 12819112095)) (node (lf 1450033) (lf 3391851) (lf 1053959967663112256) (lf 1450033)) (node (lf 129207314784459) (lf 1053925882802470936) (lf 8456700006) (lf 129207314784459))) (node (node (lf 1695919) (lf 15772442787) (lf 963882476215304220) (lf 1695919)) (node (lf 53330676293657) (lf 1720444884563640382) (lf 1008905279020466228) (lf 53330676293657)) (node (lf 12282388627) (lf 3473785) (lf 8456536128) (lf 12282388627)) (node (lf 6107619411) (lf 963853890657894424) (lf 720658409657204758) (lf 6107619411))) (node (node (lf 46731190509573) (lf 1957999) (lf 117656200593436) (lf 46731190509573)) (node (lf 56628540203047) (lf 3162391) (lf 100062269538358) (lf 56628540203047)) (node (lf 12416622745) (lf 6845628423) (lf 963886876006727764) (lf 12416622745)) (node (lf 134155184283858) (lf 819749693805658140) (lf 134155184283858) (lf 134155184283858))) (node (node (lf 1253401) (lf 202317723467824) (lf 8456634396) (lf 1253401)) (node (lf 3020251173) (lf 3490133) (lf 112156897542208) (lf 3020251173)) (node (lf 69823216672799) (lf 83571339657240) (lf 117656200872022) (lf 69823216672799)) (node (lf 66526426865689) (lf 954862082686615580) (lf 66526426865689) (lf 66526426865689)))) (node (node (node (lf 319495) (lf 123710025195727) (lf 100064014286876) (lf 319495)) (node (lf 12819095703) (lf 7986798647) (lf 8265105209906579554348) (lf 12819095703)) (node (lf 11215908654132681342992) (lf 3375473) (lf 119853479051328) (lf 11215908654132681342992)) (node (lf 44535388921925) (lf 7822338305145354944536) (lf 76971719622664) (lf 44535388921925))) (node (node (lf 5435957257) (lf 195719848296484) (lf 1008922871206674460) (lf 5435957257)) (node (lf 2885984291) (lf 3227907) (lf 98963563216948) (lf 2885984291)) (node (lf 3557072917) (lf 3416479) (lf 8456552512) (lf 3557072917)) (node (lf 14698586323) (lf 1008889886260592664) (lf 101165136805910) (lf 14698586323))) (node (node (lf 117110136283283) (lf 62129856929839) (lf 123152148201500) (lf 117110136283283)) (node (lf 1515687) (lf 3211559) (lf 100063611715638) (lf 1515687)) (node (lf 12752142490) (lf 1053958868151468043) (lf 1053958868151599188) (lf 12752142490)) (node (lf 12618104422856315822162) (lf 963864884028997660) (lf 12618104422856315822162) (lf 12618104422856315822162))) (node (node (lf 18143619751945) (lf 811059) (lf 918828887084367916) (lf 18143619751945)) (node (lf 792728653582860428) (lf 3318163) (lf 112158642372672) (lf 792728653582860428)) (node (lf 1663171) (lf 8264916047727113371672) (lf 123153356292192) (lf 1663171)) (node (lf 122610379350171) (lf 98962757812252) (lf 122610379350171) (lf 122610379350171))))))
set_option maxRecDepth 524288 in
private def p11494 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18b614b862c8bbb0a9c2ee82a0876307dc0f483b0864f0c2416582a1064e0742322c239065d190e0dd812900090c9e02780c5029103e6117827501ea03e419386408987130c320c22f048d0bf617e82448c47188c25842238426088a157c17101ca0aba0e3c1c7051518fe18b8341068517a60db82130bd118f612d82b68657058c195815e80b3046c13a40078252049c00380588c7702fc15f862585ca039a124c24905510fde31283f6899b0a4c266463982760572277c291052e0a4c277463784620964123463582be04ee09c813b002118ce14b829509a50d0e1188267068612aa239c47302d2150a318c173057118be10d82150ad5178e0b185e302bd123e2ee82a682f304cc0bc815c88f305b421543d982f60572187c48f0bf5073e0e7830e87ab0f540b2816d07b10f5623c83d48c5b0494002830a88f7062418e43f788f605bc1fb41d583aa0c3a315c22d0526177a314c16507fd189e14982a887ab0f540b383f288f305a423c462582ca188e0b5848087b305ac1ec447982de11e2310c16507f90b760b684b683ab0b740ea43f582ca10b20e5c3f502d212ba0d4c1cb0116080a0cec1890bcd05fe0bf81a90339187e0ae809b0119040e0148102877b02c405683bc8c131824215461d81620dca180c22306020a9a114c29104510ade14e8173056d130620081690975101e203816d02ca10ca203c40702d2130230dc61b080917de19882ac8813186420442b58532098415a44038bee100a30dc16d02ca10c230cc16d02ca10d20e4c1c90515185e0b6840a8c2b01542f94613844a184618082ac880b10140b484be89870b641a482b6881310240b484c28c1f0984255460b8c1618360b681650851182e1fe8169096d0c9e193823c8c1302bc1c94601897205a41ff44bd897a05b40b28422897b0fdc0b484b08807100c0b484bc8bfb02dc1b143a183da0e822fbc16502da10ba2ebc2990c11078e14a81e285cf094c173428d851a17f22aec0150bed08860d6822084df0b142eb41e383d206cc0f1426d8416076a01bc26d006e09ba173c0eb020107be0f581ef03e215720a6c293045a1804154402581ce0b9c0124001829a0002304c2610481181e130817309550aae14a82aa85d70b0417545c3845a08ea2d3c5b90b4e01e42e145a38b5601ec2d14605850a0a240614603889e07b422e42fd85b20bf2300c331061208ea2ffc293054d17f60de82a3051517ee117823a8227025c08945f98262017c0a445d1842a07ea191c25904620912171c2e30645052e067814a839f0b740e742d383221742150c22f047906d60da81d0829f0a840a74025804a041c16945f7817a031a255c299056d12a629e81670951128e2a281670955123e2ee82a887d70fac291446f831600421f5c16709450926124824686b309d41a8c2c3066d044e0898038858f041c08f82c701cd0d0e123817101ca057219fc22d04790cf60d981e703a10bd617a83468677033c0a243358416075a196c25b056d06fe0df85f48657044c0bd4329837e075a193c2e306310c6e103831a863b0b2c184823b04fa073a18dc1bf03b50c560968148862706f40ec430d81d6058a185c33105550c16075824c859f0b3c1a842f381d60572167c16906b10abe096815c818303040774027804e0094113424985e60c62114c2f30555089e1178248843b08a41578226838b0714102821d040108de11b82ce8607060c0c0828a85ff06f40eb42b38256051206cc251049d027e0de85f4800f03640034093813e17da011c251056500060498000803b007401142f7891e0faa176c33506250b8e19a830a857f0cb415f42e1860a0c0a16ec30505ed0b66193831a85af0c9c18a42d5864e0c32140c34305010af619e82bc85830cf416e428186520a02003c2c1000d0afe15f8006857b0af40034149851e05220eec28d03b9076614681d883af0a340eb41db851a076a0a3c28f028d052e147814a828b0a3c0a24283851e0a0a167c23500210b3612a8100858f17e417140db803e036a06cc31d05a900ee12c846e805b007401682cf06760b1c0114005867e0cac140400380de0bb2000c0790076042400e800105fe0b8406c800500060b5a000c01d059a0b6400042e785fe0b9a168c2d1005907f60db821303f9039e01280e68be706d40fb85f2858b0b1417b43338602088a183c29105510bee19f82fa85e70cd419942d385a600b2165c33f05e50ae614d8217057101be19682ca80430d0418340018042000403745f9867a0baa2fbc04500e10b5e037802105ae0cec1634325868a0c5e19f831685d3047c01682e906760b3a161c2c30649176e14885da8beb0a3410781d68be7074417b82ab058b0b1419c45f1815e088a177c33f05dd17be147812b028d17b614882aa85e30d0c17845eb82ae0be6146812d00ca051a0a7c06d029d0bd619a82f485b70b1416d423986860be2006c00d001e08e22f4c2a103de01b40f0419784a208240cb81a286030ccc19a83008bcf06cc0e745e582be058c06085e3822603ba141c12d02890796141828503c917860228068817708340d240b9817600bc05c4111822209c22efc2a9047a17761988309867e0c222edc2a9056e1766197834186860d022ebc29503e20aaa2eac2970555123e0b4816f091d0fae218816707d5174e0e081c30021174610981b703f5) (ReplayFast.packedGroup 6 0xd0a123c167048d03060b480c0845310d40b7849282bb05a40b383d707c60f7c0b982288183059c1f7407b825a0a0c060807b0bc90306096828301820572272c295052e1392250c1730985126e3238314890b174c0eb43bf8a1607160b4844682ff05fc0e241ff890a05bc21340b183fe14440f4850280ff126c05680b1077d01262d585b300fe171a006c00d009112261f28488849312841248550876b0ed42a981f1074d0ed60fb81e90769156e0b4844287cb05a40b383e48ab305a41b744a582d2180a245c52502d21172234c53702d211a21d7c169089d0a160b48450841f05bc2454201850a08020e0c0670949069e10781c1034e07720bdc17b03d207c41d7454f82d20fe2274c16d08491226215816f091113260b284c8895705b421844a580be0042250c1f103d20e9224fc32d0855125e0b28600878718a4215432d82d205b425c42af865e0d04198831707860abc1964463808e01a2139c1fb04e510060c4830e8143028419543bb84b6040213dc4a50b8909e606283ba839f04b40ab833a820f0624083827904f6073c11d430b88f60c2a080c2c3020209d21e0c47b0bed0eee0ab8282868f013c18a405b80b60d1a1d1c20900450c7e032831a827707c409d41db83b60522182c305029107ae0f585e6860b0a24136405984b201620edc28903b50b66149825905b107f60f681fc8443084c11042c583d20b1215bc289028d0aae062828284af0964139419f84b2067c139405580aa0bf2123c649093e07a424b41e788b2113410d84628327082c0ee40c78326031a040c1e7010103ce1548331062e0b64079824683570a4c12c8627026218ac16c833709420b0c020827282630a4c09841118c5e06ac1824021880a0444200802104c21022010c3d501d60a1c0ae817107fe100412b8275022e0b9c06280210811095e0b8831f068212ac204411187aa18bc18281ab04ae100420283ff055609d41908309067e031408882e685570f5408b82e7018a18ac20341cb83960594155424583d2194a0cfc19f0489093e2ea85d9056d092e127824a83ab06240ea83a2874306f419a43338afe07d42b342ab82da1082111c2230a52118405683c083bf0a540db8213054e19140ef4265838e15ea0d3c05d00c6004209bc209026d027604e8047034d088e11180af016e10ba111c61d072d041e0c481f3020d05f60fc86110be1056e0be8612823304641328274827701b41d0410384aa056c081813a83fb0ccc155408f83fa023c111435980c6076216cc359055109c60f884e884df015413782fc849f093c2ca82670b31093e12d82610b25092e2cb859d04b2166a0bdc55b03ee0eea08ac22d056a0b642eb40ed849e092c08a8270818703b4061407b813605ea03cc07900f6167a243c16f02d2121a1e1c25b0c8100ae00c802a877302e42e343b1838e160a082c25301d604121d6c1ad04e50e8e0c4823a87430ab404182db067107be06782b283cf07bc0f381f703f2153a0f3c1ef0ad607bc0fa8558810302041e183ad03ce0ee2040c08107620e8a040c1f3074101f6040807c833b07a40ce4635845e18b2317c25301d6093a2dac0d300ce05222d4c0470119169601b82710356093a0ffc1ed03e614020d3c1ff011900fe01f81a70059168e01f801c8b430e0c0b6836680fb171c2d2807d0b6915e60b483ec87030df41c0410f836e043a2b8c16301360572247c1ad04490bf60d981e903a107ee02084a0821f064417e81fa81fb123c2fd403981fa043c0b1809b0071022e04580e90c71022e008808b0c690ece07582e7020a010c015431d831217ea124c1f7076504c611882590491040608b8100820f0c7418540c78262004204cc09d013100f601e8107017e0054079811f05d6031a102c2050119080e12d82468097011c02582028567055415945698ae20f340f5856286a3083c0ee427786a209da040c5a3010201e42df44a5894a020403c85bc894b168403d85a88007000c08f44a1817e03cc163449b88be0dc405b842c871f0e3c05b80b106d50e3e1c780af08490f161e2852d073a02bc21a43c58936118c05683c4893702dc0588376808b011403942c58bce0b14155422983da08a21edc06503b10dfe0b483da86fb0df41bf81f306f50e0624d84a503ea0e021bec1f903ee125a174c37d09410b8e130833f05c609d216cc2d7069100863078021067d0b5602081a705d1040611782d505b2040411e40d781ae090a1a8c3510551148e09182808203190406280e502010c1612983048653081c19441c982d2106209ac41902d2136a098c1350261071e31785230af1064e15181c6813302840af4071825a051a026c099009a01c209bc193034504c615181c8825f04bc0988010826b04d409b80108a47085c2b4451b8ca2146a10ac523042a14aa024c04900960a2a14dc2910535133615483070999146e28d850c8ca319440f4865103ee0e3a329c1f10755194628081f10719146e28d81eb07350df632881e903ee0df2328c49503e20dea327c2590a7d128624d84a103d60e02326c4db072e01b428b464b845e0912274c06d0b7d0d1e32381448573096c1ac85ec85370a6c14e84e881ef096407b4229857208a41a3464983da07cc24a46478196034400844a7831e07ea07cc4a702ce14d207bc0f906420c2418b82a101ee1902012c1070049)) (q (ReplayFast.packedGroup 6 0xcc418b83090006007400980250baa0cdc1618331052e05a41ba837106de016409882d90bba11ec1b080e5022e031406b4025874e0eac118805902620b641bd80e5022e033c166839f033e17ec1d240138baa0cbc11c806d03c6010400181c50026156a00fc16902ce0f7200ec041003a06cc00f8169004a0e1c31a83c6804b08c43168362803f0564016401d8082000c00e81650709007626480d3002701b42ea833905b60cdc16182d7052e08c400e806b00b204c412c82d904ae090c08e801f01aa009407380a705ca04ec043806f0026168a020c04109a6000c26883890c660a9c19882cb00aa102a020c633054e0cdc16b80410a2a1464044c231008b096412040418c66000c153833105960104283839500aa10b2020c2a7066e0b0c16b8231008a0224098825905b2095c121804101aa03d41634089854e0cc4165850b00aa10c203ac231003a04c412c82d904ae02fc0798041023e0bac0644049865e0cc428582b90a6501161cc81ab072500b61388075008a02540244003800600b40e48089005a000c0528416815305a40b383d6814b13941538331065e0d0418b8169025a0d0c20f4089805a000c028c16502d20fc2016c00309ca0a9c19883090712136c26984d70542031400a840b005a13540c9806702de11f401fc421050500b6205817d042e138200ac6170959000e27280510006005401f82df09120a9c19b82d700d6007419c82db065e08e4198831706120a842fd8027018a005c016808906f20a9c19b82d700d6007419c82db065e08e405280ae811302a41b3402d854e0cc418485fb0542005c18b8027066e0b5c035801d06720b6c0c9804f035610c40168378807f00540018051007e122427282a7066e0b5c035801d06720b6c198831706120a842fd8027018a005c039808907a901ce0b4816706c100fe0b4816707bd0056014800380a21394153833905b60cbc11c833705ae0cc418b8309000608c400e801500e60a842fd8027007e005c042806b015a1684057c0a902da00b425b804f0bd20c6c25a40ad82b2053c1fa8382810b13a4259407380a2000c00a832c807f0144001801502b2059401e803f01720fa42e3403f829e05a41b1403d82ca153a00ac4e5054e0ce416d80cf0bf201cc00a803f015e0e4c03680ad019e04f418285b90a66013c09882d9007a0212057c0cf09ca0a9c197834106620c5c18482a10bf6009c00b80af014a04b4055c34307390296153833705ae01ac00e833905b60cbc11c80a9068e00b6036813b010a0294055802c815301b421485e9084e0c6c027813b010a02d4054802c807f1394153832f06820cc418b812d0686147200ac0cf09ca0a9c19b82d7003a00fc03581090ab217e403982a706720b6c0368015015b02e405b85b6802b01b418285b9009e04ec04280ad014e02cc00a834f0059042627282a7066e0b5c03580cf003a0ce416d832f06820cc418b8309054217ec0138017015e02240b4836d0c620dda06bc2cd06d102261a3808380da04ec04280a7016600b2035c23104d2090201fc0cf09ca02bc1d78169054e0cc418482a10bf6005c18b8027066e0b5c00e833905c20b6c1b5844d071e0c540278083011201ac112803f06010076118826b01ad000e20180cf0bf20f24039807f02a210bc1cb864d000602e411185b68007033c2fc807301e2014427282a706720b6c0a783050b72013c07180df029a04ec04285bd0b76005c055801d0212000a0a8c0cf00fe02bc1118169017b0ecc1b940af819e0c1403383350512108419d407f88a605a428b40518786083c07884e5054e0cc4184832f07fa0b3c19c82db027a033c2fc8073050a01fc216839506ae14bc15085fb002e014409d8151015e053c2934051809e01440a4812301790546036813b010a02ac00e82c901be0b042ae85ba80ff1394153832f050a033c11c815100fe0a0a0a8c207041605a41de407f819e076c0278067084201fc09d815088430cd406780df0ba603a430243fd88d605a429c43f58c5a06c40ec804502da05942df842500da0d9a1dec45f08a20dc42f4845a816f02dc1de86090a490f2623283c90a6215b405683b3868e04ea02dc12d00b5041e0f9810683bf07b40ef425384a60eca1dac3b50ad102de215836f016e11721f4c3d907e60e0c05784b687b305a42fe83fc84e709cc16f81f106ff0d9c1bcc16f06f10c9e205816f08f90bc6243842885bf120c0b78424857308bc0d98523064d09ce0b3816906c207c41ef41a5890205bc21140a1811610840b7847e8117059c1bf4029805212340b7842e8053059c0b483e8801f00a4007404b89fa05a421e404788e205a42a0402984aa00a40d2400f80d2003c023804b0142022a119c57107b1070e14b82a7066e0b0c19883170bba08bc12d82b904e6080a0dcc509055e143a0a8c16906e1053e0e18270821b0fd40b480db8a260bf428240bd85e201b40a78151017a043406d82df057a08cc0dc8280849f096c12744c18b1216142c7826d84ce093a0e1c073008a070c136405b82ae016c03843b7888207a42274245848a155c0fb83b687eb110417e844e878713040b683f4850b0a1428a432d865a0f0a069c165098d018606980610629139614984e48927141c0fb839484530304114420f841e0f9c0b3842c841f05a4107441789b205a420b43ef825a) (ReplayFast.packedGroup 6 0x82c031832903ae012c2e9401182ae052a002c005052e000c154801d06620cdc05880110a26146416f803d04aa0eec28e4011852e0074058803f05520ce4170833105f60b2c02480510a4a036c244808f009e0244030851f062a07f424780cd042213dc12a8209026e06a40084051852e0aa4198832f0572073c0d2403f85520cbc198842508560ae4211401d85520cc417d830900ca0c7c1a8801d054200b602a80c502460522002c003052e0aa419c82e106620b2c19b8051016200fc1ea805907e612dc259835506a612e4258802d097e015c1628053045e06cc12a8187000a0244093810103fa089415e825f04ba08640d782d080a301441a881bf0bea0f5402581a680a30a5c154833905c2072c036805102da18340f6842480db0cb4117832900da12dc2598405044212d2036c62d02da10940db842680b3016423c403f8596127c117806b007e12da035c12502da001425e81b3084901a61988059861204fc1504055845e00140d881d880a312dc0f684b2809704e407481630ae216a201fc4b1067a12ca01ec4f508f61402016c0150971007627b85250a260b4c28f4003803a000c1cb816906e5000e00e800303ee00b42848169088900b6016800303f2007401e83a102d2118201ec01d074214a2016c00303e201fc00ec01d005a0e240b48364803b00b400181f7007a0074268403d800607e40f8802d007a00fc1d08169082500fe0f88169082100f626983a109a900b6016803f00e600f401fc003052e07dc02582a9065e0d041988317007e00b40b383f7025a12741a184988097000c0fb803f005a143c14b82a9065e0d0419883170c4604b41a18506807f00fc0168073005a0dfc01fc04b0742000c0168272807b00fc01e4045871a07cc1c8402d805a00f401f8169052e0aa4197834106620c5c096837106860dda01fc29705520cc41978317068204b40558394805b000c0168297007e07dc0b482a9066e0b5c220822f08860114223402d807e000c0fb8505000600b4249403f80aa05a402883a100a2000c0f8803d052e00fc2274055852e000c0f88051007a0e84289803f825a08bc2ef85b5018a00fa028c00303f207dc025843f02d2140a025c00303f207c401e804b052e0aa41978341066e0b0c198831702d2122c226822f061e027c096843908be067c1a185808097000c0fc803d052e1494154832f06820cc418b85270356016201ec03d0b4205a40b28362807b000c0fb84bd0096000c0f88051074200f2028c04b000607c41d080848097000c0fc860a808f05a4310404185ba10a200ac4b3095e06742584003800604d400180250006005426b84d909ba08bc14985ff04b203f4198833702020c5c1618255033e133a012c0a9064d0056156833705ae05a420b841b05260222007c0510029000e0018025052e0a9c1978341008e05a4235860708e9000e0128029004a0a5c20185410006033c2178397054e0ce4170853100821424185861509f61484104812d001e0c52020c3a10a52088c247809f09f500360068068806f059c17b804507cd009601283d5052e0a9c197834106620c5c10783ef04510096020802500961302012c0410baa0cdc16b8025052e08bc185816900aa095401b40558876011421e4041852e0104153833705ae14bc118853704ce0902020c02500aa0a5c1858297054e0cbc1a08331062e0cdc020825500b2070c327810080b314ec1f7854680ab009414b82a7066e0c2c1e181cb04aa01ac009403b803e0692012c025007605a41df824f089500ee01285050a0e00b60d5850a804b0094016803b0baa0cbc1a08331062e083c0968343018100ee016829700060a9c19b82c3013e0e8417882f7041e028412c83ac805b00ec016816908ce012e1278468807700b40018297054e0cdc17f82b102d200de01b824f0076040201bc47704da11b2016c297054e0cdc16182d7019e04f4016852f0a6e00dc299826100ea172a016c003005a0a9a020c4f90356012a016c3a1013e0bfc1898067005a0ac419c82e1065e0d041988317066e01041dd83430a75010629684ff078a123c2a3402d831604ba012c4bd004a000c0de815902ca0cd41ec83b8804b000c14b82a7066e0b0c1988317013e0f0c19681cb046203f40cf8013895612fa001c0250026139c00184e3071609bc20c4025802600a4001801309ca0a9c016832f068200942b785730c0e15d2012c00300261394153802d065e0d0401283cb079e181c1e840258006004c01280cf09ca0a9c016804103660cbc11c83310596015403681e1042202f4051821d0445010627282a706720b6c19b82c305ae0cc418480cf0abe0d7c1d485550ac208b418a804f0aca04642e1833f002e020c1318240805b0cc41658509072e145c02a842e804b100c009c041002602a4012804109ca0a9c19b8013005a09540b48417083601ac20a402d89ca0a9c19b82c306620c5c1658169082e10441b2841b081a08c40cf81ea804b01040098003003b05a42074013802601042ea833705860cc418b83090006007401285d5066e0b0c16b8331052e00b4037828502d2115402c83de80df09540b4845508a2113c035c259020100b61d7822f08f61534022854a804b155c2a9823100b204c416c849501ca045c06782cd0a92067c2fd8550803b004c01e8040802701042ea83370586))) (q (q (ReplayFast.packedGroup 6 0x542cd85970b2213cc1188641053e0c641768240802b0004009801d01ca03c409680030496005400f80230006018414c8173098611ca011c4ed0b260a74250401f8b16161c27582310c7a0c94101401d819e0c54096823300620484166802b01fd005600185430a7a14d426f835b06ba00541a2834906120c5c161833f0c6e095c0fd8274802b0d0c30782b5062e05dc0ba832104ae0b5413a40138006128c0348003095200a42a180f709210006000812d019e03ac1738121046500461988489007e083a000c12d003a055c14780e301c2037c18a80010bf2019c11b80c30ba601440e04001862a04b4147800104520054027801100ba03e417b80a1041e062411680130622175a00ac01508c60cac0af8163005e00d404c81130439005600c80488023004427782a9065e0d04027819700960bdc012803b041e17cc30381fe800308a402780010022017424480150702059c1cd81f50a5500560508015041d0046025803b03ee014a000c2bb0172011c02780230746018c00880810536007c02e8027000200b200fc04b00760574035401180c6011c008801f091100b6251820f07d6183c17a81b4803f09440c681e501da068400f802d070200dc08a81670429007e05c801e80d717cc0ff4063813202741954011809e004427782a9066e0b5c031827d05ee175c107401186fa059c0084069800603e2032c43302de124202ec05d0891018e2f683310596074401d406182d2107202ec1690a19007e02585a7003e09ec07d805987da05a424840578382126a02ac067090900f601e802982ce15e200ec01d00b604b4147818b030200a2026c11b05c5007600e812d050601c4023833b01a2118c026815f0096025c03e4053891202841e0803a8093094405d401d8506034406780cb051e00740a3805f0382174c1948049006601ec11b80518516062c152401d82860072026c12d00e2118c195404b80e60dfa024c08d0655011e026809302bd01160ca80d8807f0c2419f4037879a158c0fa857c805b0ccc1e9402983060a941454027838e0ec413282130aed006e128801a803f16bc03c85b0803b0adc0ec401b8b4a0932000c5cf0b9a17242e080010b59005e0a281470036178200ac22d03a9004602281f903ee140a001c003004a012400780038022000c014401180920042009c309059608ec13e81d28023000c201400583d20c2a001c297000a0aa40018169066e0b5c244822f006d000e00181cf000a0a5c00a40058022122414b8003000a0aa4198830904f20a82008c003039e00161ea8005052e127c009825505520cdc08082590785001e25a816d084d001614b8017000a004415481690116059c17b833107c20c5c0c88323041d0016002817f000d005e00181cf052e004400ac2a9065e0d040b284050c7a1022008c0170022001c002829705520cc41848015003a13dc15784fe803b0cc41848015062e05fc00e831d0a3e0644191852e803b06e428240178022072c24f84bd052e100200ac50b0a660c7427e4011800e0e840024007800a000c003801107aa00540b4816707c607cc2f5801e802b0f5417881f3034a06f41ed4011809203c400381cb002205a40b2804703e612f41ff829705520cc418b8309069608bc187801705410046003804103e612f40028003037a0d64189832900ba012c2374007852e001c00a816902ce022c1f1801105ed005602480f1000e17541988317052e05a40b281cb065a0d2c117801501fa177400bc017030a0ca41fd81910c86009a003c003000e0074244829701420bc42ee8107018a06940328314803b0124003c3d5052e001c24f8015897a0c2c0e5400781e2072c1968329052e03f40c285dd002e0a9c1988317045e0cbc003816d06a612d40c88027037604a41404007852e03f40c285dd002e0a9c1988317045e0d341f984270c5a06440dd8026800b000c0028007003a00b400a803d052e0aa419882cb066e05a402883b705520cdc18781cd007d014612a8169021a00fc0f484570776115201fc25508960eec1df403d82d2059c00f81e907bd00b6028801d000e0a5c00282a90662000c016803d003e0c240b4803e805b091c14b82a906620194252822f005a177a028c0070093073c001403f83d210dc18e844e803b000c0028007003a073c1f2829705520cbc198816702d2007c15c83de804f009c3258227021618ea00ec0070bd6000a00ac06506a100460d68014800f00140018011003a059400384cb03d21312003c297045e177c187801705520cc418b802700ee001a00ec011000a000c0b2860100ee0a5c1548331062e08bc07e85dd004e005c003c29705520cc4165832f02d212f41a583f90366061c17e80070501004600e800502ca05a4023801107f100560ad827680230ca40ef83fa800b00fc28980050a0a0a5c0f482a706620b2c17e804f002a000c0088488807f005414b822f0bbe031418a8015052e0aa401f8519055e147201fc297002a001402782a906620b2c17e81b9077d001600a8005000600f60328192802b00f4002849f07aa03c414b82a906620c5c1658309065e08bc013830f0542005c01f804907e612cc1a980150962014c10682550366061c0d18281031e049c113864b057e042c3124049852e01a4154403f85960a5c03584b305fa12c201ec005003b000c10581dd07aa) (ReplayFast.packedGroup 4 0x1425e861b080608bc12d80110652001a008c21b021d001614a80048013002402083d5001a041c25e800b02660054204400987aa0034004840308120a441878189074212f2004c133020a094c18682f305ce0044004809b011a0814088821f03320802006c0030032072c00680a08033000400183d5001612f40c4814d0785005e11a80448023010c01c400b81d6094c008800900160c6c00b82870c3e0c3200bc62f0222066a00ac30706620cbc201863f0785004e00083d4801b004418a4001803a04b419d8013001a07bc000401184a60064082400d80020074006812b0bde0acc0658011002a081c02a4011803a000400680110566032c2f7805f02560a3411a80568023005c1398010802f007417c800d8022000400e828f002e007c01182a3050601c4068800c80470aac012401f800204ac147805b003e008c008402582f6092428d82e9048a01341da40178002004400e812b0506009400b8023054603740a9402580220004095828f003a0a0c06880cb00b608d40638023807600f40f482de8023007414180c500220a4c107401f85460c0a008c011054d00760aa8000802b178c2d4803301de15c2009c05902ce0192000c0010006092c009801d01ca00542cc85950b1a1514278859d0532128200ac0010026007407280030496)) (q (ReplayFast.packedGroup 3 0xcdc16b85d680170aa414983070a7e059400084cc800f0d0c20140038002001c001800f08120a5c154833705860f5430d80eb002e00242ed827502e2045c179810302c1002613083c2800f00040e5800702ca001c00181690041001e0038005018a05b431584ba800f10d41488005018a001c2ef822f0805001e00280c50c560a4418385df066208ac13e827f06120bbc17d823f03120fcc0b58141009e108c18d81930626001c1f3845b0c5e063c2e8400787c611640f384a70c5d00160008005092e000424f8005800a00040e5400580020014006840902ca05a40108133002900161ea8009010a001425e800b0812) (ReplayFast.packedGroup 2 0x840700020cb40018005018a0004005833106120cfc1e14003800604f430d8619001a0f0a001c003001600040048133000d00260008003080a002c19b82c306620c2400980eb02f2006c115823d018a0b3408b827500121022003c32f06820cc418b83c3000e1022006c22d0016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11494 : (runProg 5 (evenMask 217) (s11494,get4 s11494 0) p11494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u116 (R u100 (R u99 Z1847 99) 100) 116)
  have u104 := (R u116 (R u100 (R u99 Z1850 99) 100) 116)
  have u68 := (R u116 (R u100 (R u99 Z1854 99) 100) 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s11494 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2342 u125 125),(R (R Z4947 u78 78) u115 115),(R u1 Z5 1)⟩,⟨Z564,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5237 u96 96),Z564⟩,⟨(R Z1124 u94 94),Z3760,(R Z5608 u96 96),(R Z1124 u94 94)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z4782 u124 124),(R (R Z5851 u120 120) u127 127),(R u99 (R u65 Z1700 65) 99)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z2475 u46 46) u64 64),(R (R Z4980 u78 78) u96 96),(R Z162 u20 20)⟩,⟨(R u71 Z751 71),(R u57 Z3034 57),(R Z5283 u124 124),(R u71 Z751 71)⟩,⟨(R u84 Z1209 84),Z3827,(R Z5628 u96 96),(R u84 Z1209 84)⟩,⟨Z1959,Z4859,(R Z6753 u68 68),Z1959⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2634 u35 35) u52 52),(R (R Z5015 u78 78) u114 114),(R u7 Z344 7)⟩,⟨(R u65 Z843 65),Z3323,(R (R Z5350 u96 96) u124 124),(R u65 Z843 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3880,(R (R Z5647 u96 96) u120 120),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),Z4885,(R Z7287 u108 108),(R u121 Z2117 121)⟩⟩,⟨⟨Z480,Z2830,(R Z5038 u78 78),Z480⟩,⟨(R u116 (R u84 Z1011 84) 116),Z3505,(R (R Z5442 u96 96) u127 127),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z4734 u78 78),(R Z5779 u115 115),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2212,(R Z4929 u78 78),Z2212,Z2212⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u126 Z2382 126),(R (R Z4951 u78 78) u127 127),(R u65 Z21 65)⟩,⟨(R Z572 u28 28),(R u121 Z2963 121),(R (R Z5241 u96 96) u114 114),(R Z572 u28 28)⟩,⟨(R u7 Z1135 7),Z3776,(R Z5613 u96 96),(R u7 Z1135 7)⟩,⟨Z1729,(R Z4800 u96 96),(R (R Z5857 u114 114) u120 120),Z1729⟩⟩,⟨⟨Z292,(R (R Z2505 u104 104) u108 108),(R (R Z4984 u78 78) u96 96),Z292⟩,⟨Z765,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5305 u115 115) u124 124),Z765⟩,⟨(R u57 Z1251 57),Z3833,(R Z5634 u96 96),(R u57 Z1251 57)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z4864,(R (R Z6835 u68 68) u108 108),(R u99 (R u71 Z2016 71) 99)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z2744 u54 54) u61 61),(R (R Z5019 u78 78) u124 124),(R u65 Z421 65)⟩,⟨(R Z886 u20 20),Z3352,(R Z5379 u120 120),(R Z886 u20 20)⟩,⟨(R Z1339 u94 94),Z3884,Z5708,(R Z1339 u94 94)⟩,⟨(R u121 Z2125 121),(R Z4890 u114 114),(R Z7483 u108 108),(R u121 Z2125 121)⟩⟩,⟨⟨(R Z488 u78 78),Z2837,(R (R (R Z5046 u78 78) u114 114) u127 127),(R Z488 u78 78)⟩,⟨(R u93 Z1054 93),Z3545,(R Z5479 u124 124),(R u93 Z1054 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z4740 u78 78),(R Z5794 u124 124),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2245,(R Z4933 u78 78),Z2245,Z2245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2401,(R Z4957 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u30 Z664 30),(R u57 Z3019 57),(R (R Z5245 u96 96) u124 124),(R u30 Z664 30)⟩,⟨(R u71 Z1165 71),Z3786,(R Z5618 u96 96),(R u71 Z1165 71)⟩,⟨Z1879,(R Z4831 u96 96),(R (R (R Z5862 u114 114) u124 124) u127 127),Z1879⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2518 57),(R (R (R Z4988 u78 78) u96 96) u120 120),(R u71 Z321 71)⟩,⟨Z774,(R u126 Z3207 126),(R Z5342 u96 96),Z774⟩,⟨(R u121 Z1271 121),Z3859,(R (R Z5639 u96 96) u114 114),(R u121 Z1271 121)⟩,⟨Z2083,Z4869,(R Z6942 u108 108),Z2083⟩⟩,⟨⟨Z441,(R u126 Z2806 126),(R (R Z5024 u78 78) u115 115),Z441⟩,⟨(R u84 Z904 84),Z3384,(R Z5433 u96 96),(R u84 Z904 84)⟩,⟨(R Z1365 u28 28),(R (R Z4103 u78 78) u115 115),(R Z5755 u114 114),(R Z1365 u28 28)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z4900 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R Z5051 u78 78) u120 120),(R Z540 u67 67)⟩,⟨Z1076,Z3572,(R (R Z5506 u120 120) u124 124),Z1076⟩,⟨Z1553,(R (R Z4746 u78 78) u115 115),(R (R Z5809 u115 115) u124 124),Z1553⟩,⟨Z2252,(R Z4937 u78 78),Z2252,Z2252⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2408,(R Z4962 u78 78),(R u65 Z66 65)⟩,⟨(R u71 Z742 71),(R u57 Z3029 57),(R Z5272 u115 115),(R u71 Z742 71)⟩,⟨Z1191,Z3805,(R (R Z5622 u96 96) u120 120),Z1191⟩,⟨Z1911,(R (R Z4835 u96 96) u120 120),(R (R Z5869 u120 120) u124 124),Z1911⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z2556 u114 114) u115 115),(R Z5005 u78 78),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z3234 u61 61) u64 64),(R (R Z5346 u96 96) u114 114),(R (R Z807 u78 78) u96 96)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3863,(R (R Z5643 u96 96) u115 115),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),(R Z4874 u124 124),(R Z7211 u108 108),(R u57 Z2097 57)⟩⟩,⟨⟨Z461,Z2826,(R Z5029 u78 78),Z461⟩,⟨(R Z938 u20 20),Z3428,(R (R Z5438 u96 96) u115 115),(R Z938 u20 20)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z4451 u96 96) u115 115),(R Z5759 u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z4924 u78 78) u96 96),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩⟩,⟨⟨Z551,(R u57 Z2939 57),(R Z5195 u96 96),Z551⟩,⟨(R u30 Z1087 30),Z3716,(R (R Z5603 u96 96) u115 115),(R u30 Z1087 30)⟩,⟨(R u93 Z1590 93),(R Z4771 u96 96),(R Z5821 u124 124),(R u93 Z1590 93)⟩,⟨Z2261,(R Z4943 u78 78),Z2261,Z2261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z2344 u125 125),(R Z4948 u78 78),(R u1 Z6 1)⟩,⟨(R Z569 u28 28),(R u121 Z2955 121),(R Z5238 u96 96),(R Z569 u28 28)⟩,⟨(R Z1126 u94 94),Z3762,(R Z5610 u96 96),(R Z1126 u94 94)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z4786 u96 96),(R (R Z5852 u124 124) u127 127),(R u99 (R u65 Z1701 65) 99)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z2477 u46 46) u64 64),(R (R Z4981 u78 78) u96 96),(R (R Z164 u20 20) u36 36)⟩,⟨Z758,(R u121 Z3060 121),(R Z5290 u124 124),Z758⟩,⟨Z1235,Z3828,(R (R Z5630 u96 96) u124 124),Z1235⟩,⟨(R (R Z1971 u98 98) u104 104),Z4861,(R (R Z6754 u28 28) u68 68),(R (R Z1971 u98 98) u104 104)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2635 u52 52),(R (R Z5016 u78 78) u115 115),(R u71 Z363 71)⟩,⟨Z859,Z3335,(R (R Z5351 u96 96) u127 127),Z859⟩,⟨Z1322,Z3881,(R (R Z5648 u96 96) u124 124),Z1322⟩,⟨(R u121 Z2119 121),(R Z4887 u124 124),(R Z7407 u108 108),(R u121 Z2119 121)⟩⟩,⟨⟨Z481,Z2831,(R (R Z5041 u78 78) u127 127),Z481⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3519,Z5469,(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z4735 u78 78),(R (R Z5781 u115 115) u124 124),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2213 u35 35),(R Z4930 u78 78),(R Z2213 u35 35),(R Z2213 u35 35)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z2386 126),(R (R Z4953 u78 78) u96 96),(R u65 Z23 65)⟩,⟨(R u93 Z644 93),(R (R u121 Z2964 121) u125 125),(R (R Z5242 u96 96) u115 115),(R u93 Z644 93)⟩,⟨(R u7 Z1145 7),Z3778,(R (R Z5614 u96 96) u120 120),(R u7 Z1145 7)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z4809,(R (R Z5858 u114 114) u124 124),(R u100 (R u99 Z1793 99) 100)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z2507,(R (R (R Z4985 u78 78) u96 96) u114 114),(R (R Z295 u69 69) u78 78)⟩,⟨Z769,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5310 u120 120) u124 124),Z769⟩,⟨(R u121 Z1265 121),Z3835,(R (R Z5636 u96 96) u124 124),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),(R Z4865 u120 120),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u71 Z2019 71)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2766 u125 125),(R (R Z5020 u78 78) u127 127),(R u65 Z422 65)⟩,⟨(R u84 Z892 84),Z3353,(R Z5384 u114 114),(R u84 Z892 84)⟩,⟨(R Z1340 u94 94),(R Z4057 u78 78),(R Z5720 u115 115),(R Z1340 u94 94)⟩,⟨(R u121 Z2128 121),(R Z4894 u115 115),(R Z7563 u108 108),(R u121 Z2128 121)⟩⟩,⟨⟨Z499,Z2838,(R (R Z5047 u78 78) u115 115),Z499⟩,⟨(R u93 Z1058 93),Z3546,(R (R Z5497 u114 114) u124 124),(R u93 Z1058 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z4742 u78 78),(R Z5800 u124 124),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2246,(R (R Z4934 u78 78) u120 120),Z2246,Z2246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2402,(R Z4959 u78 78),(R u1 Z37 1)⟩,⟨(R u7 Z710 7),(R u57 Z3020 57),(R (R Z5246 u96 96) u127 127),(R u7 Z710 7)⟩,⟨(R u71 Z1169 71),Z3787,(R (R Z5619 u96 96) u114 114),(R u71 Z1169 71)⟩,⟨Z1902,(R (R Z4832 u96 96) u114 114),(R (R Z5864 u115 115) u124 124),Z1902⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2524 57),(R (R (R Z4989 u78 78) u96 96) u124 124),(R u71 Z330 71)⟩,⟨Z775,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z5343 u96 96),Z775⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3860,(R (R (R Z5640 u96 96) u114 114) u120 120),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2086 57),(R Z4870 u114 114),(R (R Z7133 u28 28) u108 108),(R u57 Z2086 57)⟩⟩,⟨⟨Z447,(R u126 Z2807 126),(R Z5025 u78 78),Z447⟩,⟨Z907,Z3388,(R Z5434 u96 96),Z907⟩,⟨Z1391,(R Z4261 u96 96),(R Z5756 u115 115),Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z4901 u120 120) u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5052 u78 78) u124 124),(R Z543 u67 67)⟩,⟨Z1077,Z3708,(R (R Z5508 u124 124) u127 127),Z1077⟩,⟨Z1560,(R Z4747 u78 78),(R Z5811 u120 120),Z1560⟩,⟨Z2254,(R (R Z4939 u78 78) u96 96),Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2413,(R (R Z4963 u78 78) u120 120),(R u65 Z69 65)⟩,⟨(R u71 Z745 71),(R u57 Z3030 57),(R Z5275 u124 124),(R u71 Z745 71)⟩,⟨Z1197,Z3806,(R (R Z5623 u96 96) u124 124),Z1197⟩,⟨(R Z1919 u69 69),(R (R Z4836 u96 96) u124 124),(R (R Z5871 u124 124) u127 127),(R Z1919 u69 69)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5007 u78 78) u115 115),(R u7 Z339 7)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z5347 u96 96) u115 115),(R (R Z810 u78 78) u96 96)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3866,(R (R (R Z5644 u96 96) u115 115) u120 120),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2102 57),(R Z4875 u127 127),(R Z7223 u108 108),(R u57 Z2102 57)⟩⟩,⟨⟨Z469,Z2827,(R (R Z5031 u78 78) u115 115),Z469⟩,⟨(R Z940 u20 20),Z3437,(R Z5439 u96 96),(R Z940 u20 20)⟩,⟨(R u93 Z1490 93),(R (R Z4461 u96 96) u124 124),(R Z5760 u127 127),(R u93 Z1490 93)⟩,⟨(R Z2187 u98 98),(R Z4926 u78 78),(R Z2187 u98 98),(R Z2187 u98 98)⟩⟩,⟨⟨Z553,(R u57 Z2940 57),Z5198,Z553⟩,⟨Z1088,Z3735,(R Z5604 u96 96),Z1088⟩,⟨(R (R Z1604 u96 96) u127 127),Z4774,(R (R Z5837 u124 124) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z4944 u78 78),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z2377 126),(R (R Z4949 u78 78) u120 120),(R u1 Z15 1)⟩,⟨(R Z570 u28 28),(R u121 Z2961 121),(R Z5239 u96 96),(R Z570 u28 28)⟩,⟨(R Z1127 u94 94),Z3763,(R (R Z5611 u96 96) u114 114),(R Z1127 u94 94)⟩,⟨Z1718,Z4789,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1718⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2480 u46 46) u64 64),(R (R Z4982 u78 78) u96 96),(R u7 (R u1 Z206 1) 7)⟩,⟨Z759,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z5296 u124 124),Z759⟩,⟨(R u57 Z1239 57),Z3829,(R (R Z5632 u96 96) u114 114),(R u57 Z1239 57)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z4862 u114 114),(R (R Z6783 u28 28) u68 68),(R (R Z1976 u98 98) u104 104)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2740 u54 54) u61 61),(R Z5017 u78 78),(R u65 Z415 65)⟩,⟨Z864,Z3337,(R Z5376 u114 114),Z864⟩,⟨(R Z1336 u94 94),Z3882,(R (R (R Z5650 u96 96) u120 120) u124 124),(R Z1336 u94 94)⟩,⟨(R u121 Z2121 121),(R Z4888 u127 127),(R Z7440 u108 108),(R u121 Z2121 121)⟩⟩,⟨⟨Z482,Z2832,(R (R Z5043 u78 78) u114 114),Z482⟩,⟨Z1023,Z3521,(R Z5476 u115 115),Z1023⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4736 u78 78),(R Z5783 u120 120),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2238 u108 108),(R (R Z4931 u78 78) u114 114),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z2388 126),(R Z4955 u78 78),(R u65 Z31 65)⟩,⟨(R (R Z647 u69 69) u78 78),(R u126 (R u121 Z2997 121) 126),(R Z5243 u96 96),(R (R Z647 u69 69) u78 78)⟩,⟨(R u7 Z1146 7),Z3780,(R (R Z5615 u96 96) u124 124),(R u7 Z1146 7)⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z4828 u96 96),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u100 (R u99 Z1796 99) 100)⟩⟩,⟨⟨(R u7 Z317 7),(R u57 Z2509 57),(R (R (R Z4986 u78 78) u96 96) u115 115),(R u7 Z317 7)⟩,⟨Z770,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5314 u96 96),Z770⟩,⟨(R u121 (R u93 Z1268 93) 121),Z3854,(R (R Z5637 u96 96) u127 127),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2044,(R Z4866 u124 124),(R (R Z6878 u68 68) u108 108),Z2044⟩⟩,⟨⟨(R u65 Z424 65),(R Z2767 u125 125),(R Z5022 u78 78),(R u65 Z424 65)⟩,⟨Z895,Z3357,(R (R Z5411 u115 115) u127 127),Z895⟩,⟨Z1358,(R (R Z4069 u78 78) u96 96),(R Z5722 u120 120),Z1358⟩,⟨Z2151,(R (R Z4896 u115 115) u124 124),(R Z7627 u108 108),Z2151⟩⟩,⟨⟨Z503,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z5048 u78 78) u115 115) u120 120),Z503⟩,⟨(R u93 Z1067 93),Z3547,(R (R Z5501 u115 115) u124 124),(R u93 Z1067 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z4744 u78 78),(R Z5803 u114 114),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2248,(R (R Z4935 u78 78) u124 124),Z2248,Z2248⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2404,(R (R Z4960 u78 78) u114 114),(R u1 Z38 1)⟩,⟨(R u71 Z736 71),(R u57 Z3021 57),Z5268,(R u71 Z736 71)⟩,⟨(R u71 Z1171 71),Z3789,(R (R Z5620 u96 96) u115 115),(R u71 Z1171 71)⟩,⟨Z1903,(R (R Z4833 u96 96) u115 115),(R (R (R Z5866 u115 115) u120 120) u124 124),Z1903⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2550 121),(R (R (R Z4990 u78 78) u96 96) u127 127),(R u71 Z331 71)⟩,⟨Z776,(R (R Z3232 u61 61) u64 64),(R Z5344 u96 96),Z776⟩,⟨(R u121 Z1276 121),Z3861,(R (R (R Z5641 u96 96) u114 114) u124 124),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z4871 u115 115),(R Z7192 u28 28),(R u57 Z2089 57)⟩⟩,⟨⟨Z453,(R u126 Z2818 126),(R (R Z5026 u78 78) u120 120),Z453⟩,⟨Z932,Z3417,(R Z5436 u96 96),Z932⟩,⟨(R u84 Z1422 84),(R Z4263 u96 96),Z5757,(R u84 Z1422 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z4921 u78 78),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩⟩,⟨⟨(R Z544 u67 67),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5053 u78 78) u127 127),(R Z544 u67 67)⟩,⟨(R u30 Z1078 30),Z3710,(R Z5599 u96 96),(R u30 Z1078 30)⟩,⟨Z1571,(R (R Z4748 u78 78) u120 120),(R Z5813 u127 127),Z1571⟩,⟨Z2255,(R Z4941 u78 78),Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2428,(R (R Z4964 u78 78) u124 124),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z746 71),(R u57 Z3031 57),(R Z5276 u127 127),(R u71 Z746 71)⟩,⟨Z1202,Z3823,(R (R Z5624 u96 96) u127 127),Z1202⟩,⟨(R Z1920 u69 69),(R (R Z4837 u96 96) u127 127),(R (R (R Z5872 u120 120) u124 124) u127 127),(R Z1920 u69 69)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5009 u78 78) u120 120),(R u7 Z340 7)⟩,⟨(R u1 Z814 1),Z3319,(R Z5348 u96 96),(R u1 Z814 1)⟩,⟨Z1288,Z3868,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1288⟩,⟨(R u121 Z2112 121),(R Z4883 u114 114),(R Z7244 u108 108),(R u121 Z2112 121)⟩⟩,⟨⟨Z470,Z2828,(R (R Z5036 u78 78) u114 114),Z470⟩,⟨(R u116 (R u84 Z1000 84) 116),Z3489,(R (R Z5440 u96 96) u120 120),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z4463 u96 96) u124 124),(R Z5772 u124 124),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z4927 u78 78),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩⟩,⟨⟨Z555,(R u57 Z2945 57),(R Z5209 u96 96),Z555⟩,⟨Z1105,Z3738,(R (R Z5605 u96 96) u120 120),Z1105⟩,⟨(R u30 Z1620 30),Z4775,(R (R Z5845 u115 115) u124 124),(R u30 Z1620 30)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4945 u78 78),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2380 126),(R (R Z4950 u78 78) u124 124),(R u1 Z18 1)⟩,⟨(R Z571 u28 28),(R u121 Z2962 121),(R Z5240 u96 96),(R Z571 u28 28)⟩,⟨(R u7 Z1132 7),Z3775,(R (R Z5612 u96 96) u115 115),(R u7 Z1132 7)⟩,⟨Z1720,(R Z4794 u115 115),(R (R (R Z5855 u114 114) u115 115) u124 124),Z1720⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2502 u104 104) u108 108),(R (R Z4983 u78 78) u96 96),(R u7 (R u1 Z207 1) 7)⟩,⟨Z764,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5301 u114 114) u124 124),Z764⟩,⟨(R u57 Z1250 57),Z3830,(R (R Z5633 u96 96) u115 115),(R u57 Z1250 57)⟩,⟨(R u7 Z1986 7),(R Z4863 u115 115),(R (R Z6802 u68 68) u108 108),(R u7 Z1986 7)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2741 u54 54) u61 61),(R (R Z5018 u78 78) u120 120),(R u65 Z418 65)⟩,⟨(R Z885 u20 20),Z3351,(R Z5377 u115 115),(R Z885 u20 20)⟩,⟨(R Z1337 u94 94),Z3883,(R (R (R Z5651 u96 96) u120 120) u127 127),(R Z1337 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z4889 u114 114) u115 115),(R (R Z7449 u28 28) u108 108),(R u121 Z2123 121)⟩⟩,⟨⟨Z486,Z2836,(R (R (R Z5044 u78 78) u114 114) u120 120),Z486⟩,⟨(R Z1044 u29 29),Z3524,Z5477,(R Z1044 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z4738 u78 78) u96 96),(R (R Z5786 u120 120) u124 124),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2243,(R (R Z4932 u78 78) u115 115),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z2391 126),(R Z4956 u78 78),(R u65 Z32 65)⟩,⟨(R u30 Z655 30),(R u126 (R u121 Z2998 121) 126),(R (R Z5244 u96 96) u120 120),(R u30 Z655 30)⟩,⟨(R u71 Z1163 71),Z3782,(R (R Z5616 u96 96) u127 127),(R u71 Z1163 71)⟩,⟨Z1871,(R Z4829 u96 96),(R (R (R Z5861 u114 114) u120 120) u127 127),Z1871⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z2512 57),(R (R Z4987 u78 78) u96 96),(R u71 Z320 71)⟩,⟨Z771,(R u126 Z3202 126),(R Z5341 u96 96),Z771⟩,⟨(R u121 Z1270 121),Z3858,(R (R (R Z5638 u96 96) u114 114) u115 115),(R u121 Z1270 121)⟩,⟨Z2050,(R Z4867 u127 127),(R Z6913 u108 108),Z2050⟩⟩,⟨⟨Z440,(R Z2770 u125 125),(R (R Z5023 u78 78) u114 114),Z440⟩,⟨(R u84 Z901 84),Z3382,(R Z5432 u96 96),(R u84 Z901 84)⟩,⟨(R Z1364 u28 28),(R (R Z4099 u78 78) u114 114),Z5754,(R Z1364 u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z4898 u120 120),(R Z7727 u108 108),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨Z514,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z5050 u78 78) u115 115) u127 127),Z514⟩,⟨(R Z1072 u69 69),Z3564,(R (R Z5502 u115 115) u127 127),(R Z1072 u69 69)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z4745 u78 78) u114 114),(R Z5807 u115 115),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2249,(R (R Z4936 u78 78) u127 127),Z2249,Z2249⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2407,(R (R Z4961 u78 78) u115 115),(R u1 Z45 1)⟩,⟨(R u71 Z739 71),(R u57 Z3022 57),Z5270,(R u71 Z739 71)⟩,⟨Z1182,Z3803,(R Z5621 u96 96),Z1182⟩,⟨Z1905,(R Z4834 u96 96),(R (R (R Z5868 u115 115) u124 124) u127 127),Z1905⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2551 121),(R Z5003 u78 78),(R u71 Z332 71)⟩,⟨Z777,(R (R Z3233 u61 61) u64 64),(R Z5345 u96 96),Z777⟩,⟨(R u121 Z1277 121),Z3862,(R (R (R Z5642 u96 96) u114 114) u127 127),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z4873 u120 120),(R Z7198 u108 108),(R u57 Z2095 57)⟩⟩,⟨⟨Z458,Z2825,(R (R Z5028 u78 78) u127 127),Z458⟩,⟨Z935,Z3422,(R (R Z5437 u96 96) u114 114),Z935⟩,⟨(R u84 Z1434 84),(R (R Z4449 u96 96) u115 115),(R Z5758 u120 120),(R u84 Z1434 84)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z4922 u78 78),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩⟩,⟨⟨Z546,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z5055 u78 78) u120 120) u127 127),Z546⟩,⟨(R u30 Z1081 30),Z3713,(R (R Z5602 u96 96) u114 114),(R u30 Z1081 30)⟩,⟨Z1572,(R (R Z4750 u78 78) u127 127),(R (R Z5816 u124 124) u127 127),Z1572⟩,⟨Z2258,(R Z4942 u78 78),Z2258,Z2258⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2429,(R (R Z4965 u78 78) u127 127),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z748 71),(R u57 Z3033 57),Z5278,(R u71 Z748 71)⟩,⟨(R Z1203 u20 20),Z3826,(R (R Z5626 u96 96) u114 114),(R Z1203 u20 20)⟩,⟨Z1925,Z4849,(R (R Z6727 u68 68) u108 108),Z1925⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5014 u78 78),(R u7 Z341 7)⟩,⟨(R u1 Z817 1),Z3321,(R (R Z5349 u96 96) u120 120),(R u1 Z817 1)⟩,⟨(R u30 Z1305 30),Z3875,(R (R (R Z5646 u96 96) u115 115) u127 127),(R u30 Z1305 30)⟩,⟨(R u121 Z2115 121),(R Z4884 u115 115),(R (R Z7253 u28 28) u108 108),(R u121 Z2115 121)⟩⟩,⟨⟨Z476,Z2829,(R (R Z5037 u78 78) u115 115),Z476⟩,⟨(R u116 (R u84 Z1005 84) 116),Z3500,(R (R Z5441 u96 96) u124 124),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z4575,(R Z5775 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2210 u35 35),(R Z4928 u78 78),(R Z2210 u35 35),(R Z2210 u35 35)⟩⟩,⟨⟨Z557,(R u57 Z2946 57),(R Z5236 u96 96),Z557⟩,⟨(R Z1123 u94 94),Z3756,(R (R Z5607 u96 96) u127 127),(R Z1123 u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z4777,(R (R Z5850 u120 120) u124 124),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2325,(R (R Z4946 u78 78) u114 114),Z2325,Z2325⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11494 ok11494)
