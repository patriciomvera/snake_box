import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s32656 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046790270) (lf 1071978764487606342) (lf 155653)) (node (lf 129205167038635) (lf 7822338320538517733428) (lf 129205167038635) (lf 129205167038635)) (node (lf 186922681647124) (lf 1130507970141470742) (lf 186922681647124) (lf 186922681647124)) (node (lf 25770836088) (lf 6272586620770541846548) (lf 25770836088) (lf 25770836088))) (node (node (lf 1207006484530167821) (lf 1116987273641295896) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1387137825643986964) (lf 1053967664244621366) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967070927) (lf 5903588682303826657288) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 855766399552307222) (lf 3424567) (lf 3424567))) (node (node (lf 1252047977019793426) (lf 1117018059967332376) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 17047216314) (lf 125358956118106) (lf 17047216314) (lf 17047216314)) (node (lf 13282196222757368004680) (lf 7010510420318724866056) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424615) (lf 7231952429390097743908) (lf 3424615) (lf 3424615))) (node (node (lf 10805805200) (lf 1144008871808253996) (lf 10805805200) (lf 10805805200)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 5682272791614206427148) (lf 2056419) (lf 2056419)) (node (lf 10470121500) (lf 909820590197129258) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1335435) (lf 963882479772155980) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 9371909858729212428340) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104422856248573974) (lf 134701180829732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260681) (lf 7010501419716539875348) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 119852807667736) (lf 1695883) (lf 1695883)) (node (lf 31339772796967) (lf 136351925076026) (lf 31339772796967) (lf 31339772796967)) (node (lf 7181492323) (lf 7010429355525432049672) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 720660607472500762) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 9150395794262824747036) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 7896125307828606435400) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224444023324234301610) (lf 792708305905909768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359091) (lf 90166933454884) (lf 3359091) (lf 3359091))) (node (node (lf 10773132750418740527108) (lf 9371846803936382615596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 9371972927815693402198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800679) (lf 7453205258689818394636) (lf 8523800679) (lf 8523800679)) (node (lf 900818890580885556) (lf 855785088968278072) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 4630814725) (lf 1117012563684425818) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 1053944574500094006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136353804878024) (lf 1130500274902138922) (lf 136353804878024) (lf 136353804878024)) (node (lf 3277079) (lf 855765300040679444) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 16643981336) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 9150639005135377612858) (lf 16711622837) (lf 16711622837)) (node (lf 13134550210374361710628) (lf 675614716265152520) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260753) (lf 6789149504627947126816) (lf 3260753) (lf 3260753))) (node (node (lf 18143888236557) (lf 139648446742556) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 8634103157169387765832) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943847) (lf 7453367386077380771848) (lf 16040943847) (lf 16040943847)) (node (lf 3416479) (lf 855775193363628070) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436549) (lf 9371927868729675431980) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062970472097464460) (lf 9150639029324633423974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130745) (lf 7010555458514021908492) (lf 16712130745) (lf 16712130745)) (node (lf 112159514787894) (lf 909828286778523704) (lf 112159514787894) (lf 112159514787894)))) (node (node (node (lf 1188989885655097348) (lf 954848888546885656) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1466419) (lf 1053952271081603126) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 138001058168888) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 720658410730946582) (lf 3195173) (lf 3195173))) (node (node (lf 83418980840614172431630340) (lf 1144026463994478616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 128656551526476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 87967910117408) (lf 3490139) (lf 3490139))) (node (node (lf 103914654638221) (lf 9150611967044938924060) (lf 103914654638221) (lf 103914654638221)) (node (lf 1468229559387750471) (lf 9150566957436944203852) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1933488) (lf 5534689831825006821388) (lf 1933488) (lf 1933488)) (node (lf 112159514787864) (lf 6789194546121779052586) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 11879620745) (lf 9150422829054728552500) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 1130484879725854732) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 909804095509413900) (lf 2089087) (lf 2089087)) (node (lf 13691347020) (lf 1071961172301643838) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 548899) (lf 981894678989979720) (lf 548899) (lf 548899)) (node (lf 1053944578930204810) (lf 9150503893848021368884) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916741) (lf 1130494776270176282) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 693635711844433940) (lf 3260675) (lf 3260675))) (node (node (lf 112710479126669) (lf 918833285130780696) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996995733) (lf 1144040757645852726) (lf 103915996995733) (lf 103915996995733)) (node (lf 17114587343) (lf 6493884492663606050824) (lf 17114587343) (lf 17114587343)) (node (lf 3440955) (lf 882787995705966614) (lf 3440955) (lf 3440955))) (node (node (lf 14362534022) (lf 1144040757645852696) (lf 14362534022) (lf 14362534022)) (node (lf 4765294659) (lf 139652607492186) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 747672310303211528) (lf 1925227) (lf 1925227)) (node (lf 3178857) (lf 8781478931584518651940) (lf 3178857) (lf 3178857))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 1486246157188948034) (lf 9150611997831264501844) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1859763) (lf 7231799293808627335180) (lf 1859763) (lf 1859763)) (node (lf 1035913685531148316) (lf 7453313364872084783152) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1597603) (lf 1035940073541779532) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 9371927873127721943092) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967038103) (lf 1130496976098770982) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 6789149498030877360148) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 139646432886808) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 7896107285733515526202) (lf 31339772698647) (lf 31339772698647)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 7453232287984164061210) (lf 3490121) (lf 3490121))) (node (node (lf 1270064576834265106) (lf 1116978477548355612) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 97926090784102505085681668) (lf 9150503904843137646664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726093) (lf 828737102924939272) (lf 15906726093) (lf 15906726093)) (node (lf 3506547) (lf 765703203097755686) (lf 3506547) (lf 3506547))) (node (node (lf 15369281699) (lf 7896161321232462676012) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 9372062999808240975958) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7231862344203410636812) (lf 7986798647) (lf 7986798647)) (node (lf 981883683873701940) (lf 855785091249979448) (lf 981883683873701940) (lf 981883683873701940)))) (node (node (node (lf 13221568645) (lf 1117018061242564708) (lf 13221568645) (lf 13221568645)) (node (lf 909361) (lf 14227767350) (lf 909361) (lf 909361)) (node (lf 1558297154224275482) (lf 1103492970789290026) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 8191237155624174780436) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 963880277192015896) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 117661166649416) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307497435301) (lf 6051225685288554807304) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 7010591498306157215776) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305635340) (lf 9150485866255372320796) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289221) (lf 9371981927318366765128) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911055) (lf 909801896486158344) (lf 16040911055) (lf 16040911055)) (node (lf 3277185) (lf 882796791127900198) (lf 3277185) (lf 3277185))) (node (node (lf 56628540137507) (lf 8634112148975479734316) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 7231952416195958210572) (lf 2056411) (lf 2056411)) (node (lf 139647037456438) (lf 999900279326097464) (lf 139647037456438) (lf 139647037456438)))) (node (node (node (lf 13490004101) (lf 1035913683047514136) (lf 13490004101) (lf 13490004101)) (node (lf 12550840499) (lf 1117004865827602486) (lf 12550840499) (lf 12550840499)) (node (lf 1810637) (lf 138001460625470) (lf 1810637) (lf 1810637)) (node (lf 3162411) (lf 747680006213517334) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626117) (lf 1035944469373550616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685107373) (lf 119860995244116) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 720650714149552136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277151) (lf 7010510435711887654948) (lf 3277151) (lf 3277151))) (node (node (lf 6936696433977169445004) (lf 9150638988642703196188) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 9150611993433217990732) (lf 57729259987013) (lf 57729259987013)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091)) (node (lf 119855827861528) (lf 828755794622611498) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 101166882275492) (lf 117659824472116) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698586323) (lf 1130507969470382092) (lf 14698586323) (lf 14698586323)) (node (lf 8523604031) (lf 76972793921548) (lf 8523604031) (lf 8523604031)) (node (lf 14362435670) (lf 107759119417412) (lf 14362435670) (lf 14362435670))))) (node (node (node (node (lf 1204357) (lf 1035937874786959432) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8412670159695316156468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 1130514567479771162) (lf 14295802005) (lf 14295802005)) (node (lf 3416479) (lf 6789122476433113088020) (lf 3416479) (lf 3416479))) (node (node (lf 6346382602072256233604) (lf 1053941275965161496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 109963645616186) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 7453115184498247565320) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 82470351978518) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 6494019600652427411464) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 8781505953182282924068) (lf 3359083) (lf 3359083))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 9150639019429028773972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 675616916899020812) (lf 2007269) (lf 2007269)) (node (lf 11543863340) (lf 855780693203468336) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1409359877) (lf 1035944471856726100) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 9150620987438333214772) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711868629) (lf 134701315047462) (lf 16711868629) (lf 16711868629)) (node (lf 3178773) (lf 6789194534027151147028) (lf 3178773) (lf 3178773))) (node (node (lf 11879587985) (lf 13422362648) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 8633977048683239768122) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15772442819) (lf 6124994647185017716744) (lf 15772442819) (lf 15772442819)) (node (lf 3375437) (lf 828746999200677914) (lf 3375437) (lf 3375437))) (node (node (lf 120409073868947) (lf 112160655638556) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 8412670170690432434248) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941677) (lf 7231979435594699227144) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 7231952430489609371686) (lf 3408249) (lf 3408249))) (node (node (lf 11611185285) (lf 8043744281021662281772) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 9150639022727563657306) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130775) (lf 738667311682322444) (lf 16712130775) (lf 16712130775)) (node (lf 1035926879670681652) (lf 882806687403638840) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 11074183301) (lf 11074183301)) (node (lf 516135) (lf 15435874358) (lf 516135) (lf 516135)) (node (lf 122610245066955) (lf 134701583761450) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 81370840350740) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 1053952271081603096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 128656283091016) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003074083391570215076) (lf 7231817306008113594376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 7231979448788838760480) (lf 3359063) (lf 3359063))) (node (node (lf 88521223397517) (lf 8486457122796149047324) (lf 88521223397517) (lf 88521223397517)) (node (lf 7822338331541218279556) (lf 8486457149184428113996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773485263) (lf 1071931485487415304) (lf 140203773485263) (lf 140203773485263)) (node (lf 94567328481304) (lf 909818389160575014) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 126455045701766) (lf 918833285130797108) (lf 126455045701766) (lf 126455045701766)) (node (lf 184723389907016) (lf 134699301781512) (lf 184723389907016) (lf 184723389907016)) (node (lf 2056381) (lf 828739304229896204) (lf 2056381) (lf 2056381)) (node (lf 954865384912748602) (lf 8191237178713918963774) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 1269899) (lf 11543085080) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 1053958868151468086) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 134703328313412) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 7453313350578433622038) (lf 3375413) (lf 3375413))) (node (node (lf 810733704834072708) (lf 981902372551442456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992669) (lf 136353669906516) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 738665110377365512) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 765702101304426532) (lf 3375461) (lf 3375461))) (node (node (lf 8117414155484147122316) (lf 7527082324569524437036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 9150639015030982262860) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669)) (node (lf 126453166161944) (lf 7453340383171314171946) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 101166882259080) (lf 128654940913716) (lf 101166882259080) (lf 101166882259080)) (node (lf 14430134467) (lf 1130496974890811412) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388927) (lf 6124994653782087483412) (lf 140204310388927) (lf 140204310388927)) (node (lf 15301959780) (lf 107759119499332) (lf 15301959780) (lf 15301959780))))) (node (node (node (node (lf 1204359) (lf 1117002668079775816) (lf 1204359) (lf 1204359)) (node (lf 1351106279510458404) (lf 9371900851529957670964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641372183) (lf 1130507970812559392) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 720657309608706068) (lf 3383707) (lf 3383707))) (node (node (lf 7527046286980775231620) (lf 109955995058200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 82470352060438) (lf 3227973) (lf 3227973))) (node (node (lf 31338296188949) (lf 7822230220953321111580) (lf 31338296188949) (lf 31338296188949)) (node (lf 1613893) (lf 136355146301546) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 7453250292487068925960) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506539) (lf 882795693897973796) (lf 3506539) (lf 3506539))) (node (node (lf 15235113123) (lf 139649520484396) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 7453178237092054122508) (lf 8523817079) (lf 8523817079)) (node (lf 1116987274916986924) (lf 96762392526896) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 2483134469) (lf 1035945571368353878) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 12482723894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745097) (lf 137999850012710) (lf 1745097) (lf 1745097)) (node (lf 3326229) (lf 828743700665794580) (lf 3326229) (lf 3326229))) (node (node (lf 1812111379) (lf 14630469656) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 9150539925943575281722) (lf 31339772813337) (lf 31339772813337)) (node (lf 57731139264581) (lf 7010438362724686807048) (lf 57731139264581) (lf 57731139264581)) (node (lf 3539277) (lf 882790196339834906) (lf 3539277) (lf 3539277))) (node (node (lf 8043618171440365453450) (lf 125354795368476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182403) (lf 8412679177889687191624) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 8191210127429340741640) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 8191183122324250886182) (lf 3506553) (lf 3506553))) (node (node (lf 15369281669) (lf 9371909854331165917228) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144050661371723990) (lf 765688907164893196) (lf 1144050661371723990) (lf 1144050661371723990)) (node (lf 1116991672963498036) (lf 101160439038008) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1237127) (lf 1144050653854679160) (lf 1237127) (lf 1237127)) (node (lf 11879686289) (lf 918844280247222326) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029609626) (lf 134702523007032) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 999880488116797460) (lf 3211553) (lf 3211553))) (node (node (lf 46732801155093) (lf 981896874993221656) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 117661435084876) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616135) (lf 693629116385280008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 882793493264105504) (lf 3359067) (lf 3359067))) (node (node (lf 103914386186381) (lf 8043744272225569259548) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670172896167501956) (lf 8043744298613848326220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1949932) (lf 999873890375827464) (lf 1949932) (lf 1949932)) (node (lf 1138712) (lf 8191264187117543702566) (lf 1138712) (lf 1138712))) (node (node (lf 12416589991) (lf 1053941275965177908) (lf 12416589991) (lf 12416589991)) (node (lf 1728595) (lf 1130525561388253192) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 882782497476739084) (lf 1941725) (lf 1941725)) (node (lf 1116994971498381370) (lf 104460584534078) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 42334217805837) (lf 981879282806915096) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 1117010363385823286) (lf 31339638464533) (lf 31339638464533)) (node (lf 192422991355994) (lf 138003608223824) (lf 192422991355994) (lf 192422991355994)) (node (lf 3506485) (lf 855766397270605846) (lf 3506485) (lf 3506485))) (node (node (lf 7822230220957683957892) (lf 1117010363385823256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823216705591) (lf 126458199326806) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 738665112659066888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 792723699068698660) (lf 3506533) (lf 3506533))) (node (node (lf 158331889221656) (lf 837764092583657516) (lf 158331889221656) (lf 158331889221656)) (node (lf 57729796874249) (lf 8634040113371674230868) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 666609716033650700) (lf 2056439) (lf 2056439)) (node (lf 139647037456408) (lf 909820588183830570) (lf 139647037456408) (lf 139647037456408))) (node (node (lf 58827831877675) (lf 7822320306140008218676) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 1130488178931875862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1148555360443678910) (lf 675621312663830548) (lf 1148555360443678910) (lf 1148555360443678910)) (node (lf 15704612970) (lf 1071967769371164742) (lf 15704612970) (lf 15704612970)))))) (node (node (node (node (node (lf 548869) (lf 918844284206678088) (lf 111057654382666) (lf 548869)) (node (lf 129205167022243) (lf 7896125296833490157620) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531270608053633044) (lf 1130514567211335702) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 7010456383720266088468) (lf 3162371) (lf 3162371))) (node (node (lf 86321394720901) (lf 1144008871808172056) (lf 86321394720901) (lf 86321394720901)) (node (lf 1387139475112755220) (lf 1117018059967332406) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 17114587355) (lf 6051162634893771505672) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 8781505945485701529622) (lf 3522871) (lf 3522871))) (node (node (lf 1252047979033059346) (lf 1144039658134208536) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 2080959) (lf 126458467762266) (lf 2080959) (lf 2080959)) (node (lf 1621361843598311524) (lf 7231871349203642138632) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457383) (lf 828752496087728164) (lf 3457383) (lf 3457383))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 9371927890719907987540) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 5903633720499123699724) (lf 2056403) (lf 2056403)) (node (lf 918820095219302428) (lf 8781559999676346351658) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1597579) (lf 981896878281670732) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 8486484157588052852788) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038163) (lf 1103503965503078436) (lf 14967038163) (lf 14967038163)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 1695879) (lf 125351036895256) (lf 1695879) (lf 1695879)) (node (lf 31339772796951) (lf 139650460008506) (lf 31339772796951) (lf 31339772796951)) (node (lf 15504023779) (lf 666607516339306504) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7453205266386399789082) (lf 3260743) (lf 3260743))) (node (node (lf 50031738707987) (lf 9371756723147742019612) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 8043699260418551283784) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224435015574619766954) (lf 792708308187611144) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391859) (lf 999889284209819684) (lf 3391859) (lf 3391859))) (node (node (lf 10773348923200854310916) (lf 7822338316140471222316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 8634112172065223917654) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 8191075021639542636556) (lf 8523800663) (lf 8523800663)) (node (lf 918833289358835764) (lf 7453340390867895566392) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 9463472261) (lf 1144034161448697946) (lf 9463472261) (lf 9463472261)) (node (lf 401451) (lf 1144016568389681206) (lf 401451) (lf 401451)) (node (lf 1794139) (lf 1130507971483648042) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 882786895523250196) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 17046683672) (lf 12013707411) (lf 12013707411)) (node (lf 16644513972) (lf 9372062984415078187066) (lf 16644513972) (lf 16644513972)) (node (lf 1603336999258325028) (lf 675614717875765256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 747685503771656224) (lf 3342673) (lf 3342673))) (node (node (lf 15944730714125) (lf 7822320292945868685340) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 9150611991234194735176) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114718443) (lf 882780299124572168) (lf 17114718443) (lf 17114718443)) (node (lf 3359103) (lf 7453340380972290916390) (lf 3359103) (lf 3359103))) (node (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 9372063010803357253738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437688) (lf 792710504929165324) (lf 136905708437688) (lf 136905708437688)) (node (lf 126452897726518) (lf 8781560007372927746104) (lf 126452897726518) (lf 126452897726518)))) (node (node (node (lf 145140366778372) (lf 963856087935844376) (lf 145140366778372) (lf 145140366778372)) (node (lf 3691421747) (lf 954875276826345526) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 1130511271360757822) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 6789140491931134230550) (lf 3227941) (lf 3227941))) (node (node (lf 99516339626131) (lf 963886874261880856) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224218816401005428890) (lf 136353133035596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 720650711867850760) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162463) (lf 909815092638990368) (lf 3162463) (lf 3162463))) (node (node (lf 121506840682637) (lf 9371972895929856196636) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468229559387742274) (lf 9371927886321861476428) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947)) (node (lf 116557292929048) (lf 792726997603581994) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 12416491657) (lf 109963242962996) (lf 12416491657) (lf 12416491657)) (node (lf 5839151171) (lf 1130485979237498892) (lf 5839151171) (lf 5839151171)) (node (lf 8523800639) (lf 76971183226892) (lf 8523800639) (lf 8523800639)) (node (lf 14228185172) (lf 909834881834991684) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 1161964990027153412) (lf 981894679258415176) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8633913990596238000266) (lf 9371864822732938641460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916693) (lf 1130496975293464602) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 8781343814799604269076) (lf 3293443) (lf 3293443))) (node (node (lf 112711552868493) (lf 963869282075574296) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 1117021358502264886) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612375) (lf 7010393326728413020168) (lf 140202699612375) (lf 140202699612375)) (node (lf 3473723) (lf 882787997316579350) (lf 3473723) (lf 3473723))) (node (node (lf 18143619768341) (lf 1117021358502264856) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459)) (node (lf 3228009) (lf 7231979450987862016036) (lf 3228009) (lf 3228009))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 9371972926716181774420) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 675616914617319436) (lf 1728691) (lf 1728691)) (node (lf 1116978478823964700) (lf 828759093828583472) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 7158066364012550996100) (lf 1117004867103031372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 8634103146174271488052) (lf 103915460059277) (lf 103915460059277)) (node (lf 135804653068439) (lf 1103483074916057126) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 7010510426915794632724) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 12482723864) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 8043681238323460374586) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772475619) (lf 666607518621007880) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 765696603746287642) (lf 3162443) (lf 3162443))) (node (node (lf 102814874558611) (lf 1144000075715231772) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726061) (lf 828737103596027912) (lf 15906726061) (lf 15906726061)) (node (lf 3539315) (lf 6789194543922755797030) (lf 3539315) (lf 3539315))) (node (node (lf 125905692565667) (lf 8634031084182186917932) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8634103167064992415834) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 738667309400621068) (lf 7986667575) (lf 7986667575)) (node (lf 981883684142137396) (lf 8781505964177399201848) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 10000375941) (lf 1144039659006836836) (lf 10000375941) (lf 10000375941)) (node (lf 352295) (lf 14362001462) (lf 352295) (lf 352295)) (node (lf 1558297154224209946) (lf 1130514568553513002) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 882786897804951572) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 981894675969933336) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 119860189937736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099008066820260036) (lf 6125012661583527231496) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 828750297064472608) (lf 3473749) (lf 3473749))) (node (node (lf 1279038238836817932) (lf 9150503880653881835548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 9150639012831959007304) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718415) (lf 74772159971336) (lf 17114718415) (lf 17114718415)) (node (lf 85770966892568) (lf 7453367402570055188518) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 6912663591) (lf 9371981911925203976236) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 1103483072902791176) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 828739301948194828) (lf 2056379) (lf 2056379)) (node (lf 12483354682) (lf 1071957873766760504) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 13490069641) (lf 1053928081825431576) (lf 13490069641) (lf 13490069641)) (node (lf 12148170915) (lf 1144026463994478646) (lf 12148170915) (lf 12148170915)) (node (lf 1810589) (lf 1130525565012131902) (lf 1810589) (lf 1810589)) (node (lf 3375405) (lf 7453232285785140805654) (lf 3375405) (lf 3375405))) (node (node (lf 117108525670533) (lf 1053958868151468056) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 125358553464916) (lf 12685107357) (lf 12685107357)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 9371999917527620468764) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 9371972922318135263308) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059)) (node (lf 119856096296984) (lf 7453313361573549899818) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 96768164659336) (lf 119858847760436) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 999876090070286348) (lf 69826438225983) (lf 69826438225983)) (node (lf 14630838362) (lf 909834882237677636) (lf 14630838362) (lf 14630838362))))) (node (node (node (node (lf 1335429) (lf 1053952273028038728) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 137999044706330) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 7010483405318030360596) (lf 3449251) (lf 3449251))) (node (node (lf 7526974222789667537028) (lf 1116991671687872536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996881045) (lf 112162668904506) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826977) (lf 630578719991365640) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 909809593470238742) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 9371720694350722990108) (lf 31338296188951) (lf 31338296188951)) (node (lf 14161633475) (lf 128658296356966) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 7010528434717234380808) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 882795691616272420) (lf 3391851) (lf 3391851))) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 9371999948313946046548) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253)) (node (lf 963864887586111532) (lf 882802288686039088) (lf 963864887586111532) (lf 963864887586111532)))) (node (node (node (lf 2483101701) (lf 1053958870097805396) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 9150639001836842729524) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761481) (lf 137999849930790) (lf 1761481) (lf 1761481)) (node (lf 3195157) (lf 7010591491709087449108) (lf 3195157) (lf 3195157))) (node (node (lf 792721505079361672) (lf 13690830872) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 93696104730989123407855638) (lf 9150485882748046737466) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15772442787) (lf 6272568599774962565128) (lf 15772442787) (lf 15772442787)) (node (lf 3440973) (lf 828747000811290650) (lf 3440973) (lf 3440973))) (node (node (lf 837755303000948874) (lf 116558702215196) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907571876035) (lf 8486457146985404858440) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 855758700689211400) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 828753595599355942) (lf 3424633) (lf 3424633))) (node (node (lf 15369347237) (lf 8412679162496524402732) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 9372063002007264231514) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 6789149493632830849036) (lf 17114783975) (lf 17114783975)) (node (lf 1053941277911760948) (lf 882806689014251576) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 13221666949) (lf 1144040758518464614) (lf 13221666949) (lf 13221666949)) (node (lf 909351) (lf 15704342582) (lf 909351) (lf 909351)) (node (lf 122610245001371) (lf 138000118644778) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 909808493958610964) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 1117002666804314136) (lf 1220629) (lf 1220629)) (node (lf 105016045559963) (lf 136352864600136) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099008066820014244) (lf 693629114103578632) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408215) (lf 855771895499833376) (lf 3408215) (lf 3408215))) (node (node (lf 103914654638235) (lf 8634031075386093895708) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412634141899923931268) (lf 8634031101774372962380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773452495) (lf 909801896888844296) (lf 140203773452495) (lf 140203773452495)) (node (lf 98965375057944) (lf 91264834388006) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 11879637157) (lf 954862082686631988) (lf 11879637157) (lf 11879637157)) (node (lf 22549241932) (lf 137997836664840) (lf 22549241932) (lf 22549241932)) (node (lf 2007277) (lf 7231979437793722482700) (lf 2007277) (lf 2007277)) (node (lf 981886982677020730) (lf 882809987549134910) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 1400971) (lf 900814488306286616) (lf 1400971) (lf 1400971)) (node (lf 837768498751226002) (lf 1117009263874179126) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826911) (lf 16442327110) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 828744800177422358) (lf 3391797) (lf 3391797))) (node (node (lf 954848892909928580) (lf 1026938369496236056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 851282596235411612) (lf 139652204838996) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 130857387704486) (lf 7453223270889304653832) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391845) (lf 7453250307880231714852) (lf 3391845) (lf 3391845))) (node (node (lf 8117414157133615890572) (lf 7822230229749414133804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874309) (lf 9371999943915899535436) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267)) (node (lf 128652189450264) (lf 855777394668585002) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1103483073708097556) (lf 14430134419) (lf 14430134419)) (node (lf 140204310257855) (lf 6789077440436839301140) (lf 140204310257855) (lf 140204310257855)) (node (lf 15436144742) (lf 999906876395864132) (lf 15436144742) (lf 15436144742))))) (node (node (node (node (lf 1335431) (lf 1144024265575612488) (lf 1335431) (lf 1335431)) (node (lf 1351104630041640972) (lf 8043744285419708792884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104422856248672326) (lf 1103473179177041956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 720657311219318804) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 112155286749208) (lf 1187979) (lf 1187979)) (node (lf 9002857884217955877012) (lf 125356808634426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 999881587628425238) (lf 3342661) (lf 3342661))) (node (node (lf 31337759285257) (lf 8043591149838238384156) (lf 31337759285257) (lf 31337759285257)) (node (lf 55530236715075) (lf 139653681234026) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411765419) (lf 8191120055436793167880) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 8781532974780047196196) (lf 3539307) (lf 3539307))) (node (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 9371927891819419615318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 6272613637970259607564) (lf 8121147495) (lf 8121147495)) (node (lf 1144008872681259052) (lf 96764003139632) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 4630618117) (lf 1117010364661170262) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 918836583665713206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040021) (lf 1130525563401519142) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 828743702276407316) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 15301640216) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136309) (lf 9150566947541339553850) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731139018789) (lf 7231799291609604079624) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 84667764621338) (lf 3178833) (lf 3178833))) (node (node (lf 981886983751221386) (lf 126454307012636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747322053) (lf 8412697192288196706376) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438324327) (lf 855758702970912776) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 828753597881057318) (lf 3539321) (lf 3539321))) (node (node (lf 99517413499013) (lf 8486484153190006341676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464516) (lf 9150639028225121796196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929)) (node (lf 1144013270459334708) (lf 101162049650744) (lf 1144013270459334708) (lf 1144013270459334708)))) (node (node (node (lf 1368199) (lf 10469212184) (lf 1368199) (lf 1368199)) (node (lf 1450157) (lf 954873077803057206) (lf 1450157) (lf 1450157)) (node (lf 9224362949183415074970) (lf 1103492971728814136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 6789122477532624715798) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 1026932871938015256) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 119860458373196) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029942616103) (lf 6125039683181291503624) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 909815090625691680) (lf 3391835) (lf 3391835))) (node (node (lf 88521223348365) (lf 9150548916650155622428) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 8486466156383682871372) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973843120) (lf 74773770665992) (lf 15973843120) (lf 15973843120)) (node (lf 109960223064088) (lf 909818391173873702) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 11879637129) (lf 1116991671687888948) (lf 11879637129) (lf 11879637129)) (node (lf 5839167571) (lf 134699302060040) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 882782498147827724) (lf 1941693) (lf 1941693)) (node (lf 13422878792) (lf 909831585313407038) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1206988891270258692) (lf 1026915279751708696) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1387139475112869924) (lf 1144031961552699446) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 192422991355990) (lf 134706147213416) (lf 192422991355990) (lf 192422991355990)) (node (lf 3522869) (lf 7453340372176197894166) (lf 3522869) (lf 3522869))) (node (node (lf 954862087519248516) (lf 1035947767908483096) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523341883) (lf 128657222615126) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498697) (lf 8781388844198808289288) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539301) (lf 7453277329477995986980) (lf 3539301) (lf 3539301))) (node (node (lf 19327623196) (lf 11543167020) (lf 19327623196) (lf 19327623196)) (node (lf 12101532526851584983048) (lf 9150548947436481200212) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651)) (node (lf 774704907143184412) (lf 93463857643562) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 7181131819) (lf 8486403092794760036404) (lf 7181131819) (lf 7181131819)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 1148555360443547838) (lf 675621313334919188) (lf 1148555360443547838) (lf 1148555360443547838)) (node (lf 16644104312) (lf 122052099571782) (lf 16644104312) (lf 16644104312)))))) (node (node (node (node (node (lf 286739) (lf 918844284475113544) (lf 999910174930747466) (lf 286739)) (node (lf 837764100167843978) (lf 8043699249423435006004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1531270608053633044) (lf 137998776270870) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 693635711173345300) (lf 3195139) (lf 3195139))) (node (node (lf 112709673787525) (lf 12080021528) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 1144039658134208566) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038159) (lf 6124949611188743929864) (lf 14967038159) (lf 14967038159)) (node (lf 3359035) (lf 882787995034877974) (lf 3359035) (lf 3359035))) (node (node (lf 10134634630) (lf 1053968763756265496) (lf 10134634630) (lf 10134634630)) (node (lf 17047216314) (lf 128657491050586) (lf 17047216314) (lf 17047216314)) (node (lf 1621353597059760200) (lf 747672309632122888) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506535) (lf 828752496758816804) (lf 3506535) (lf 3506535))) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8486529211176512684116) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 6124994649384040972300) (lf 2056371) (lf 2056371)) (node (lf 954848892238331932) (lf 7010591507102250238000) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1335443) (lf 1026932874287022156) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 8634058110177997701172) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134423) (lf 1130525563267301412) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 738671707447132180) (lf 3326217) (lf 3326217))) (node (node (lf 113259362467974) (lf 126450682740760) (lf 113259362467974) (lf 113259362467974)) (node (lf 34638441930791) (lf 7527172404258653405242) (lf 34638441930791) (lf 34638441930791)) (node (lf 15772459235) (lf 7453151213295266594824) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 6789149501329412243482) (lf 3293511) (lf 3293511))) (node (node (lf 1270046982634954770) (lf 10469425180) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 55531042086981) (lf 8486421118188385828936) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941739) (lf 7010591485112017682440) (lf 1941739) (lf 1941739)) (node (lf 3424627) (lf 6789167522324991524902) (lf 3424627) (lf 3424627))) (node (node (lf 10773348927598900822020) (lf 9150503889449974857772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 9371981935014948159574) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 6789140486433576091660) (lf 8523800631) (lf 8523800631)) (node (lf 954862086377865268) (lf 855785089639366712) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 10000343173) (lf 1053967666190827620) (lf 10000343173) (lf 10000343173)) (node (lf 401447) (lf 13422362678) (lf 401447) (lf 401447)) (node (lf 52232909840411) (lf 1130511270018580522) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7453367392674450538516) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 918844280247222296) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 112163608428616) (lf 1531963) (lf 1531963)) (node (lf 1603338648727093284) (lf 8781325793804024987656) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375445) (lf 7453232291282698944544) (lf 3375445) (lf 3375445))) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 9371972920119112007752) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943823) (lf 8191237149027105013768) (lf 16040943823) (lf 16040943823)) (node (lf 3383707) (lf 8191210143922015158310) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 1130485978969063432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2089211) (lf 792710507210866700) (lf 2089211) (lf 2089211)) (node (lf 126453166161974) (lf 999900278654894136) (lf 126453166161974) (lf 126453166161974)))) (node (node (node (lf 145140366901257) (lf 981870486713761816) (lf 145140366901257) (lf 145140366901257)) (node (lf 3959857203) (lf 963882476215304246) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 138001460543550) (lf 14832853149) (lf 14832853149)) (node (lf 3309861) (lf 738672809240461334) (lf 3309861) (lf 3309861))) (node (node (lf 117108525670547) (lf 981901273039798296) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 139651667968076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 7453205256490795139080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 999887085186564128) (lf 3211615) (lf 3211615))) (node (node (lf 103914386137229) (lf 9150620974244193681436) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931)) (node (lf 116557561364504) (lf 7453277332776530870314) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (node (lf 5839151123) (lf 1130488178260787212) (lf 5839151123) (lf 5839151123)) (node (lf 8523735135) (lf 76972793839628) (lf 8523735135) (lf 8523735135)) (node (lf 14228217940) (lf 107757508804676) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 7896161325630509187124) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832804037) (lf 1130507970409906202) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 95118293049477) (lf 981883680853491736) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 1144042956669141046) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612367) (lf 7231754255613330292744) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506491) (lf 909809593067552790) (lf 3506491) (lf 3506491))) (node (node (lf 13745439023113) (lf 1144042956669141016) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 128658162139236) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 747672311913824264) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309929) (lf 855774093852000292) (lf 3309929) (lf 3309929))) (node (node (lf 12013838499) (lf 117659287601196) (lf 12013838499) (lf 12013838499)) (node (lf 120410416455883) (lf 9150621005030519259220) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 7453160222693544607756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94567328563244) (lf 8781478938181588418608) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 1089541) (lf 1026937272333533268) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 9150611980239078457396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553951382) (lf 1130504672680280102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 7453232284685629177876) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 1116994970222805016) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 8412616119798322495546) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007363) (lf 5903633718300100444168) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7453250302382673575962) (lf 3195211) (lf 3195211))) (node (node (lf 120407060603027) (lf 102265050841116) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115941660810297348) (lf 7896161336625625464904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 828737105206640648) (lf 1941733) (lf 1941733)) (node (lf 3252619) (lf 7453277330577507614758) (lf 3252619) (lf 3252619))) (node (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920104516) (lf 9150612001129799385178) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114800375) (lf 7453223273088327909388) (lf 17114800375) (lf 17114800375)) (node (lf 1026919680415924276) (lf 882806686732550200) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 11074117765) (lf 1053968765702455398) (lf 11074117765) (lf 11074117765)) (node (lf 516139) (lf 14630469686) (lf 516139) (lf 516139)) (node (lf 1558295504352788506) (lf 138000118448170) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 909808493555925012) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 1026930672914726936) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 125357748158536) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820260004) (lf 6272586614173472079880) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 828750297735561248) (lf 3490133) (lf 3490133))) (node (node (lf 1279039888305586188) (lf 9371864809538799108124) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182341) (lf 9371999941716876279880) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773485287) (lf 999873890375745544) (lf 140203773485287) (lf 140203773485287)) (node (lf 85771235328024) (lf 882796791798988838) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 1324114369164140578) (lf 9372062976718496792620) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130856783569098) (lf 1130504670667014152) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056429) (lf 7453313345080875483148) (lf 2056429) (lf 2056429)) (node (lf 12483387450) (lf 882809985267433534) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 900799099506311300) (lf 1116978477548142616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 981901273039798326) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 138001460822078) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7453250300183650320406) (lf 3457325) (lf 3457325))) (node (node (lf 117110136348821) (lf 1117009263874179096) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 126458065109076) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342687) (lf 6789167521225479897124) (lf 3342687) (lf 3342687))) (node (node (lf 8117414157133615939732) (lf 9372062967922403770396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874311) (lf 9150621000632472748108) (lf 57729796874311) (lf 57729796874311)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987)) (node (lf 125353654517784) (lf 828755796904312874) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 101166211170440) (lf 125356405981236) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916691) (lf 134699570495500) (lf 14295916691) (lf 14295916691)) (node (lf 14093884494345342271550) (lf 5682272796012252938260) (lf 14093884494345342271550) (lf 14093884494345342271550)) (node (lf 14630871130) (lf 909834883848290372) (lf 14630871130) (lf 14630871130))))) (node (node (node (node (lf 1597573) (lf 1053952273296474184) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 1130525562596212762) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 720657308937617428) (lf 3514795) (lf 3514795))) (node (node (lf 7527046280383705464964) (lf 1144013269854748696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 116560715481146) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810593) (lf 630578721601978376) (lf 1810593) (lf 1810593)) (node (lf 3178821) (lf 909809595080851478) (lf 3178821) (lf 3178821))) (node (node (lf 31337759301641) (lf 98966515908636) (lf 31337759301641) (lf 31337759301641)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 130307900137643) (lf 7231889363602151653384) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441003) (lf 882795692287361060) (lf 3441003) (lf 3441003))) (node (node (lf 15235080355) (lf 128654404042796) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 9372062998708729348180) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007221) (lf 7010456379322219577356) (lf 2007221) (lf 2007221)) (node (lf 1035922481624170540) (lf 882802289357127728) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 4630585349) (lf 1117009264881107028) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 9371999930721760002100) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040023) (lf 1103492970520854566) (lf 2040023) (lf 2040023)) (node (lf 3277077) (lf 828743699994705940) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 8043699252721969889338) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8634112179769926238370) (lf 6493929528659879837704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457357) (lf 7231979445490303877146) (lf 3457357) (lf 3457357))) (node (node (lf 981870491076804746) (lf 117658213859356) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289283) (lf 8634031099575349706824) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 7453340364479616499720) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 7453313359374526644262) (lf 3449251) (lf 3449251))) (node (node (lf 12148056197) (lf 8634040091381441675308) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849485) (lf 8634112179761805312100) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783959) (lf 7453232280287582666764) (lf 17114783959) (lf 17114783959)) (node (lf 1053941278180196404) (lf 8781532985775163473976) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 13221798021) (lf 1117021359509012586) (lf 13221798021) (lf 13221798021)) (node (lf 909375) (lf 16643981366) (lf 909375) (lf 909375)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 909808495569223700) (lf 3522845) (lf 3522845))) (node (node (lf 29139004497941) (lf 954875276826345496) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 139651399532616) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 7453178234893030866952) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 855771897110446112) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 9150539909450900865052) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 9150539935839179931724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712696983758) (lf 8191264170624869285896) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 9060139032) (lf 91266445000742) (lf 9060139032) (lf 9060139032))) (node (node (lf 12416508069) (lf 963869282075590708) (lf 12416508069) (lf 12416508069)) (node (lf 22549241928) (lf 1130514566271811592) (lf 22549241928) (lf 22549241928)) (node (lf 2007261) (lf 7453340366678639755276) (lf 2007261) (lf 2007261)) (node (lf 1035930178205564986) (lf 8781532989073698357310) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1663115) (lf 954857684640038936) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 1144030862041055286) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 138003608223814) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 828744801788035094) (lf 3424565) (lf 3424565))) (node (node (lf 954862087519248530) (lf 1035945568885194776) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 119861129461846) (lf 1564735) (lf 1564735)) (node (lf 135255434215590) (lf 738665111048454152) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424613) (lf 765702103586127908) (lf 3424613) (lf 3424613))) (node (node (lf 1318945) (lf 8633886968994110799916) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 9372062994310682837068) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 666609715362562060) (lf 2007251) (lf 2007251)) (node (lf 136348502523928) (lf 7453367404769078444074) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 14698569923) (lf 1130504671472320532) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 7010438369321756573716) (lf 140203773386943) (lf 140203773386943)) (node (lf 15436177510) (lf 111056043720774) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 1597575) (lf 954875280248963148) (lf 1597575) (lf 1597575)) (node (lf 1351106279510409228) (lf 8634040095779488186420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12618104422856248672278) (lf 1103483074781839396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 8781370836397368541204) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 116553870131224) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424645268) (lf 126456320278586) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7181475939) (lf 6124985639985762959368) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 6272613645666841002010) (lf 3162439) (lf 3162439))) (node (node (lf 31338296188937) (lf 8486313007608072929308) (lf 31338296188937) (lf 31338296188937)) (node (lf 55531042021443) (lf 139654620758136) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224444023324234498250) (lf 765686710423339016) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3285391) (lf 90165322760228) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 8412616112101741101100) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 8634103164865969160278) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479)) (node (lf 12080701492) (lf 96764003221552) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 2483200005) (lf 1026940571136852058) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 981886979388424246) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711852233) (lf 1103512761730449446) (lf 16711852233) (lf 16711852233)) (node (lf 3211543) (lf 7231979442191768993812) (lf 3211543) (lf 3211543))) (node (node (lf 5570224147) (lf 15435874328) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 9371927876426256826426) (lf 66524279136281) (lf 66524279136281)) (node (lf 1603338648727339076) (lf 675614715594063880) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 84669375234074) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 128653330300956) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960551) (lf 8781505937789120135176) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 8781478932684030279718) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 8634058105779951190060) (lf 125906229502117) (lf 125906229502117)) (node (lf 990904631520952460) (lf 9371999957110039068772) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121032761) (lf 765688909446594572) (lf 8121032761) (lf 8121032761)) (node (lf 1105974) (lf 1071957873766481976) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1122313) (lf 900805692213133336) (lf 1122313) (lf 1122313)) (node (lf 11879686289) (lf 981894675969933366) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 134702523088952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089))) (node (node (lf 83417800140907063963435012) (lf 1035940071326973976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029098) (lf 125358016593996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273252903) (lf 6789122469836043321352) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 87966299504672) (lf 3440987) (lf 3440987))) (node (node (lf 103914654638229) (lf 9371909845535072895004) (lf 103914654638229) (lf 103914654638229)) (node (lf 1468220762355195970) (lf 9371909871923351961676) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15973843120) (lf 999873891047030792) (lf 15973843120) (lf 15973843120)) (node (lf 109960491499544) (lf 8781559997477323096102) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 12416508041) (lf 1144013269854765108) (lf 12416508041) (lf 12416508041)) (node (lf 6107603027) (lf 137997836943368) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 8191237151226128269324) (lf 1810621) (lf 1810621)) (node (lf 13422911560) (lf 104460584615998) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1207006483456303108) (lf 1035922479140667416) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1387139475112869908) (lf 1035947767908483126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1576329145188302934) (lf 5460866824533992112136) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3359031) (lf 855766397941694486) (lf 3359031) (lf 3359031))) (node (node (lf 47832447000599) (lf 1117012562409111576) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564858) (lf 136353804124246) (lf 1564858) (lf 1564858)) (node (lf 66527500755017) (lf 6272640657369000624136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 792723701350400036) (lf 3359079) (lf 3359079))) (node (node (lf 19327623192) (lf 900814488306368556) (lf 19327623192) (lf 19327623192)) (node (lf 13490495625) (lf 9371909876321398472788) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 666609717644263436) (lf 2023635) (lf 2023635)) (node (lf 810733704162213916) (lf 93465468256298) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 10994736881380184383522) (lf 8633977045384704884788) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734814781461) (lf 1130496975025029142) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148555359906676926) (lf 675621314945531924) (lf 1148555359906676926) (lf 1148555359906676926)) (node (lf 16644137080) (lf 6979977286) (lf 16644137080) (lf 16644137080)))))) (node (node (node (node (node (lf 548883) (lf 963880280480464968) (lf 122052770775120) (lf 548883)) (node (lf 1053936882281627786) (lf 8633995059783214399540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 186922681532436) (lf 1130525562327777302) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 95118293082253) (lf 900818886352863256) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915996995749) (lf 1117019159478976566) (lf 103915996995749) (lf 103915996995749)) (node (lf 17114587351) (lf 6272523563778688778248) (lf 17114587351) (lf 17114587351)) (node (lf 3391803) (lf 7453367393773962166294) (lf 3391803) (lf 3391803))) (node (node (lf 117657878806662) (lf 1117019159478976536) (lf 117657878806662) (lf 117657878806662)) (node (lf 1597507) (lf 136354072559706) (lf 1597507) (lf 1597507)) (node (lf 1621361843598295112) (lf 7453232278088559411208) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3539303) (lf 828752498369429540) (lf 3539303) (lf 3539303))) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360156401730) (lf 8634103163766457532500) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1859795) (lf 6789077436038792790028) (lf 1859795) (lf 1859795)) (node (lf 1035913685262712860) (lf 828759093157494832) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1597587) (lf 1026932874555457612) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 9150566944242804670516) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577716439) (lf 134701181108260) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 8191093040436098662420) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 136347495350296) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930775) (lf 7822320309438543102010) (lf 34638441930775) (lf 34638441930775)) (node (lf 15369789635) (lf 666607517010395144) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 747682205236772890) (lf 3342663) (lf 3342663))) (node (node (lf 1270064574820999186) (lf 900805692213346332) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 46734412128261) (lf 8633995070778330677320) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726117) (lf 7231952413996934955016) (lf 15906726117) (lf 15906726117)) (node (lf 3473779) (lf 7453250308979743342630) (lf 3473779) (lf 3473779))) (node (node (lf 12148056227) (lf 9371864818334892130348) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 9150639020528540401750) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 7010501415318493364236) (lf 7986798679) (lf 7986798679)) (node (lf 963869285364187188) (lf 8191210153817619808312) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 11074084997) (lf 1053967666459263076) (lf 11074084997) (lf 11074084997)) (node (lf 516145) (lf 13690830902) (lf 516145) (lf 516145)) (node (lf 1558297154224275530) (lf 138000118366250) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 882786896194338836) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 954873077803057176) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 116561655005256) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 5903651732698609958920) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7453250305681208459296) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635348) (lf 8486403079600620503068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 8634112164368642523208) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114718439) (lf 882780300735184904) (lf 17114718439) (lf 17114718439)) (node (lf 3408255) (lf 855775195645329446) (lf 3408255) (lf 3408255))) (node (node (lf 6912532515) (lf 9371972904725949218860) (lf 6912532515) (lf 6912532515)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 2056427) (lf 7010591487311040937996) (lf 2056427) (lf 2056427)) (node (lf 136348770959414) (lf 101162049732664) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 9731907717) (lf 1026906483658555416) (lf 9731907717) (lf 9731907717)) (node (lf 3959873587) (lf 981896874993221686) (lf 3959873587) (lf 3959873587)) (node (lf 1810645) (lf 1130514569895690302) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 6789149499130388987926) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283283) (lf 1026937269984591896) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107381) (lf 117661971955796) (lf 12685107381) (lf 12685107381)) (node (lf 108203214755541699262988326) (lf 720650712538939400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244383) (lf 6789149506826970382372) (lf 3244383) (lf 3244383))) (node (node (lf 121506572181645) (lf 9371981903129110954012) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 8634103159368411021388) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899)) (node (lf 117656804573208) (lf 792726999885283370) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 828759099600830600) (lf 116560312827956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14430150867) (lf 1130494775330652172) (lf 14430150867) (lf 14430150867)) (node (lf 8523735103) (lf 909804097522712588) (lf 8523735103) (lf 8523735103)) (node (lf 14362402902) (lf 999906875724578884) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1138821) (lf 1026930675532202056) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 137999044624410) (lf 14832803989) (lf 14832803989)) (node (lf 3326211) (lf 6272613642368306118676) (lf 3326211) (lf 3326211))) (node (node (lf 112711552966797) (lf 1035926877187244056) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447573) (lf 1144050653250650166) (lf 103916265447573) (lf 103916265447573)) (node (lf 1144036915530088654) (lf 630578719320277000) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3522875) (lf 82468741365782) (lf 3522875) (lf 3522875))) (node (node (lf 31337759301653) (lf 1144050653250650136) (lf 31337759301653) (lf 31337759301653)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342697) (lf 855774096133701668) (lf 3342697) (lf 3342697))) (node (node (lf 15235063971) (lf 119858310889516) (lf 15235063971) (lf 15235063971)) (node (lf 129206509478091) (lf 9371981933915436531796) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040053) (lf 675616915288408076) (lf 2040053) (lf 2040053)) (node (lf 11543830572) (lf 855780690921766960) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 872488965) (lf 1035944471588290644) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 8634112153373526245428) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761493) (lf 1130507971215212582) (lf 1761493) (lf 1761493)) (node (lf 3326221) (lf 7453250299084138692628) (lf 3326221) (lf 3326221))) (node (node (lf 11879456905) (lf 1144016568389681176) (lf 11879456905) (lf 11879456905)) (node (lf 65424633159703) (lf 8486403096093294919738) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007331) (lf 6051207670890045292552) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 7010591495007622332442) (lf 3342667) (lf 3342667))) (node (node (lf 120409073885339) (lf 109961632350236) (lf 120409073885339) (lf 120409073885339)) (node (lf 112713432342723) (lf 8043735289215570313288) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941709) (lf 8781478916191355863048) (lf 1941709) (lf 1941709)) (node (lf 3375481) (lf 7010591501604692099110) (lf 3375481) (lf 3375481))) (node (node (lf 12148121765) (lf 9371900847131911159852) (lf 12148121765) (lf 12148121765)) (node (lf 1495237412451287052) (lf 8634112174264247173210) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 8191093036038052151308) (lf 16712130791) (lf 16712130791)) (node (lf 1035926879402246196) (lf 7453367412465659838520) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 13221601413) (lf 1053968765970890854) (lf 13221601413) (lf 13221601413)) (node (lf 909355) (lf 15301640246) (lf 909355) (lf 909355)) (node (lf 121510733373595) (lf 1130525563669954602) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326235) (lf 81369229738004) (lf 3326235) (lf 3326235))) (node (node (lf 14161240211) (lf 1035937872303685656) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559987) (lf 126457259802696) (lf 105016045559987) (lf 105016045559987)) (node (lf 1099004218327990436) (lf 6493947543058389352456) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 828750299346173984) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397525) (lf 8043735265026314502172) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670172896167502018) (lf 7896161338824648720460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411994831) (lf 74773770584072) (lf 131407411994831) (lf 131407411994831)) (node (lf 94567060045848) (lf 882796793409601574) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 15503515811) (lf 12080037940) (lf 15503515811) (lf 15503515811)) (node (lf 184723389907016) (lf 1130507969201946632) (lf 184723389907016) (lf 184723389907016)) (node (lf 2056413) (lf 828739302619283468) (lf 2056413) (lf 2056413)) (node (lf 900822189384204346) (lf 882809985938522174) (lf 900822189384204346) (lf 900822189384204346)))) (node (node (node (lf 1155211) (lf 1144000075715018776) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 1026937269984591926) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 1130534361105285182) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7010591492808599076886) (lf 3522861) (lf 3522861))) (node (node (lf 117110136283269) (lf 1144030862041055256) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 128657088397396) (lf 12685058205) (lf 12685058205)) (node (lf 135255904018658) (lf 6789140484234552836104) (lf 135255904018658) (lf 135255904018658)) (node (lf 3514795) (lf 7231889378995314442276) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939724) (lf 98967589650476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453641) (lf 9371981929517390020684) (lf 44535120453641) (lf 44535120453641)) (node (lf 1666396739890462770) (lf 6789068428839538032652) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126452897726488) (lf 7231979454286396899370) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 101166882275464) (lf 126455917625396) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698602707) (lf 1103472078591655956) (lf 14698602707) (lf 14698602707)) (node (lf 140204310388959) (lf 5903633724897170210836) (lf 140204310388959) (lf 140204310388959)) (node (lf 15301927012) (lf 999906875724660804) (lf 15301927012) (lf 15301927012))))) (node (node (node (node (lf 1138823) (lf 1117002667811340360) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 9150539922645040398388) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1103483074513403936) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 7453205263087864905748) (lf 3547567) (lf 3547567))) (node (node (lf 7527046286980976582794) (lf 442392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857885867424759956) (lf 117660227125306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14899970208) (lf 5534689829625983565832) (lf 14899970208) (lf 14899970208)) (node (lf 3195205) (lf 8781559988681230073878) (lf 3195205) (lf 3195205))) (node (node (lf 18143619751945) (lf 7379508363183486566428) (lf 18143619751945) (lf 18143619751945)) (node (lf 1017928978064244931) (lf 139653412798566) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407411962059) (lf 765686708141637640) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457387) (lf 8191237164420267802660) (lf 3457387) (lf 3457387))) (node (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 8486484176279750525014) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023543) (lf 693631313126834188) (lf 2023543) (lf 2023543)) (node (lf 1053936880133685292) (lf 882802290967740464) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1409392645) (lf 1035945571099918422) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 9372062981116543303732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711868617) (lf 1130514568285077542) (lf 16711868617) (lf 16711868617)) (node (lf 3293461) (lf 7453313349478921994260) (lf 3293461) (lf 3293461))) (node (node (lf 1543675923) (lf 14362001432) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 9150503897146556252218) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 6789077433839769534472) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 882790194729222170) (lf 3490125) (lf 3490125))) (node (node (lf 981886983818403978) (lf 119857237147676) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125907840311491) (lf 9371900862525073948744) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 855758701360300040) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 828753596270444582) (lf 3473785) (lf 3473785))) (node (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 9150621013826612281444) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781975) (lf 6789167508031340363788) (lf 16577781975) (lf 16577781975)) (node (lf 1116991672695062580) (lf 909828284765225016) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1122439) (lf 1117021359777448042) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 17046683702) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 1103486374658949176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 81370840432660) (lf 3178785) (lf 3178785))) (node (node (lf 46731190542357) (lf 963882476215304216) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273482279) (lf 693629114774667272) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490135) (lf 882793492593016864) (lf 3490135) (lf 3490135))) (node (node (lf 103914386186389) (lf 9371900838335818137628) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670172895966150788) (lf 9371900864724097204300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960177) (lf 909801898499457032) (lf 16040960177) (lf 16040960177)) (node (lf 1105944) (lf 909818389563260966) (lf 1105944) (lf 1105944))) (node (node (lf 11208532105) (lf 981883680853508148) (lf 11208532105) (lf 11208532105)) (node (lf 184723389907016) (lf 137997836746760) (lf 184723389907016) (lf 184723389907016)) (node (lf 2007229) (lf 855760901994168332) (lf 2007229) (lf 2007229)) (node (lf 1053944576715079738) (lf 104458973921342) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 1155085) (lf 963864884028997656) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 1035945568885194806) (lf 31339638579221) (lf 31339638579221)) (node (lf 192420910940246) (lf 134706147213382) (lf 192420910940246) (lf 192420910940246)) (node (lf 3473717) (lf 7231979443291280621590) (lf 3473717) (lf 3473717))) (node (node (lf 954862087049461892) (lf 1053959967663112216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341815) (lf 125358687682646) (lf 4228341815) (lf 4228341815)) (node (lf 135255904018598) (lf 8191093033839028895752) (lf 135255904018598) (lf 135255904018598)) (node (lf 3457381) (lf 6789194542823244169252) (lf 3457381) (lf 3457381))) (node (node (lf 158331889221656) (lf 9150395803058917769260) (lf 158331889221656) (lf 158331889221656)) (node (lf 57729259970569) (lf 8412679184486756958292) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219)) (node (lf 136348770959384) (lf 882798990822244394) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 7181017131) (lf 7527172400960118521908) (lf 7181017131) (lf 7181017131)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 1148555360443678942) (lf 7231799298206673846292) (lf 1148555360443678942) (lf 1148555360443678942)) (node (lf 15704580202) (lf 111057654333510) (lf 15704580202) (lf 15704580202))))) (node (node (node (node (lf 1204363) (lf 963882479503720524) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419007622332438) (lf 1103489671851704356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 6789140490831622602772) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 117653515976728) (lf 1695889) (lf 1695889)) (node (lf 34638441930803) (lf 128655343566906) (lf 34638441930803) (lf 34638441930803)) (node (lf 6778806339) (lf 6789068426640514777096) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 7010483408616565243930) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 8633886960198017777692) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234498218) (lf 8781415865796572561416) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 90166933372964) (lf 3482023) (lf 3482023))) (node (node (lf 55528894275589) (lf 8486403088396713525292) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 9150611998930776129622) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 720652910891106316) (lf 8121147447) (lf 8121147447)) (node (lf 12080734260) (lf 7231979461982978293816) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 4630683653) (lf 1117012563415990362) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1035930175722176566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040009) (lf 1130534359494672422) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 855765297758978068) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 15704342552) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 9150611983537613340730) (lf 66524279119897) (lf 66524279119897)) (node (lf 1603338648727339044) (lf 7453160220494521352200) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 84669375315994) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 8486529204579442917448) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735143) (lf 882780298453483528) (lf 8523735143) (lf 8523735143)) (node (lf 3219847) (lf 7231979452087373643814) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 9150566939844758159404) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 9372063007504822370404) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264484920) (lf 6789194529629104635916) (lf 1693419988264484920) (lf 1693419988264484920)) (node (lf 1138742) (lf 909828285167910968) (lf 1138742) (lf 1138742)))) (node (node (node (lf 145137145552900) (lf 918820090991050776) (lf 145137145552900) (lf 145137145552900)) (node (lf 1450129) (lf 1035937872303685686) (lf 1450129) (lf 1450129)) (node (lf 1810651) (lf 134702523285560) (lf 1810651) (lf 1810651)) (node (lf 3326241) (lf 720658408449245206) (lf 3326241) (lf 3326241))) (node (node (lf 83418980732527781374738436) (lf 1117004865827602456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 126457528238156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 56631493189671) (lf 7010483398720960593928) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 999887084515278880) (lf 3473755) (lf 3473755))) (node (node (lf 121506840682645) (lf 9150566931048665137180) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229558448218178) (lf 8486484170782192386124) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1949872) (lf 1071931485487693832) (lf 1949872) (lf 1949872)) (node (lf 112159246352408) (lf 91266445082662) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 12416589989) (lf 102266661453876) (lf 12416589989) (lf 12416589989)) (node (lf 5704933443) (lf 1103463281961631756) (lf 5704933443) (lf 5704933443)) (node (lf 1126034063100707004) (lf 882782499758440460) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 13691314252) (lf 999903577860980798) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1207006484530044932) (lf 1053936877918584856) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11363446580124630417428) (lf 1117012562409111606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14967070935) (lf 5682227753418909384712) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 8191210135125922136086) (lf 3408183) (lf 3408183))) (node (node (lf 1252030384833749010) (lf 1144034160575987736) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 17047216314) (lf 139652339056726) (lf 17047216314) (lf 17047216314)) (node (lf 66527500738633) (lf 6789149491433807593480) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408231) (lf 7010591500505180471332) (lf 3408231) (lf 3408231))) (node (node (lf 10805813393) (lf 1116987273641377836) (lf 10805813393) (lf 10805813393)) (node (lf 13490487432) (lf 8412697198885266473044) (lf 13490487432) (lf 13490487432)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603)) (node (lf 10470088732) (lf 909820588586516522) (lf 10470088732) (lf 10470088732))) (node (node (lf 102815948431523) (lf 9150485879449511854132) (lf 102815948431523) (lf 102815948431523)) (node (lf 186922681647172) (lf 1103483073842315286) (lf 186922681647172) (lf 186922681647172)) (node (lf 1040505) (lf 6125012668180596998164) (lf 1040505) (lf 1040505)) (node (lf 17046757502) (lf 122052770775110) (lf 17046757502) (lf 17046757502)))))))
set_option maxRecDepth 524288 in
private def p32656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9e3a080a30142171c2e586a7082e09341288c3b185210641068bfb004a041a353c3c901420dbc2e385cb049a09448748c2906164364104835d17ce083c35383a7219e43ba620d079188231146324c419882171462290f0988331542e48c410b8a44042478417211e0dbc8844c55988a315488650f18b9643da62ad10118aa31148789101188217242e2848f082e0dbc88351098b8a171c2aa84d52211443683c8c68a21717242e383a180ea0e82884d10506c1441e185835d220b1a7439e91038d760f52880cc410796439287fc05b01494336031861f0e5a0f5e35f83d6a1670dd41e74c5580ea17242e383a1061a00741ce85cd014a02ac8114c538b0215e42e290b2988b09346208c530b920f1c03a85c7074200a42e5820d0b920f1c03a85c707420c34183839d0746311c6228c5506d61a7439e86bb079e3132629c25518a531562e485c5091e105c1ae836f1899314e6208c5318aa01cc86682f50e81314e87e90d7188e43fc629869d06e21cf435d83d5189943fe2e485c50796123c20b85c721d20c2c1b184d50aa943f62e283cb0b0215e4859c5c7216543de1808c68a1eb43dc1d050ef805e01fa620d0e5188243bc87a8c4f1882093483c8c6aa1f70c2c87cc36f06bd43d62e385cd0b9601cc104820d003643ce052825d0ac143be62085c50b9643e462080a121e643b61268c4e9883173c2e485cd0b8e43b4620807521e931062e28c4121dd43b662084450b8a172c1e490eca1eb43d41ce4c41849a11142e485c721d2310403a83c9003a0e8287cc30118d543de00e80a4a1df111487750f587420c341e2801d014a02ac85a50f3a19a094461d50f18b8a43be2e590ed8602319a875c5cb00e6171c10680290b920f241d04c41888a173c2e485cd0b8e43a403a83c9073a0e84014830d078a171c2e58247014a08340558c40a1d3312c03990cd180f094461b4c03980e111460150e7a1ce093463250e7a1ae311a303c72d0c0d43962e68558a1c70e8c1e750d382220402637d0ab0d7d30fe08890d28e831d041298255185d1d0661f825118dd1c8e3a087230add43862e485c50b96293458482f91531437e019805ea11b173c24b463b8c761cf484650ad831642b234cc72d0d31437605f90aea1b71a4435350d980de171c2e58223041141ce83990bea1af01cc86650ad8b8e172c039821f041505de8568176a1ab42ac31550cd8b8e172c86646878e821a1a869c17701fe18fc32d50d18d86433e348862ea14701bc055822d214543360c8820ca19743244488a1501ae247a864d0c901aa03644a950c991d6036c43550c78dd6182a36dc7410db51cce39a8732a18b30348408c008d8f1d0436350c384ca09f2860c265059542e685a90b90b8e096c4ca50b9a172171c2e58a9ea17f099413d50b9a172083c85f9079217a07d462150bd80e2171c2e590bca17f42e42e285cb05fe303285ec20b004a41f285dc1df0ac142e62e285c721720be458d50b98b8e294a83fc0710b92172c017803117d22fdc060815502712f56054907e978f2f545e350b7937e11d44db50b58b9a1582859c4f50aa942c613c81a0a143029c85050af80b20412334c73d0cd142b632d90ab8e5a187a342c7450d0942a658c90a78bfe2c6a852c045207918a639f8628a10f15bc84386f0a147013404850a180de010c048509f808601140b846a18e5a1a8284ec3c7091d426e0ad8180a1330c2c20c8362a12f0094106508180e2420231fc72d0c7d41fe037815b20fd425639e863a8c9b1c743265093827a0602324c73f0c91424639e869ca11f17342ad508d8cae05e2845c5cb0b9204de0388136a11318ec39e861a8c671cfc31950878e8a1c82842c073041140d603a90348c1b183433347138e821c4a840c5cb0b924202841c0712103031c09d507f8096024283ec5cb0b9241ee038813aa0f3172c837c5c506011a0e2a385f88c2f185c3414195a0de1a120c9c193032a163283bc089078941d60908146a0e71cc4339c7410ce541c62d3835b083540de81b802a8cfb1d1433e506f8e8a19c2836c3dd080141ae07e82b28e4b1c942b746518ca21b2639a86c8a0d317142d685f8a0cf03f4308c4490db61844369841ca0cb17142d6854b0bf11b662d685c38b1e170a30cc6190db2111a370c6e10dde1a32831c3ff088e4186362905f8e8a1b62309c6d5088e184c36e505d8ade1b7439a8724a0b7106c82cc6c50da31d1436850578b960b7c170826f040d415613e86158cf2185436684008ceb1cd433a5053886a123a828c025004e12d2827c471011205fc0b7504d8332081a825c0fd08394126294846307260eea823c3db07fd4116008802706a1410e81f904180e6062c10342278316089c10242e38b960ba4171503f8b960b8a81ec057015a01b2320c71d0c8140ee173826905291f4603982e30fa140e605080a3005540de0c6818f0b1940d61e383a0a06702b40c050318ab240be1e580a4a05b11a41e0502b815a40a602b837d00d9409e39e86e2a04b02fc079502388d20f12810c99705d22a825eacbd5088a2f6280fc595036e134a80ec3f107e6162c2ba8295038206b4015501b8a6e160c2ba901988e20bc42ef501788e2177a80ac1910409404e39886f38e821bca808c4690bbd403e1c1844c8e871d143a1500d819e04d2805c3eb07da00aa804c19103a1) (ReplayFast.packedGroup 6 0x2f223e8c1170e9300c45e44745827a428239fd0dd1cd51cf603d862b21561cb403147358bea0c0a396c36f1ea11cae0b081630bbd1ca611a85de86230c44187858c846b013411a83b901291c9602f908917ed1c7e85780c9207e0bf238ec5b5090e17da38bc67d0ce11c4603887d08e1704ec5e3469d8b8a1a72380c7350e491bd639a87008dab1cd436a46818e6a1a02377c7350de91a4e396870a8cc71cb433146038e7a180a347c6930d1d19ee349867a8cdf1a4c33746558d26195236bc6ef0dad1b3637786cc8d6f1bbc35b46a98dde1aa2329c6ef0ca51c3e38f87168e071c7c38146b58e3e1ad237bc71f0ded183e3a2860e8e1b1d1438846fd8e8a1bf2348c6910e1d1bb634886ec8d871a44361469b8d221a6a375c6eb0e19199637586648c031c7430046e98e3a1ba232ec71d0cb9181639f86048d2f1cfc34b46618e7e1982300c7490c0115be395856e8e4f1ca42b747218e4e15ba307c7210add002e307800a8c17182c00546098c12002a302c6050015180e301800a97ef02ec07f46838b8a1a0a5f8c0732099089e0398226873301d41cc409980de026204ac06f012913362c884cc8533165414c429b8b2a0a6a1cdc07507350e7e03a839e8a3f171c28f41d180b60742106c073041908160398204840f01cc1034beb80e64052105c073041517f62e285fc8bf317142fc42df8b960b7a2fbc5c50bed17ee2e285fa88af172422b45238b8e148a22cc5c908b1116e2e4845a88ab172422a406d80ae01b2049c06f012502460378090812f01bc04b410780b2041a265c5910995134e2c884d2899f164426744d18b22134220ac593082914862e385208a3b171c28e42978b2a0a5a14ec59505390a562ca829485cb172c17242e18b960b8216ec5cb05b92fa6038900c826b01c409a413380e204ca09cc071027111762e4845c97cf165481d4be5809240aa5f1c05b20112f6609d8bd897af04ec5eb4bd382762f4a5e6c13b17992f1609d8bc4979f04ec5e74bdd82762f725e4c17700bd2d6605c813f02492af6258802a956b14a42ef4a678cee19b638f866c82d714942b0416982d617740b44a658bb61582421c843028204fc6bb48439b42050c70b46af8a660cf41dd46ab88d214dc1dd46a78d760f4a34ec5430bf9199e3338e6b054e3cd2333c2ad054a39c2323c6910d5d18d639e86468c0f41e4082c10521690e1600590c70ccd041609d810503b62f3c1c281048b07009c1ab4385a1ae0e12082c10504b642f431a420989f2293a082d0b5020a04ec104810521ae076c1c2c13b049a2f22104c1db179d060e02b8182820b041485a4183886601b2082d0e50b9618d42e38073041a43642e785790b9a160c1e082090796060c60a8c0f181a30446048c1317ca04141d38bf9085a0ab420c8a64830718d410483cb0b9a173c86c83c10b96171c039820d03e617242bc85830306319c6348be718d6319408283a7088a3004216841916b108262e585c700e6083400d8c328307171c31a80730b9608340828c0721fa43642e585c700e608340c18209041e42b434e80bb070a31e463a8c2517d60c2c01c83a700fe002c303862a8d3b17342e783c10b9217142e58c03180a2f8c1d38ab516c60be45334105804a006c082410980b2042231ac635049a092c61746358d3a310a1c2c44521c107ee38e86348277172c83790b521ca07ec2e885cf0b92172c1c28c0d18d201c4845813b0032030435381fb218a30342e485cb00e204ec0608bf7021a41fc1e483cb18ce31ac632830b10850e161c290e08d3b0944614438583f617442e785c90b961a746068c6900e2422c09d801901821a9c0fd90c5181a17242e58071027603045fb810d20fe42e41e483cb18ce31ac1c28c648d4f1a9c052469d849a07ec2e885cf0b92172c35590d7189a302c038908b0276030434e90ff0d4f02ac05881728d3b07ec605908117fa17242e58071027603045f8810d006242e41e483cb0d4e313c34e8385870a210e1b784190fa701841ae86e3a122186a355cc5301420944355469d83f617242e385cb181e1a7462346ab83f617242e385cb18121a7461446a783f617242e385cb1822312c34ed0970275187e324869e85f7138c39186fe83f742d483c81fb0d4e435c626824d18d107ee83c86a721ce07ec17d90e50d4e435c5fd836f0b921714247841722110bee0fd86a700b631042e785c90b9a0bec30f8c1901620294037807517d20f0463383a71045187e2398c4485f71a9c0fd85c500b631042e485cb0c3e02c405287d305f6210a30fc473211907ee2e285cb0602439435390d7188217242e285cb079607ec6328c47157a31d20fdc3cb0d4e435c5fd836f07921a9c02d8c410c3e0934633830b22061cf434e86470d560d741c48417083207ec6008129016a041a30fc6a721ae31041b78c4307aa1afc36186bb0e5a1a4439e861f0c9e1b8c031847900020bec0944c458b9e30e60ba849697f743b463546a7a0f21a9c5fd8c68957b0b1c2f48abc97f71a9c1288c388d5b1cfc35646a78d4e2fea3a0c07301490e7603a839c8d4f1a9c1e58740987702c40524c338b8e172c039820904bb097405246a78d4e3194353825118651a9e3538bfb98a61d02353c6a7185e1d0462083c918ce0c2c5fd90fb09ba31b25fdc69f0e7e1ab41c383a704962f9e5f490d91885)) (q (ReplayFast.packedGroup 6 0x7847798185015e3ab40f28f6b04f238bc02281fb1b7600e47c0838504ee39b21c2c0bb05522f947ba8f7909ba0c241c281cc84f3078477980b9007a09e45f28f7503c23bcc7c084bb0c6e3de255ec4b315791cfe603841e8e7b155c2ef47298bb61562321c24b0c851c7e23785de8c8703743218d070e3e3b1408b8bfc8e3f03743218d070e523cd408a8e6b18861c7c86e8e2c8e533d5c3218d071886037438f8e2d0e5236d40588181027a413401782150e791ca6058909a8e3f02c40868e6b030209347a1871f05f9190e62180dd0c86079479a87291d8a044c39f472d85de0a52394cc43015e190c61b8c35030211ac0ae824f0bbe155c7ae41fb815e011403681e503c207ec5ea815b046240ec049833b0ccb11a41dd46439886037471686431d8a04640f28f348c87310c0f08eeb1c5a3aa405c818703c23bac01e81e51e6a09e47ad8be51e963d4425d863786120694305c6650c150f8e1888350855f03dc237816e84ef02fc39641fb845e059485041f58e021b7422340e1891205da06ec1f518863d6475681fb212e0abc7b580dd1c5e03846dd802f00be186c84a860518d1068624381778a9617da070c1a101ba38bc6258c49015603840ad816502ce3b1c0bb90df00be3bcc01a87291ee90686756813d01c218dc6dd40e181ba38bc1578f6b1d5a312c62480ab01c2428c04880931de6083c118822f030a00cc86f861b0c3a42543308605034239b413a80bf183203e206ec2af1ed60bd47568257017200c402f861b0c3a18d4314863307c6424c06e82770c8636ec03d82190cd61a1416481248c873ab41578f6b0062017c30d90950c0a39b403780ab03fa094c181854b1f050f8e018805f0c3a198409e81431b7602ac07090a301223bcc107818521610abe7568c411c5e437473680bb055e36ec017805f0c3618d43218c02855f38bc86e8e6d01760adc05581df00963bcc0c2803321be1c9430d861d055e0aac84a86350c06198408083e3180604f4048820f0342068c13e849f182531067568c411b76050c63c4c419d5a310463cc03100be186c31a80b918053106055813d027e06047634643827a18de0a086691d8d18c61288f7083f73d640fa8c43212e346475681e5188236ec7b581e11de63e043218e6d215a00e40c280b904f2050c84986310c6e07ec30186650c5a0c1c0d2807d096e12ec1d18f7500920df41a9464383c23bcc0c286431f01310668c81e51d5a34640f08ef300de3dac0578c4103fa42e485680b918f218c431a812504a60b147c1854b060142e609e90331d8e04fc856d0dd1c5d310668c8f8103c23bcc0c28f6b1cda190e15486050c86183462081cca12f3d647b8825103e9424e05c8c78a11f16d424385faa11b00bc1ba83ab00c2435403e508b8c4a1b0c1ea50898a52148a840c17721bd41fe2a885f6a0df14942ef471f85d61c7a80ac4a50995403629290098a8614827acc24b03e91cb60c1810683fb016405241f583ea341c0fe8db5005e017c31286c31eae1cb41ea4c098936130a5e4c02f00bd19a6058818083fb310c05581f51a0e3aa461b8f27186a402476281fd179200cc01a80311dd63d2c71690a3046a30220fec0ab027a04fc8518e2d1dd6012c0c380330122017c107861b0cd2409c126824f03fa3d0c7ae82c502420c042f085f508f23d62804d00d03ea341c804815b1c5a00c480a861b00bd41360ef8eeaa02b3aa405c8f270c6a40546018f42a02b0b1c092500d988602ac8495009988602ac0c0462785e214c411f41f598863c9c8048f350c4e40547628db51d52050405781e11dd6061c01c82151eb601ec0fa862b1c5a198c02281a3201a01b280acc431d52402431390151d8907d60c380b9007a09e463c86310c6e18d43328b5903ea068280ac0af1e6a010c03681e11dd63c9c0c38f5b202a38b461b8c35209a04f40b38165015e010c0368365186e30d47ab81790cbe1b0c1e783a3012a08c42ef504d808602bc0f090a1012608bc1188c19207703cc07d80c3052940ae2558522a02b02e409f803d04f231e431b8665034a403625d837d1e9518e6184835c8c4f402479a8c431e4e403431c86271b6930062a280a48c4f02bc0f081811dd604f410a8039030e01ec3138669180207f231ccea9015e010c0f0818100da3bac09e815b06ca061c7168f57017209e401e8c790c6e18e433286c30342083c8718094a01b3c9c1268f42a01307946214f65803e42ba796c0bf020d385e0bc807d1b4318a432c4c79807a09e406e4c7586220d52302c2a917ed0c76252852281c300b4025804d009e017c7178ef31eea187405c818504f218cc330860501c20c740d24c6d8a4a148a635c117022238bc634d0dd1cd9319e13282c898cb0eac03e4c5586aa14cc8164c5387b6304a304c1010c821822627c0a90302058438f4c4d80520d4a623c58f0bbd310e6218f2d04963d92622c4190205310e12182451e4d310626e8f78986710a40844c2f892617da614c5f5091d30961628124983311b42ef4c158b2a163c1614c138c1e19c2349c6930a0d3046184835e847716d42fb42378476176c11b4c0f86760eea119c04d015208cc606c1610121302e01280c9052e070a604c16502ce177a603c6d70e4d301684a8bf698070494600c2c505f92ff671681110e7d2fee855806497f342ac02f4bc78222) (ReplayFast.packedGroup 6 0x1d9a8ecc05b23af128c27a4ded81aa37b28eac0d92219474e31086a306de0d740018060a3a30ba416f51cf8086029c03651cd8a9e12ac27751cb813e17d42aa51c9861a0e628e3c2eb202d04a62228128820702ec08151c587e2470e18a858ca383055407d51bf8792145c18a839aa37b3bac8d551bb8e1e14328dcc70f0dbd46de625902ca36b1c3433851b3823e0b2a8d8c3810a1912e6338867b0c1e1cec25c85bea32b01e48ca51af8a8e16cc2fb427f8646101c36586cf0dee19ec261856b04fd46b61918567893a12f22b2c5650ace41528d5c46b092d46a61f7842ca34f0c8427f84bca34b176c2ec816f02da012c04a51a38946132a8d0c6b70df143c626684cb00aa43c287fc49d21fe14328cfc26d01ce0a6a8cec49d23371bc48ccc70d0a19465e1788537011e08f2199c333068a00aa8cac14d0ca210122c1c0110b0540ae02780989f6b01d4039902a9a5f3ed4697836b1f79464e24e84bf21d343a437d41bd80de01cc29a81bd047d464636286d10839315603a806f0046003c62a83bca31f035c88646838b661a0a8c6c4fb0979462e0698400a31316c42e14d8f80ea01c423284589b1346246c783a51b1146261d383a91d11461e2d785c29e8b3e9c73f82a91e89461629c85fc9b3b14946ce518387063daa8c0c32522ff1c9c8bec6cd07fd45ee3668726a2f314b42ef517788e20f028bac5410ab5380622f8e00a2d311a42979168a2e712fc8b8c6f70ced45be13180d504f945b6131827ca2d7375c10a8f0ea2d301d403783c09c1f127425f4e0180ea01c424184589b3701cc7008d9b0282050c7074d9b9c0201bc0398d6b027e366a8b3c49d22cb07e428751638706111a3d2c07500e211848a64753a2c61e943a980db0ec91e9606b80d50f49458e3a6877d01b21e126f6cded1ac205046f751618b5641aa8afc6cd221945762d580fd01ae10748acd05908013dc60fc838322b23dc28adc1f907063bca8acce6d055a3c9a8abc49d03f245561c18512a2a70f7406c9054a2a309f48a7c67b0d9d0abe037801f001e01c41578168a29301bc0399148a29b0fa422d514b87c2403a8a4c531047945160fc82cd0a1e1a2e387868a9d3b1bdc25e4e0180de01cc0388d931d3a05147005009805e1b8a74fc07500e20fbc245845c9b3b01d403990089b2b36548a28e13028636726cacd951d3d451e30b873a9c07150c2ae4d959c0605146ca5145827e05046b851438b6a17ea8a0c04f0129158e2b18569083544fe0cb81990b1944f62c68199207d180e0c286029d6b3b440a08eb49bab0e941d58dd4a27702ac1118094a2730b64099513788d20ec42ef5135843e21160c582048e23011c036423b8e22211411d8302a25f17fc58b4845890e0c0a388c181085e0bf42358735104a10cc388482587de426a388c3030e6a10d4161912f03020bbc83c82fd058a11ac41287110fc63d0a412d07905de11ac2ca85df060616d439a82fd0a96150c2a3852d0a6214bc2ab91330036015c02c805b101a081c0f5842d207e066c1ec811f0fd60ffc36586c50dee417c422900f104a213624e84c2908b2114426881309f61312899c741014a01c481f480d901a200c1918824901b0c9418f880ca2630e9c1d28d72a25f09a417e4a8189361284540512d815235e2895c445070d44a602880f6824b02ec0924bf997f218aa893c46502e1449605b80bb1ac53316662850b197d448e02a802aa243022c11e511f89b20d7a88ec0c7020d446e16c82fca2330b641025117885e10cc1a84231846244560558094a227176c2ec816d2223124c22b510f893612fa886c3db0801442637e86f0a20f119c2ef510387de115a07dc0c1026503d607d801101e94406240839aa1ff12f43778714a15b14b42b04359a15a0eba1a7c34f002a0d6287bc04f076643c61868350a1db15ec26650e98cf609ea873c39304f14396134903ea1c31b1c37984bd0ad20ffa86cc3e90829435e0de829aa1ab1b2420350cf8d920ffa187c587099a132c02a830f06a119ae386866aa18f065486150c584020b8a85ec4a50a3942e6231839308a942c6232909aa15b1c34358509b825e115a84bc4a90055424e3648400a09b1a5c35e4f8381d610527adc4a9094e00aa7acc3e908a93d5e17485de9e9717f47a1c54b092e3bae0bf80a49873195461c81489d8b03b414d4ea998d6125a73dc0db029539ae35c866f043538be2b9851c9c5b1ad436f4dc184ca0b32603c7330e292ff62f982de8ccf301c3338bfd1e8536d624e85129b430f742264c7985b20c12635c06f01520292634c46308b5313e027809298970e741d0830d20453126314869e8dc70c2c1b8835f0dc6018a621c24904aa3702620c4ab0a3930de2358172986b010c0494c078cce39ea601c0c7215d2ff615682a91f4519861f784548c87031c09946378a6e0f0a318c2a701fd01ee03d8da102f10e16066826902650c7615680fe84f30fbc22f847f08a907ee060814f02650696293831c81bb310c06e86431e4e069468c81fb18d63b1a0fdc1fb0162312c624818104a6057c0ae873d1f0507ee0d28d191c5e043473680b1030211ac0fd817105d60bf431841fb989e18c20d2c0af03c23bcc0c281fb1d8e07947b581191c5e01140368f8106ca0df47ba8f79008212ec26e830906be1a7c35286610c1a069415c81cc83f7))) (q (q (ReplayFast.packedGroup 6 0x1647478031178d056609d809d00b6003409e8145027e05647a98de31d760244115822317ad08ae02d87791ea5056609d813d063a0de4115814502b237923e8c463078105660ac831d0fa202740068093012214dc00c813508c6015c5e983b318e6177a3e8c09d001a024c0488537003204d4231805717a60d941dd87670bbd1de600c824504a2092c7c791391ec508ae09f8ebc82b30c7409d809d00b600343bc87d1027a04fc0ac837917f2365c75380910456092c75541599bc6056475d47d1863a1f4409d4bf982b237923bcc5dd092e176c18e813b022e034c1b2801d0032003403b81450e960bac0b4907b0906114c8168d4b06ea2fe41a8843b0ef12fe60a281171fc60e9c5fc4d4b80b63d4c00d82eb05e208145ebc24b1ef5056604e8019001a05645eb809096b3051403e4763a02e0b0a3afc09d0301196600e800d08ce47ea18ec0570276016465e8bd117a60c740858ce3092a19642ef805b00ae341412282531a42155c6a8465980b6015c682809d00361d8a18ec05700b6341404e801b063a12543af843b0cb21d8e0c082eb05e208141258d168ebf015c6948bd117a602743af85df03020bbc161475f86ca015c920920f1a7d0c7602b813b19c60c7432c84670276015c6718d4b063a2f445e983650bbe14bc3af920f241a34fc1d28d488cb3015c5e88bd306ca1d8c234923f2456177a18ec05700b232f405b805b1a0a3b5c0bc865b0cb218fc324831d1a660bf416282d316b2334a76bc057028a323c04e80570032003409e813f1dae024270bc1451c2d1d8e3b1836500ae0074006875f06a20c7c69f5241863248fa27bcce119ce0d9c671413b89ee04ec91fc057247a34fc6a583731a9d48f602b923d243e351a91ec36906ce207291dc3731a9548e60ba8473092d48de02d92298b6e13d2912c3671981487e1b6921e8ed30d943b44fe99a0a340c1b48d0c89ef3fa41bb837509ee3ff2911c21700fd3fa627b813b1db33f941bc8fe897b714b48d144f786e20dbc1b58ff1027704ec1b2801d001a48a476c84f706a21044912805706ca0074006835108220d4c02d8059192e3274655841909ba483c88b843b106e128c26681b7058513de9148365003a0064006922308222f6c1aa80f7052213dc26652278d8e100a27bc58109ed488e76c92272446015c65352279db2015c1b7836d19553b6676c8e4f00ae489c651523582a6060276cc05717a60d942088ed8a45b1b3c33d8282a453015c9148411193e38d41b78e38a453015c9149235245a34aa91ad22906ca015c1b78c9f00ae2f3476c52338c8a1bb423d52299f72015c9148d28a4630dbc916522f80ae2f4c2ef521b81460074885860698e731cc1ba8c70a42f45c426251fb88d20d4276bccd317af0ba4099482d8a62177a3b3c01d001a164c2c8835489ef104490b413b827647ec1b28057003a003427b876717b235641b38ed71a891d9e8fd813b09ee1d9c1b28491105a0d9c5eb521797b6486a5ebc05717ae2f6c6a34c938a4a081a5edc41124552f5e02b8bdd00ae2f6c6a384111bde177a416d1fb027613dc3b3881d80ae356a3bacd530752324a3b4c80d103a0c84416476786ca015c00e800d06da0da46a18bd71dad13de09d91fb06ca015c00e800d17a6352c27b83731dae34fa27bc13b00ae353a09dd1fb00b204ec1ba837706d6485c217843b1ff63a3c2498edd02221dd43b3859d0b7e1cbc368841b07c21da424184f6a42f0dac1ba831900b2006400692171ff63a3c24980f701e63b74148813d0222420478e522d86e23f1a914c36f245104ee8fd813b0ead48ae00e800d06aa14cc1a84ed788223b5a76cc01d001a3b5e1aa83510a66486a09dc13b06ca007400c800d1dae10441aa835101ee03cc2c88533202d3b5e02c8ed906de3f9c74284931dad3b667f78e890926044476c522986f23eea8fdc05723f6328c727922786f239428fdd1fb244b0dbc911c3711cad47ee02b91faa44316fc307872ea3f747ec653521f86d2350a90ec4a30999486e00c800d01ee03cc90cc595202d1de63ba84f78bfe1de2279c4f70af613ca90bcfb91f0f0dac7d84ea19ed2084c7c34bf9805e2fe403e4d979b2e3a840a18d9e9b2f051409f8d96a42b425407f4ed782223b5a8bcc59122f1484e1c9851ca42314dc04783c4a41f0074006852f0a5a0d4a8f0c5b323c14836051801d2401482e1858386a413331c64ccc9b18fa050464c4cc7a41232040a18cc6a413051409f8c7ea40f1bcc902c19d0989480e00590db06c548062978525073547fe8f88d28a3fb015c694836d1a5947ee02b8cab06da328a8c8c5ab07b6464420151f980b2015c661836d197947de02b8ce906da338a8f2c2eb23c947d629684caa3e7126c25e507187b641c28f8c36f06ea3eb28f7c10f197937ce02c80571be53126624807ca3db015c8f58fff06f235328f5c36f06da35728f4c5350bbd479e609827a9c2343a48874df38f5e37cc7088c9f1cb7044c64b4e1180b2015c08c8cb7821632da6f9c0590f5e015c6568c9b021e33726f7c019001a03cc17780f68f5f1ebc08e8111022e37ca3d7c7af1c2204546f747af821a046c72d47878f5e405c3c351e588ca04bc0b651e38ce609f28f0c05b0a8e13da8efc2e70bbd405e1779016a3bb11942ef51db81b247543b7d14f21851d6e3b7875b06b6) (ReplayFast.packedGroup 6 0x1bbc2b345118ff61ef48ae87da84b309642889267a4ce1562938cb0924bb17fc58351fd8dc20b32288d25d0a220ba42e5927508d2311c849d1fd15e5144617485cb03e60e04938927508d2311c2ef85912152424c2ff893f160e036c288509392822c2458880db07ba424c6da451187ba100436586c50e1e417c28885e5088d49d617485cb24ea15c4808527585d2172c93281770bf60e8416a8313062a0c342c691330baa022c1e252718b9649c42348c4724e7302c4f952718b9649942348497247e31ac625526f804e005407b526d8576293a935c0d304f9499600e9264a4d30fc4015526787920e841869016a4cb028c1d0526384ba15720cac19518cd497692e8558a4c31b3437c525d8792497292fc315061a132a92ec20d00520e82063c0c70269417613184a120b9496e39886730d8e09f42b68400a4b3128c92a52578366134a849d0930e29400623a9000a4ab16bc277500186b64002697c53b1a5d494e06d80d910dd494618980270b62493e857842ca49b00ac13883f30b19492e2d68176a0c30f746d0906107fd48fe91f8176a49317fc4a0524781b6491606c885aa48717ec91fc5710bbd406e1e4855c84b3096403a838d2036023c178923f041949066e08195217d48fe00d818b04ba090280dc463025e406c22b523d86b6138a91bc7010e2a144a918c323208d096612c846308ae118c2e485750bbe08842b0522f88ae15d42e48f56a3ef0aec8b64391867a0dfa12cd1f708c60ba40ff8131072201d424b8181013a022c12c522b8e021c52911c181092d487e12d90248d1f1a3c16652118576294a907d22d080d47f62ff8af0a3f717fc58851f9832208328fbc20d004a04ca8ecc5ad0bf5096601583c500aa0964120515d857600f2867c3db219e1c528acc5910bbd302e2ff89f4817f02fc6054c358b3a30d25c6c59d1719198e2958662a26f00e491150bd86e2487a62ac46918a9426e1ed915ca04b14bc2b04d5f88ca357a673c46119cd2d6601b8b58a02f11c4908482588ca209264ac26919293e3e29390bc837b0bb40de4bf18a322fc276ec5310a4a14bc6868edd013e025c04a8d4b002a0e7a76ec5310a4a14bc686839d0736352c00a80989a1b343475380949db301340e14ed7873a0e6c1f48ebd861a105275dc39d073600a4189909b04153aae0f2855e9d4f004c1034e318bb217dc2fe857d1c2f0b6422b4d5f825e11626a5c5db0bb2348e0978d1d88ae162c81f4d0d813e34261038029073533e60ce821a99cf04bc3c34c9585ce0b72606c0a9181931ce2c484f498e3129429384cc986b0f6c8ac8b8c97f30c944264b8d87b6107a5b6c36f0ef120de81f821f208520be4f182bf116120b65c6832516d9207e0538c34903b0114812478787d2115a3b4c4af00551d9e0c882068ec701041b984bb06551a9e23582f1105906260c481d08cc7080411c46599c62327c0f08e1e8c07013c048415988e205ca01ec05900ae00f40ac91f919810a363158663034505660ac803d00b20dbc1b88e98807b0564146836b06de0dc401e8ff0881b11b420a43b182a2024a146c03d247a0562115c487235d04ee1ee83fe807b00f41b2822b02b204ec02b83b10eae043440e8603051a339c02d80571a1213742178493106e10646ac428d86ca483c08683650c0610ec206921b0ece007400685df0cb20d4c251828d099919661b2810d0c0610ec90d8767013a1d8c02b8ce68c07486c3b3801d001a0d541a8922b0c06128c8ec92370b821102301c05b00ae207430184dd1a11180e41780d901ae1e1a1d8c13b02161d5a01ec3650ece08ac0ac813b00ae0074006836d0762042c32c803d06a20d4c88b843b0eb6128c9078bdd099a177c146c28d058500f609d83b1021605641b6836f0456016c02b83a30ed2325468683b31aae09146918603007a077c67c460382b20c2c02b836f06da016c686813b016e08ac69181df19f2180c3534769806e385a262c19b09890ec61d8815906da0dbc1b2876700ae207c90d8bf9192a0ee43b44bf986ca05641b6836f0ece015c00e800d06a6325490d809d001a025429a8768903f0dbc8fb43b182b20dbc5fc83b1085e47dc2498c7106da0dbc02b8d5723d60e9c20c881e98e301dc1b6836f00b6015c00d902d0a6e14a41038c711a190ec60ac822b17f20db41b783650ece028c02d8057003a10ec8fb8d0d04a6357c1d8839b0a3631c21d8c3b1003a028c885809d0ec71d8c0c04bf986ca1d9c1b7801d014601dc5fc910b001a0d441b6809d00b6015c00d91f71a1a44dc0c082f105d60814638c24b1a392fe61b2922b003a0034816835097af114c09a422785a2089a18ec36b1fe108ae02b822b23fa34aa115d23102b1088e20c810082b30c740ac8fbb06f23ee20acc13b063a0564111805b04563d541228f9a8457016c1bc8f53048a3e62111cbd70456088a5ebc365241e1de676c837506ee3ff23a7c1df0999088e24a822300ae2f4c04e8059003606042ef82eb05e208140ef877906f23a3c78e8de30e9e3dea3bcc0591d223c7c7be8de50e9f043410a874e8447015c5e982230a5e08ac3b4c09d0e560602115c3650ece31ca111c365013a00340498231012a058c178922f0b2616443b3876918e1056618e81591dba0de4770415984460c741bc8159027600c45e380591d21088e0ac831d0276)) (q (ReplayFast.packedGroup 6 0x27bc4e789e913c612842d483db06b6143438a86d50dea1c0420f82ab09d10b3e96382cea5971284964c2630b52183a963c46325364aea962c25f0ac148f6250853b24794b0e2b5850ca12f134c266834b212d4b06131827aa57f45c414152bb892e4aec91152bd8e9e170a95dc0b10ac14ae606c885ca537172c175812f25354a4624b81752522101c200832307b62b4c2198afca5231b2c36786f70caa4a4442652b781b60a0c90786790632194c1e2807702994a863298718a2a345448ea5291829a0c6403b83c4a337097c0524d09a52227d24aec4ff2359113e2d685f6859f113c4ae92a1059e3424577838115d6262c524819d04c643cc33b827b056e0aec36c8af09a134a844f382cf889e257468482cf256e24f46848381257224e449f8911126212742d6819d0bee2fe429c919aa57324e448890e9926243a449252b7922a34262e5846505d6348c91f8eba859f25748d7844f07020b3c6848ae1132a2c345898325033a01e424d91a1875e468426152b3961a2b844ca845f25530c9403c92aa9a13113c4ae82cf01b60e049548d0925664ad624e8ae3148e26242d68263033a17dc1408539237619da959c32521e61b2c20350f3893a1c3c8794d0992ba113c16780db15ba264403c813d00ea342470b839b005200740138015014a070c04c80f91ace35ac10892af84be35b2956c2b70db14aa606d91af08be36bc24e8e7b064a4aac03c899312f613e48fb91710acd39ee56f8a47131213e48fb819d22e536be06d8a4f13222b7458582630b3e47dc03c84a10ce219e430786531cf50b3e8d78381059e369e5038975145628bc192807909360ebc35986ef0d9212f427c84fb146627f421b904714390b3e8d783811716369c24e8daf064a0b3c03c83af0d621c34879d28d0a190b3e2e582cf12ed36be2e582cf1411369e2e58a2d059f163c70b85ad23b20e6c22f8313062a311c167858c971727944f6896f13de01e419284f9075e46842b3495da1e6348c4ae8933254225744f38da7171536a602680989b4f43cc691844f0b96424c4c58e1715ae2bac22f839b00f206746238029002a0c4c04c81c308ae36bc16985e91b4d2e2e4ae844f21e625b44f38d2316ae2e544d78b8b00f206745c58b571c2e0e6c0148015061a02640e18da916e70c8421f8b3692db16ec849495da1e6348c5b9893d2542113c8798d2316e624549548911070224c44ae8939093a06741928e1717f20e6c3788029002a0c3438681c31e2e1794286495d926225b44b1819d064a2fe437c84350d9a411c4ae52a99a464922874c19d04c6429e15d8e27a1d22fe2710c263057609ea691c46505d6348a5b9d2a1089e389c4f880db027a0e048538b73132a01e4586832508be4aaa5b9c44f13122d9c5b9845f1c41470e18991c29c4f4a84713529da43a490e27981d30abd389e22f844f253a4abc95683812552036c09e8e2700f2490c955831f25632c3c21f8acc9c4f2b74710c19d250a113c2e58ae31c2e311c1cd8029002a0c4c07c81c308ae389c16985e91c414abe22f92ad0702113c94e92a901b604f494292af00f2490c9558bbf063e10fc5a252af96ea2dac0ce8e17073600a400a830d01f2070c7118323087e2caa956c45f089e4a741c092a91312036c09e92ad13220c9495752a3a54609f2957d285089e172c4cb8e17188e0e6c00a8313061a03e422b8e4905a617a471e52ad889e2662955c0db075e1acc35c86c90caa101473dce7b07b2047c22b52a98bfe4a9e9528ae500f22c44921c19d064a490a952c5ff13314a8e9458678a53b4a74950d25f1c2e0e6a94fc4a10a76143294ec45f089e172c1c09273188e27b424e89e5064a25bc03c83af0d621c3428685390e51343603c83ae8ebf1d7c7538d0d05d604bc07b8170a537115c94cc5750bbd4a1e33d8280a24325dc5168a0900f20c941ac8db4a1e7113c684ce171a113aa601482069c2f0f242ac475f804a081a227c2e90b9601d43af8e171d52311c22782e10606492c1cd801d21e53aa6174875f1c2e172c8908ea921254486174875f1c2e172c8908ea92151448617491210b963aa4943471785621c5c8b65293a2e20a02943c2e924e64a1c2c8929301b64a5e924893ea5274a5c5719293161d4a5e2ff8ae516224a4e192929317f24a5637c86fb0cf61b34947d28f05014a4e0cd825b04713aa603a845f247e0e6c00e825d1d5208f2948c53b13dd4a3e2b68404a51b14e42ac528b8d9a101a921cbf923420eba70bd2432516385c8495243a4864a2e2c79286a487490c2c89286a4874a2c70bc2e90b96117c94392430aea385a945d0a903e61d7c890838124e64354571893f01b64a2c58750d58bfe49cc572894116220c9406d90d51b694a2e6da832521ab435438a52898a720bd42fe4e1d903e0902705ce0b1c3a05046bf528788be3d5a942c3f70262115a93bc25b0ac148be1929046a2431194097922e8ebf0ba423182591a460b8a1dac3c90aa90b8e12c82e9076a09643af8f570aee125c171927703010ed61da91208ebf096403a838d08c61d7a941c32320c1448612d823c8ebf0ba424b875f04ba44840524f578b963d5a940c5c50b6a163293fc25b0ab949f6110855ca4f7039401550018a76400293cc475088d3af603a802b01e23af293bc135013e009c1d04f8388da0d247c152758e2a) (q (ReplayFast.packedGroup 6 0x14c45c346b98a5a1ae2481c0a50a5e4b1247fc5dd07890b3e238907684b314bc0a492650b9601d417482e304b248fc12e42ab864a41820a6c149029a17642ed85311dba14b4297839d073e0f240148027002a0c5418681c3040e39ec21f9255086a03dc15582cf120623fc71889a1033a26f443f89b501b211d472449a19dde093c78d48ff97562d9c5ce8bb516820c7c47f4903944a28ac5178a1d13fa38c447fc47506b63f9a167c39f002a00a40e182cf14690aae0a4814d0a5e0e7c00a8027073a39ec07b85d9087e10d418a83c924aa14c4014852d03860c3476e85db05560b3c47f8903033a314c56d8ad915be400456249038a5e0e7c18a839d079249542dd853107022624192918c91ff05240a685d90bb614c476e852d0a5e0e7c00a802903860e7473d843f086a009c07b82ab059e0c541e4925515ee2b34585900116010b3e1cf8315073a0f2492a8029040e0c3401383811342240c0ce88ff023e05c416748ff934e0c948308e2301b223fa4d3cb6325062caa481cb6b01b2240a4d0c9c7134e26e444189cb13420c941ad80d91c850aae297839d073e10d418a83c924aa10fc1c08d09055539ee0a681490a5e1764298839f0052005429681c3061a009c76e85db1cf649cc2ff8b0f15c6265c192819d01ee230406c8e229cf70e7c0148207002a009c1c08b11059e49c407b8171023e41841928ae498a70c9478d85e51e2d05360a4814d0b9624440a4814d0b1e3d5c1718c529c630c941918b26829b0534854491f81b210020a6c1490b9605342c7891f08d23d5c4884c1f87ba0c8c1ff49318b96471a171c47105c505360a486b9029a05244988c1f08d2377624b8e171b5d307e1cf8029002a0c340e192731bba172c49f899715c6307c5874ddd8bfe172c94b899915ca2c4460fc2eb08d60c940ce8c1f0bbd24c60a68149070249c41ee929724ce37745718931161d37762ff8b1112622b926d7d26500ea0e846258015015246f40484da7945a289c50483dd1261352e08f81f3207d347619290e092630c9487986cb07fd09661718259232d053668e814d0292172c85489119c2e24441ce414d8292053435cd25f1c2e0e820a6c91f1a3a053449881490b9611a435c80db161e265c0ce92908d731ae424b4d1d827a05241718c53873a2e1e12d901a96d72dac5d08bb9168a0d6c18f8e42829b24c40a485bb170e314c06d927107ba11a424b817508021b3c32a814d00ee385c6254c538bfe0e041cf925f254d2e1e2dd813d02920e0417482e3073a0e7c80d8027062a0c3416781f3043e134486a4b53840e0b7235cc4691c2e311c1d086b9189526ae09a903e926304f40a485cb123e0b8c498495381ae2252498d2731223385c488491f8292385c1ce49198ae215cc27749118742312c2348497188e1ae600a8c0c859f04d418182e082930b3c2e985d90a6214b429781490d7224c48d789e715e21d7e4c58aeb15da29240ce84f904c60aec70846b982920b3c297852d1dba14c43af86b9122226ac5c98b5312a62e1c03c85ff172210fc1a78b3501ea43241908d7292230b3c298852f0ebe052449986b9059e05241c08911093a24640ce891f00f246841908c39a1262ef621f8ac6923f14bc56b49198a62262a488c52d15d51ae616785310a5e1d7c0a4852d1dba0e044b98a01142a246450c8a1100f212742ff8a17087e0d3c4fc8321075e377435885e523310526167852f0a5a14c41c08149235e25d435c8911256624f2488cda7123d1ae616785310a5e05244ba85d90ba624c429686b9177a244449f90e9127125d62ec8d4b1d760f247184911a41a01d4298897512212ef69068075122a25d62ec8d4b1e8638c235cc149059e17642e9852f126246bc942852d0a620e0435c80db12ea2ef458792a925692ef606d8daf093a4aa473d497598a60fbc2da924e8d7346bc297852d0a62176c2ec897517162824516912100f20c940f983af1a3a1ae408f8c3892eb2e2c4bb49318b9616b48ec924b0bee0e6c8df831308ae0b5c2c6489183e636d20a4c2cf0a5e3b7429883810ebe052449e852f0bb22244498897525522b824bac52f0a5a17645b38bbd00f217fc9558bbb063e10fc5a049318a622652448c52f0a5a14c45038a35145625d403c83250bfe28cc21f834f01ea224406b8d7282930b3c298852f0ebe05249638931256206741928bf9259e1be437d86cd0cf6491494752b1859e14c4297875f0a5a24e44988149258e0b3c29685d9070201e4955831f25a217fc95852d58dd61a92968c2cf0a5a2c42498c2cf0a6214bc3af893102924b1c167852f0a5a4b4456e819d259e0c8c96a85ff15c54b5629792d3887e2b12968c52f15c94b3e06d929510994b1e16785310a5e1d7c9638910a59b036494552c7a58e4b34192849d059e14c4297875f02920e0406d92cf0bfe14bc2968531132e10fc1a780f5080e392436585e523754b3e167853113314b3616785310a5e2622963c2cf0a6214b44c8518d893a14c44c98997253e10fc38a89870dde4632945d28b0df1052616785310a5e1d7c48a8381059e17642ed852d258e27b4966832500f20ebc35886b90e1a19546da81f31a3a047c0a481750bb2125a966c52f13c94b1e167853112dd1d7e2ec875f1a95314e06d8997132625ec4c691f70b3e12841318c5289d3066c18c920e8557) (ReplayFast.packedGroup 6 0xc8c591534588d63d0c2fb42ab87ba0aaa9a1c3dd07c22dea9a0c03d0fb54ba66ee85f892eb0bac800846b025e120c38c8d5f2536006c4ba904f25d20292991d1b9201d32563b38c94a6234c4413d5293833a4a4c4264769a51e493a256c5b70b1a12b43b44c0f8a5e303a257c59f2645073e25781cf09e94cfe09782dea67b11cc2fe533b866a105299cc6c30cbd4cde175812f24a94836239920ca5ef1bbc33a828304f6034c2b592f708294a0e0d39282889721341c186f120be112a99ac1a7036a00aa0a4c52f02920eec999c4730702111a998c2630b4a1c02997c52f07894cb6192928b17f14cae86883cea653151c2ac5327a63a2b7a93ad27525e54c9615e88b4a647098c15d860f22fe12e4397827b097616fa8f3c2630576479a990d2ff0db94c7e2d5917ea5f31bcc3638e0f25f2100298ec52f12614c6e2d59066a6330e046da514fa29e101298bc5ab04c61c9a98ac26305724542989c19d064a2fe498786f8a62345c4426530f8d9a04ea986c19d255b098c24e83db0b5615bc33d92aca617498442653099c5a0eb2609ca4715b227942d583e104c6304c97052f58b964bd230cc6190de14ace2d592b2934f269c5fc52ada55a09ea5dac27d176a107213fc0d904fd04ae175802502554c1e1759254a1eb01d487a530584be157a981c26305724c0606c827ca5ff098c2d58700a5fb4474083802504e21c6297dc47125e94be6069819b05354bde18c84c293ab168c2d289d4a5eb14bc62352f3893a143a533c19d0436299c141513d8b9644f438c52f18cde1bea977c19d23254bb61378206a5d712742508b0aa5d312341c684589b433684973d1b90a190fe601483f8a5cb10149308566a5c713ec887514d88de04bc8a652e19166262452382b925bf067496052dd8dda002a96dc32313ed418616086d891230e0c192813b20c21b2c08f870f112240fa968c5cb0e3240fc01292d0a5b3158496bc1e106fd4b4601483f9227d4b3e19289fca58f004c012926aa0ab098c1ee9054a57f05b40b7804b01ed4aee06c920ea56f293458189eb15ea43a413192b58b4e4ace1ed917ea56314b4955d0bb099937762e58ddca55314e4239844ea54f032c083529187e24a02947c3c707394a0e1038303192949e607481c1053549ae07b915ca4cf45740278170a4cb11cc2868539089d204e01e8812a4bf15fc2e1525586060b7a8a8c0d922a1494610a83aea48b0c0c82b523f878e0e6a911c31f208d483629c85f6a40f152c2ac51c78a5a48728ccc57f0bf1463629684d2a2fb1cc42df515d82da05c40548094a2430f7480750f3802600a41a850e995960c7c56d50d58372134a864c82f15a541de71188848f4300f43d0505d80e2005c76e501380360292800c07100421c62711ce171c4505260a483ba9fcf1664544c59f0b362a2278dc39d078e0f242274f178b3e16744ea4eef81fa223276ec2df05c201cc75d43e787ce4a0275ec2eb1d7600ac095c12b0e313aee1378271005539ee038806f02e139262cf859d1495388e7118a549c8723dc1c188d69c470ae44604e1785760afc44b4ddd85ba2fc42c647c98f92457440d4daf87b215b493584149b4f14b46234c5387c249e261cd0a106fd2ed633986d297570c341cf4ba7a40e1cc2488c5311ead1ae60a485930b9601d4488926508ce125c35c839d073e00a4013801506260c3475e841505d6053c2ef85310e32415c181857f02ed2e76013801501e11c6e02580ab01211c66103903e8d7311b4297859312623d5c35c46f58b120b7235cc46d0a5e125c37a8dae8d6f1c6c38c86550d6e1ae25c5d0130b7d2e1e25481a909992dae572807913312d9e2cc859b16dd24460a48ce707d2118494289110a5e4aea515d2bf1099244637a839b0052007400a8ebc8deb027c91146b980f20ebc0a5831901a61052171c7150dea139212cc46107d201540288414829b14b492f414982920534577414985c61ae412c81490a5e172c48842e38d7214bc12c858f05c63d5a4d4c52d0ab11ae60a4839d04b2492c1cf8315079249540a6925118722ba45798aed20022b9a155c3e1135109660a68149055628ac57886b9029a292413191af15da128415d814915d613e45b382590ebd2d9e2cf8ae9073a05dc2da8ae715170f849104a358e5e16fa515c14d2125268618182dc9207096c12042ab93ce05360a486b9029a052493280750556492c481839c85570aac0a681490b962684297825908d2125c0ba8daf247e0bac4f88b19132a2c3449e9211033a4ada4d0c2ab029a46bc0a4839d02ee165c2da89a113e228ac9088995161a2c4c5828a53033a126c1ee826323cd28ae5d38bc115162eec5b883db093628961319180855705340a48a250d720aaa512c1490b96492c1ce852f04b22442155c149029a0aac297846904b237724fec9a70acd271e1ed89bd864646b44d3d17d0df10aae0a4814d235e0e041ce839f079205dc0148015061a1c742bf8597134e070c10382ab1c2e176c81f811f137a27f44e38b0693fb368483086dd064a1b2456c91d51165271e581898f15b613e40ce83251e3126f65858b01149e0f7482e8da09357177423589aa93730f744dac3db17310aae0bb857f136a176c81f811f055526d68d785cb136a369c5c58914855727b44f582ab13c926d6175846b247d269e0a489a1873a))))) (q (q (q (ReplayFast.packedGroup 6 0x282451989db144e0c9424e83dd22fe16ac2d48a1f045628c2155c0d91181020e21a80830f4215fc401843f04c22094155844b160a38c409d86cf0cf6170c15b827b04fa067406c887e8897200c3d08083104a09a441482ab07ba0bac235826904e220fc22587b3023e49123d9c999131a25ec8c88870889712740ce8611064a304a155c2ab023e0bac235826904e220fc92242ab904a2ba413489c115cd020e15588030b16052478d82eb08d6172c62387a1087e0d3c13482710b1209843d9883f257e047c16b868320d2476483285390aae11cc18b86d9056e112c40980a51d76020c03380b2889710fc22583dd07b61edc95689b08897127421f844b1b420e0c8338ad88897127421f92b68557162c0a487a110062ba43d982ab16f20f8440642ab8f420bac2358803087e09a413887b3257e0b5c8ec847305d611ac1348271257e047c2c5814915d220341f082ab169e2cb40ce844a901b162c0a48ae904d209c423582eb257e047c40647b385d611ac1388269107e15fc249885523b2003416b926a8f4309a44f88803087e0d3c3d0882504d2098424e87b310520f744b989d522fe0c9496d4973941628844ee8835864a4c7a412c26904e2162c23582eb025e42c422d84810736005493547b384d2279a3d0c26904e215fc130858b08d60bac97681491e361e845038a1d0f6a28543d989d9064a0f6c2d5917f093628bc341885505ae4afa3d0c58b029210fc1348261093a209441a86d912e60adc3d0497387ba09a424e857f087e0bac2358271107e215495f811f05ae41a48ec853908e636841c19067140521562499344907f003c07b8e7a906b286c4eb87b72565209624e8a01141a274c4b98a0f13f216ac1c183e10642183c7ba86f10d6228a2401c5772639052624190b081130bac8008089086a052442a846b135e42a20a4c8350112052421a8433104a0bac502882505d64004243871d0b6a20fc1ee8891100520fe235883f1e8528165029270906b022421a82eb200220d48494a29a4a2213241ac835144b11ac4d7c4871e861c72412c47f104905260448435029242a44cb8149266e424c29785cb243249c4939819d086618441918ad28c234c2c09d414985d6400424385b5086a1fec9a240898292022430882eb21264cdc9388a05215123ae175846b025e4b1c38c444b8642112a308c611260e04bc08f843f160a23ac718813b0d8a417c57d83e1089211d458d48eb91d62e4a308d307025e0bac308882916e64c1c08f82eb07c226bc23a89c11122112436e86c902760c8c96949c187c220344f349af87c24c1c08f82eb135e269e4488ae490532bd424e882915d20f6c2d18adb149a28944f5482996c627045c18a29064a0f6c0ce89a68c234c1c097811f05d620a45ab843f0c222dce573889115b11846175847507c2184444890668c2311d41f0861114912d5e1758ae915b60b0414b829501a6066c996482985d604ac9838107025e20a45ab8b7d11222d725abd307023e0bac1f089af1122238453583e1023e11ac98d80fd08e610fc24b834f1656053c191829b052e27f474481e306f232ea4d7c9af16ae2e6480786dd0dde2dcc426482996c62e6c5c1832507b60ffc36586f717f2066c414408982924bd4044485987b616ac07e931b083a047c369816d0d8e462a044c2eb200211ac2e588590a5e4c7490c929b25a2022493892730ff6265c57e847525fe067480090432062308a94dc52f05d604bc94d801b0e312fbe2d185a514f121662e589cd10b214bc90c8a37033a4a6c968808910b214bc2e59219263a0bac800846b17de4bfe0a89031092d4b46297902d0d720f1c6254bef946e2e5409582eb20861c64009890f01ee03645f7529b88d60bac097929b207e413c240874091d72de45388eef11d5464623a931a9ddf11d41f0931a9733066c0ce8a1910530b0414a4675813e123a0a4c2eb029216b433a8b990b5a4d4a33ac5712639052617581490cea20a45cccaf1163228164488ae290670c8c594482992ea0bac8008bb1170226fc41f8b9916c212741ed832507fe1b2c37b84c303360674513829b14fe034c47e80fd268a11cc8c8467592ea0bac800858f25a2047c50288331dde2034986934508e6112436e86750d9204ec19292e0901b2b5c5778a4915ce403c24e9320900746bc9a28829100620349a7506788921b74364813b0646296498d88c4906720cc777c3dd07c22b9a419c2eb087e0d3c4ba858f25a2047c88e8f1b200220cc77787f714a62bec9a285ab20ce22fa777c2eb11224d2a419c43f15ae20cc5248ae7158e0e0c19093491d0d28164ba8eef14094ab60ce93109ddf2c14574898f033a4ab2502c2eb12ea40048308a051436283c3d489d7064a16ac1ed934507fe11cc36286d11dde10723dbc325268d052697a8148859f4d1424480a5011246da0a4c2eb20024d4c9a1931d0b2a174c167846b15e22c6457e849d14aa16ac13192ff22fe1b7418c8148859f285c3db9351023e4d1423984490dba1b2409d8319059e40c29a9c975160d4d46175903f209e1d042449344a5eb0bac23592f4a61b1e3c3fb87bd261a1f9a9a7c4fb13f94ab652692ad15e94d36175900108d60a5c14d81df0abe17bc7a1506788e6419a419cb79106629c49a285ab08e6419c475534ba0c22792308c5ab0c224d2607e88b4a68f) (ReplayFast.packedGroup 6 0xe2c81a44af8f921e72137d21704f505267448cbb06de3a12095c5ab07c20e0c23a86130111020e257858b04de04ac041859305d610e421792fd263a05244d38e1710fe39243db8ad1132a2b8427f8321174e16fa3dbce4905d64bf42dd82c3093a25d43db8835182639c447589af9592291407e88b08f6f1fb43db414985d604bc3d281492489269e42c85bb058627c44f589cf110a27a441a897501fa39c24bad28f0d7125ce52988bf01fa2bea41ac49d0706304a257c4af0106164c98e826f0b7610e421788350bfe42a44618aff15ca2b5424e82bf0b3a23ae27f8b8b234d21fe2dd8e170bfe42a452b899915aa098c27f92ee906b020c2178439095e164c98e826f1c2e20d472485bf0e621bcc33992e110fe2b444ca8321240921fe24e91a710fd1ede3db898e90ff261c4198a44906b020c21c826f095e385c9a082eb200213e427f87b3159d12be041826f0b7604ac9398593263a12bc1759001085e3c5c21c879d10b221fc2df87310de627c441a89e3112312748d3487f89f213fc3d989fa90b316ec83b82bd139d20360f988588be304bc22d44af85d60fa40978719005211ac67383cda202116a137c5cb08d6020c2c982eb0bbe4c741e6843b025610bc21c8825095e162c13088eb04de105418c85f113e6203408f887f262242a243fc19d136e26fc4e6897f1dde2202406c46b05d60b8444881708be304bc889426f91d612bc137812b010610ec175842f0ff611ac1e6880d10fe0abc24b848f078e17c243fc2eb029e081c170480d825e1e9443f44af81060bac2178593263a0f344b984af025e0c0c16e89751d4e20324bac2eb02560f340418439085e10ec2c9931d12e612bc42a830305ba209416192fd02fe0544753813d00da081c014818b06a6369470f8e631e0a3c04677810d211925ce0958083087620941e6842f08d60bac20588eb05ba27cc42a92f70e2a42a43b381f30106164c2e592f30a7213cc10385b9227d23ae1e6830290ff0bac82b48598702144a42ac9f3033a265a257c46b05d61c64009915c879b172c23580830b260bac2ef812b087210ec3fd82c3263a0f342c5857f04de052410384af0d0617ec2fc82e103a21224249855700e20e742f88173239e3b640f345f18b12162c07584110be112be1e6857f010610ec23587fb05d60b5c2578e7b10aa05b2257c3cd04de15fc103858b029216240418593263a04ac21d846b104a0b0c3fd82eb0b96177c0758411038612bc2448493073a0abc2f8c3171d7512be9a285f70f321ee42ab819d0be10f360418593263a04ac21d846b104a0b0c21c87fb05d6172c2ef9001079a0b7442c84af092605cc8e78891082a21fc0c58ed89123013c754835290ff15f42fc855703e112be4ba8593263a0bac800885909120e7416e876705be10ec075840b08220554974857b0bde0c5c75e818b2026097c43f84af1122310c47583a9074e3ec2475c9a5033a2822448cf8d048a3cf243fcf89048a3cd242cc46b1e950f36041812b05d610ec3fd83cd2356122439a9305226517c677b82431dd90f36175900110aa124c77585f10d720f32412ce2313e5205e24e850c90270f2487a44b983de1c440f444af9dce091477b412b810612e4175826901da0a5c14d81a7036a164c15b812b200211ac2e58439268212ba406c46b02e6025436dc675092d12e6175826901da4a0c14d44afa66a402c20a934d06210b3e01e8816811311d40444083810616ec167858b04d212bc8548aef029212e2257c2cf04d215dc1308083093a1b6c98e880d102620941ee84af12f64c4c5234825931e293456d819d214d204e4f589cf13ca0f742cf9180901b15dc98e88248db7127416782690b16020c2dd90930fca052440642cf810616ec16790a9059e020c95282cf0106204c43f86db0b7611ac17585ff24e249cc42c819d0a5e184418c832307762b5435c8433213921fe2ca931d05d64cdc42cc5bb0bfe269c9384813859e25b404146dba53623aa167c08312ea1b6c40982cf097327c4582899514a60674908826307ba167c13d867909724c3a167c6db12ea0b3c4b7898f12f60f7425742cf92ea0bac80087b707ba224441a84af0f7a0b3c52344af893a12ba41ac9e50f3a0b3a3dbc9eb149a1edc15d883384c64bba409caef01060bac80089750db6127440642cfa63a14bc2b882ce901b279c574898b0fc606745128ae70b3a0f848f38a488db7165498e897505d6400423586db101a2c143fb8ae114a60c942cf813b0d9a1ce441485bf09f213fc5898ad1235e10cc239848915f6204c45f4829857a22fa406c2eb0b2a4c744ba9001101a0f744488a470b3e20a497c87310b7e0af445948298b2a4c743ef846b05d613e427f9327158a46bc219847309122b6445988139dd62162406d31d0fd62b6c19287b713fa289422548038b6a4d123dbc7eb09f21ecc58146db8b2a4c745748aef0fc62b5c524859f264a1b6c39885bf09f22bb43d9d1af0a8e12248cd855e8db70e0c24e82eb0de61b6c38991a71b6a2b1c0f98433207e2b9c08f914a88970f741ed8af481130f8482540838112020c22547a1864a20ca225c577263a09a4138857f04c2162c225882515e249cc58c92710f42265a225c14915e2112c58c87b3090e493a3d9c49d160e0f743d089b7134a20d44bf47a1833a18441928ae28897)) (q (ReplayFast.packedGroup 6 0x45960db91c6a2b306dc25182950bb613328a9c3c7073113c625584f0a1db43b42e1514b872e1152800c49d0dee1c3c80084be80ab015462146e18dc21122894c4e109b63eea889c3a50ec5442e185835c8a3b421410281990a394406252851ea1eb150c28f478788c21e1a869c75705721ef2853c69906552ff62bf857d025e42c41758bfc89cb072c2725077825e0b7e17582dea0d3146c1cd506787b6106a832c34123e94176086810b19d1415e132860ea0970d041bf501384c2183a800d2f3033607cc11c4f8d8b261634205829a9ee314b41a091a29e0b042c5fc4bef8a4a2fba31bc08f0c6d17c623285f0981f11b46074eff8a5a4352776c2ef24f13af62e291789a5f14d492b466385d2198a677c45f1dfd04b6232812c835714d40d543bf85ce34ba1dec3bf0bb20ef201ac375006a01823e9c11123a60dbc32090d3000e00043e94cdd84b606bc0f8451188be144265dc5470abd2f36029904501e52ece06a90c2973301140364b9385da06bc14a4b7d8a5a4ca25b9c4cb170e0cca506c0db218527ee17685de921b014c1a848af84da0a5a44ac54b014919461ee80d70802194483a45118906125a242c5550ab10aae027805302d105362c8852d029a0bbc0db8510829b0534238889505560d1c24248958a5a15645ed84cb077612941da44858a5a05342c884410ac2097c2ac9169014a12141e491ab205a058450643c380de01d41e1482580e201d422d481393d60aec526434b8a5a0d2c86a466785d60c0c82e414d8a5a16440a682f1036614462668581106912be12f90308813029c04a4339894e0ce4265414d859e05321cac4d3099a129c1a842cf904a388c42c42ab8a221e720a6c14d215906e6296834d21a905360dc852d029a48740ef81d303c206a40cd825f17b64504155834d0672128c1ca8f8d0812104421784f50afe0bfc44a815309260424068872916e640e440982cf0cce12bc4008eea859f17fc1678eeb16fa1dda0dcc52d029a48740f081df179a0aac237915882af17fc400414d9f1a0e54155846f0a5a164417f88af037206a40f081d303be2f3441a890d0996161c2538415085e03940839039029a15540ab89fb059e199c0158b9916fb20ec41588410f8e04ac42b49fb8bfe12bc400802a921b22bc26382ab067207840ef8bcd0a5a164441a825f0372074c0d4819b1f1a0e548428411012a2f3417f842f112a16e40848409092616343948b7304c2204c48689b1933242a49388aa314ae3dc4572490d8bfe27cc13d86770e1e3c1485448af84be0aac29684d3099a0d3425481d1058601b40f6439584be0aac7c6852d094a13345d98b7d072a4d043d280a4855714b42b0852d0556132c2c085911f1a3af486a8bdb09a6066c41a846b04be02540ef81e1115e05742208729092e12142aa48af88d622540a984411dfe22bc77689fa912b05a4601889489db13b42c6490987ba1012457c8af121a42a4939909319ba128406c8908921b42a42ff84a1162922be5c988ae855740040cd8319055622be4d89272855717fc57892730556337244ac169193e047c67785ff115e24344418cbb112940062968591243a13342c085890af612a41f181d100920b0c0f64ebd8a5a12948788ebc9f1b16442968b62940f0d3450341ab895206ac2664f89a3f213c42a0820c9f0b05cc0b780c122513d8602980f69e9716042ef4f458796155278bc4a91d4d3c1e106823e9e0b2c544cb8aa10a7612848b24ed985de05cc0b780e31db13c060fc82189dff11fc8814efb9e0e374410a8f6c99bb49cc9079092996f17fc4614c9f8f5e337465b8c9e82af0fa422d815708293bce33d8eef8e7616fa776c5ff15e22b4c18f8ae297df150428f4bb397de44d45d94ed980e200aa5f5cbeb09e53af65be8c709d5301c4039903e9b5b36b477d82131de53a9e29684cc9b6f3d8477682171b6d39c650d855e988701d462149758736129c878412d825a25d20a6c14d0735398e0fc82c89c63128429d91449c3f3e146e382171dfd368602a84ca98cb00ec6324d098316082a5d9cb7d1a122eca697c269052d3426296854520363e3a677c8ad1216224c4408cbb83f24902621c30d0055308e1cf84a7061a1342609c26522a52fe605b810097df1294296851f0a4615145d9c14d07312e9e0558a1c946728cc4bb4b9ba2160412189c31307312e6646989071a5e242a5c9c5ff15c62c1c56989f315422c54578831f04ca16841ee917e970711d457e4b7d894a14b4291818b145d2de623283f7025a0f345b9c465134e115c1cd812d207126d69a189b517012d8e2e582eb10692a3e05585608ccf2a3c5e18b7517660e0c3334b57954607e458d4a3393c207e45194b4f9ffe47ac8034a3186da0de46944a2f840a148a514c4cd0b12129c254829b144b038c0154a2184d609b40154a0785de0ce45034a1d8aba286e04f8554942b330c20c8d4e941b181c41a4a0781da281a505caa105f22952503d19f053609ac0154a0594a614ec5284a039a1227c2500c0ed053927ee56a8ae5063e2bca4ecc08f22ed27564618b1d057e27d24e9ca9505f229224e0c0c3018a16324dfc59917dd26c646192bb15e518de2388636934f119422a499585f23d124bac3f708ad23ae4f5847513d121fe29582f10b8e20d623585de8f9342c46af87b787ea0e6a309d02d1896) (q (ReplayFast.packedGroup 6 0x1e4c23e86e509ba1fd2372c02103a201cc67e83030dc911f601081d100ea01cc23e87c51a0e2f4c68784d9201a213a3e2c01f09ba21443e287d5082e041c03a80731b3a1dc442780fd198a32ca3eac4dd0046003c0398839086e10c4408835506d2092c68a447d8046003c23e84dd10a21f5441c8437086220441aa90bc8fab13743e2801f00e6105c083877101fa092c659447d8042074400f847d215e32c223ec02103a201cc67e85e108fa342c2fa86e5849a340223ec071199601d4683830b0046003c20c844508fa1b9c37286a10d5a0d741c3836506d20e8c1a98d028f9f01d40398c6c877b3d9401081d1014201cc2848555077a1f3c5e984dd0f8a214c17c87d497a733f42858d0e8f9f344c2858d3c877b00840e880751a6a32fc6838f51055a1f12081c14102f100e6081803906050b1e2088354820700e43c980730ffa3d9464182c70206093465942c7990632243d287cf058e01cc03a8d1900de321c011800f087e0d541de8d14858f32243d2807500de008c0078071058e31fc66a843f06aa33441dec3bd217a2f4a3e7cc890f4a01d4011800f00e601c421f845f06aa116c2c590bd05ca1f3a644c0a120a5040e7b28c8300e6040c1268d1a820701d40398103049a34623c6c43b06a9040e26a824d21321a8c3748641083201cc0388ccd01761114081878d05f211f2641c0751a6a01bc6458023001e10fc21d8355217a34c41de8bd38752201201cc0390d052f4634290c0807300e4424c6d90ff91d46039807105ce439201cc7931092135400f807300720bf43a882c503aa07648578bd10bea2f4c68882491a3d2f4e0c3824f19f52f4600280710f1a061c6648cf70c3e32ba3c6c07300e233346598d1b0c3f426430f8128807301cc01c91af0bea13cc68f81d90492344201cc8490616135401c87518a8e13ca01cc06f003e01cc03881d503b242bc11b8bd1199e32246768cb50072085405d87510f1a03f49014bd180de1e4410982111905212603a806f00e6324468c884903aa33cc0ec8215046e1e42424c07300ea34641258d068f8f16cc255930a8f274d4c3c987c71a5221242ec8d04909321242d985471aa121266a68d21104a01c466980731a2e028424785b710921f6418082c71a65212603780731092162413484f503aa07646788237250521265e88bd30b1a12ac4244d218afa162c6a8873500e2334c0398d171a660b9474f47c7a6a61e4c69085d90bb63ed43e383031f6935360388cd300ea4d5a3e3c07119a601d42d987c71aa221042fa8d4c9f6b01c466980731a2e005c011800f1a663b7474fc2c70fb135460398d1700ea35246a884ef0a1612ac42b47c78b6601d40388e9f08b2116c3e385870bea13ba690d3530f2634167da88499092215a3e3c01f1a661f1c08382a71979212603a8d49109245a49ac882b26b620641908d3e8f2716bc2e180731a2e01bc68281d903aa1e4c690823719e208443a84d0580e6345c1258d048f27007c8578cbd00e6345c03781d903aa348411b8cf104221e3407e84350f254d4e011800f26a64d749af916926b20d4a9afc07500de323c6a48d3f07520ef400f882709f6201421b90af0ec21f0441080fd19794d7642484fb26b220629adc023001e20ac1ab83830f4a21029acc023001e45a4974837ea6af11646a68840a6ab354426d8d04a6a7214400f87c50ee242bc65e80fd086a20e292cc1a500e6345c03a8d491aa2142c42b9259109d425e2999096a4ef176c93b5351a146409293ec5db0a8649f487a534f8a66132a9a6c25b0a6215829a5c5c50bbd4d261c6848108a90696039807503494d1e11f80ab01254d0e17681af04714bc610e92f109854c960f09024942f4c9450b5337815a1c42993c5d30ac14c961928a08a64315ac13d531f8bfe21ba843d08709794c6e8488694a627126c9644c49a2160e9c624530f874e4332471d2fd0ab1222e445886301b6238a986cf3b1cea0ab47d4471f8b260bc438f530b8a9a13ba626c01318994c1e0258098a5ff06cc29a84cca5fb0f2c61d4d5f8726357a97ac2c303d14bb64c98b1303f22a72974c35708720d4a970c5930b9211842ef52db88be11ac09a440980861022969cb9b061a041230cc3dd093a0c9425e83830c31416e82383db20b54b4617c82670591458e1f0916297df12ac5f752c78a66134a95fc0c1018a115a95bc46f082931062a08c40a5673e8426e8f2ea55b230445e84f923ea22ea94dcb17153a0be45284ff9864212f27aec56d083d3d467fc8f5109b23d727fcc4dd09b63fe2702ce051ae937fe6ff8d689c0b38540a08e049bff37fc0a08e0ca50721243cc819d0f710a3601c8217051a44da93cc03300c136b61c18daca4d7008c1a941018176040292fc3c708a647226a6cd4d088a352272cce590832394292bd13f040949460178060a48b0dbc6fc52418266485e0089216a44f099c1654e5b823205d43d78e5b193d1d2e6f9874aa42f009c1a942738052009c1398310a423042c0898d6e9e833d0479982ad1f413d0615482a71e8140a602490288c5f1a6c3174f0da422137478684bb1f99484677484bb1e7d47e602280f6a3d70c3491f51018a4e4402634c39318d1479e22f848308ad478e06c91e2a347036c8b6519f84c60aec8a851918da60c6491350ed858206dc92f82950bb643b28c5c2e70535) (ReplayFast.packedGroup 6 0x15642a087db007a0adc21d800d188e37bc04e84930e6a37cc3ad87551e823a4465e83791d1d027602b91ed169e35641b88ffa801b1f6c01e82b70b8611a4248800c803b00742e182b7268100762398435013a13a429285c70afa007423490b9188e125c30a8181007a434c17787a90f4e11d43dd401d88e60036292857b014600742de83990a4610d400685612276088230ac81b100e11d440442218b5e15ec04e8019001a006c2e0843b04424b6c24a846b01e637cc3a5875b109d088629285230b8e163c6238497044206045b18a2e8b7b15f429285c708be311c22b8497013a48d2274c5250787150c2ac42af8a7226a211bc0ed046d0a0630a8280846f0bbc2378e7a824701bc038912680730f7406b8400802f00e4007823700de008400b8023024611ac76c412382461e7a01cc1230f3e08dc1578caf0f02366c3a887cd007206940de87f903f21e4201cc7510f9a01cc3ae80390f222fbc2de42afa2d213a415787510c4e1d743c887810ff21fb43f083c30f991d76037807310910f0e0fc83c2807300e43f884f90fe9189e01c807500e61e0a157c4e922d2048c11b8039003e003c03980f10f5a0abc27c8bef0f6113a68b48123046e007c00781a509d203c415744e9834a45a40de87ed0f021e443a884e90f9a16f60fc87f889d31d443f083c380ea01bc039807100f236ec6c9838302421f5a157c7ab0efa1e8c3da8383055d048e13a8237007201d400f800f09d21e94091813d01e20abc31385bd0a5e0f0c607876d09fe1d72313c4e9001e007c13a8123027a03c411b82af013601bc03880d522d210e4036884f0ec2189c1b88c988c4f189c1c188048ec300e40abc1571b3a1fe22dec03900e61dac3b083830ee606943b242af80ea01bc03888430b7a3a8c0a28d98824708dc0378071024605a43c0412389d21dc429683c3034a1e942c98275046e026c03a801f001e01cc03880f1055e2d8c3f087910eb21fb43e687f9070607e421c842f1d8e3ab403681070fd2048c68c8e6d01fa30fa3b8c4e900721fc427f84390fb913a613a823700de007c007807101ee05a427487808ecb1db45f784f90ee113a6274803900ea01cc3b28783a01a2fbc2ff803910a613e4425476589d208dc13a800f003e03dc037807102d21d4c2de8765007216ec011916925d21e14219878922621e0a3c4c06f00e2386470481411af11e16038881508822014677838310151d9601c85bb00e20d9427f8441108e45a46778827070620f2274c4e909aa09d411b806f00e2003c00f80f702d21e040d287f904ea003c00f80f700de01c40b487530b7a366c0d280a10a16382c2aa91691c021f841c187ec8b7b01d403780711086381a274c237007216f413a806f00e2003c00f80f702d21d4c3c28d9b049637fc27487651062471c85781d503ae327a274c4e90fe91e163c4878509d32f6c27491c68c4f1e9421c880a878711b41a383c288fb11ac9a542e18e1e4b0a11bc801196a00e404d807322d211f40c082371736189c17082eb0f3e1fc43f084f90fea2fbc66342e1900201d411b860722d2026c0c0847d1736189c2358cb5003e01cc038883f0b2620d42928c2f05c21f843cf8cc780ea01cc3f687f10f221f343fc819d22b533163cf82bf0eb130be04d818108d6200400f883f060608dc2c980750c0e20d42ab82fd1d5215fc617462780de01cc3134b9b801e008464542378136060423e8801001e008411b81c305e2452211bc47d22d2200465a803902ae3674039806f046e01d43f687f10fc21fe43c8879f033a36b223ec52d034a16448b48cb50072026c03a8073030211ac5b18b9b26960bc42de87ed0f9a1f843fc8791070607e47b58493215a46bc0ec847d0fe92e6e0ab80389003028404d80230b2a1d440c082ef08d6200475e852d06022e6c41a4801807217fc3f8880109f21fd424991ae996b01c403a845f09261162657c7a5002e01bc011801f001e00840798caf01ed32ce00b806f0046003c0108caf88ca3b62645c25b038532261c192e7088d321e2978558990b14dc80c4c838582461a63fc57f0b1213ba424c1af04b608da3bdc02f0a0e018c348c6910c4900e601c877b0ff920e676481111cdd20861f092c88ef7008c007843b087e31541a887dd0dcb0dc43bc42af85e20aba1decf2509ba3da201cc039077a1f043fe43bd904200e403780730042074463f8c83077a21240ef87f510721b943bd82150f211dee67884dd19d51b9668b84dd19f90ef63bd82fd0072208463f81a50142155437283bd24b11dee01c88210a5a01cc038877b0ffa0b942bf858925791dee01c85910136320c410852d16c61d4463f802103a2007c00783031092077c07881810fea01bc03980711072321426e8d1719e21dec6514c8580de01cc0388cfd19d632743bdc215198e1dea641c25b104131fe0f081e50a5a13342bd85c30ff931ce1c18dcc97a73a846e5484f9b2e381241ccc8f09ba3212410d0ad00711b9601c81a50142155401081d10dca4d523e0c52d0f810ef601c81a5077a213c372c4dd0dc91f0625185af09ea48740ea85c2807300e43e087fc902315fc63947c1801e026c21f806c8f07003c00f80f1215e01bc03887c110421e0c3b087a301fa37b23eacd67097635ca3e2c07500e215f43c9c45f08b511f603a80731ef2137479340398072)))) (q (q (ReplayFast.packedGroup 6 0x35ac352860c8a3314646b881291ad20e246b0800518fa13ac6b28111019602d40c880871ac620c439245199af204a46b483891ac2001463e84eb1aca0444418805f0c3620f490a408785b244e488c907b08ca021a094c4eb019602d41298251049635fc6b88d6b0252358c16c913920f6119404390850a860c02094c3891ac214646b78d79000a31f42758d65022218143208621025114666bc83891ac2001463e84eb1aca044428c8d6721be18943618d7d06f20f5228cc24503be35b2275c0cb016235b41218d6b048a35a41c48d61000a31f46ba84eb0c361eac20c880489d7032c896800518fa02c46b68d7506de09146b483891ac201943dd8115100d02ce05980ca844f09a48c54129904e0192065c0cb025209146b441299af2016c0658d7d002e029409484eb03a104a66be8d7509aa001463e8379019609246bf83c91aee441487d40cb9ada35f4065881b000a31f4113805900b635846b48d7506e214643e182ad055235c46b781df1ace00cc031861b2122094c0948d7e8a33089c28c805b09e61cd48d783028a33016c6b482511ae1089e11380cb9ad2074c6b380050195089e11382531afd089e00b800518fa02941e48d751aee1b8c0198d6703a635a4128824b0a3235c46b58551226a089c16c82d5106d146612883031ae100160028d6d03b635a46be8017016a028c1298251049635e46bf8d711ad614641e5881b1aea35dc6bd836d06160d7c35186e90fae11ec23b85e1088a31e46b140059af235d41228d6903ba00146b283891ac248446be836d02fa4ce41ea45198792028a276c367182113ae0c882431ad5134625284d0871302d485743058a3608320e6c5f50ce904a63d8880a819f145c1d0839b08c6115a05ac0b5019e35fc01283890a820742067c2551ae202d41c4802503a21f1c18140b5871202d46bf824f049235ac6b68767043e359c0ed8d7d019731f40e68d78816b0e2401281d1019635d41e48d7706160f2c6bd8d79071202d401380110032007c5f08bdf09aa35f41b6835f0d3e192418282c51d7604a421580cf1ac50c160658553004a08346b5824d060a35c2065c019003e009405280cb041a35ac12192ae8197007c00c8389004e00440128be117be3aec06581d1085713ac27640cb804e007c00c80111d760b141c480b5004a032c1fb80cf07e635841d08d631aee074426a8d750856187c6148d7a885747443b382e48713006400f80251ad209141258d6d1ad6192c1c4825d040d0e266b4824b1ad609446b886ed05b2009c00f801900223aec32582531afe00945f08bdf0a320e246bd87ed07e6493421580d08fdb17d43c983f7091d0e266b4824b1ad6094c6bf851b1aee14241288d710dda0b646b182c5016a1114094864f0c8e0e241858d748ddb35a412882fd1ae1192e6b482511ae21bb418082531afe0f246bb8d7506160f2c6bd8d79049635ac1288d71016a0b1416c8d630252192c35087f50fd91bb61298d7f079235dc1e58d7b049635ac1288d71016a00942f08551041a0b1416c8d63088a04a432786ed08f118c66b786311ae20bf418183bf0db20b3a41ec24d1ad6186c848800704a2091c6b48d6d03b631f45f184d521f235d2418c0330c19209e1bc8d7c90131b0c1e747cd86ce18e23dad13f04191ec620c83608ebb07646b746a5848620246b6460d83a6359a0e6c03306f21eb2002cd7d000a35d40eb87b51acd00166ba8be51ae61ec46b48d7d002e02b426e836906120d7c35086bf000a35840fe83c91af21d746bb40059ad235f426e8be51ae60da418484931af60d7c352860d0d46190400282a91ade07941228d6c800b07340028c448f6335f43d88d748f6b35e43e687b4903713746ba480b8e6a35ea404cd75016235940578c7d022235e41b7908b24f11f5e20b84190fad1eae8488be31aea13543d583608f2717d428d8793091d201e6b781d51acd028e02b80a2900b124c6bd48018622448a3fac36d1af91fb61af84dd1af91eee056912d18fa1eec3f0c03300c51f5e0838d608fab004481e47cd86121eec00b87b10f9a0f246bb875d209a444a3e6c0ad00ae0292282c50506bd1ec65f28d73061235fc1248d6d03c21ec23ddc36f06ce31f43dacbe51ae51ec626c8d730faa0da488f8505a5aa14123d7c6bf07a91eb684580628f570dc46be47a9a18e43023d3c4930859021e178808702e51e8e298825b26851e4652782f915351e364bd898305f226623c4c18903e11e165058b1c8f072bc449f80db13e51df62de88ee8ef30f84644477388e20eea3b8d1311c8d1db63b68e53075235e23b6c3ab074a35da3b5c82d176d1d9619283db25c91d8602580f88ebb0e941e8475b973608fa3aac75509b6137463b4755987a136461844f18b5e1504278474b800e0d72313c86912a2036448e461586e21dea2ded25312a6248a2a2c19d13d512460ec855a85a70334099403d833a2662006c525007a15642a28561001a1f748cd422185a60c0204ec7af193e396c64d810f195900f604e84910079027604e8221217a12bc7f8836b1ab512be1b783671a8d027604e800d0a4a15642a285610442353c3bc919b0923003c01181a50f19088629285590a8a158400680af00da003c05240a3815e029204ec017007b14942b0800d095d0076009802906a9003629285c700ae016402d8435003a) (ReplayFast.packedGroup 6 0x28546ae4ca199e634940878ca099e7043408a8e3299db37d4737811b1971018e0318c7700620012675c9ab092d33561e4906896cb04c41fb80d085af01cc81742d385ae0b4a5a8cb2516a20c8c5b24cd3a0e616fa4fec4f913f930662c98c18999f1ae46224ccd85523a02665cfcb22523cea663d26d13d9304e17681af053906fe2348561078202ac1dd41ab8a6a06fc0d5833297a3162c1f583ed266a1462301c325251619321ddc3c10c060eea5cecb9d1dad286604f8180941b13ec24d8ff8941716a48bf49579de6430a446c00f24d51e063c080d50eb11ea649780d511611df612d90ac837f06fc26545bd8b7a1df44ab80d514311dbe0f98bee837f3d6c0df84d28dc304841ee86e1244d190e496894105f22492316c62d11ca036c44646318ede41b22f4c42f086a190c17882ed05d2083c2f48631126e331c499892d122a304c42d4631885e10d4318927313d6279c4ef88850b6a121c2fb83dd024200e432886c502ea150c82f898313e211341c189e48c6310bc21a8a0b0c622ba484988b5152a16d424385fb057e035409082f50f5118c6219843501b628345658a99117249c431882bf090e46bc8618b030cf613f47774a0d81b610bc219843507ba41b436286cf0d9a417c342867b0e722f445518a911156121c15f91af0aca16fc27e8a0c97a3099409090c3059611244ea82f508e6450a505c42f086a2c1c5788783163a408483685b5090e17ec09086c505ea2f422f4c2f105da083c2f08a0b212649cc93885ff01b60f74810906d02421b1482f8685089217a48604a0b8bc24a5a321c2f105da0ba421a8ccb252e10cc167842f19de047c23f8ccb212649cc06d864315462b542a990c3063e19e45728653130605d40a34643999617fc07a82ff0586282c719864311da21b406d88928c8738cc3218e6f198a043409987d51a49332e24585b51009332670d905d1cc1283654e8aed141a24ea663c91510b60afc49f4cc59c663b240858e6e998309441268f24996b46fc22a4cad995a46a2657c13319dd32b6214864322051e463c88b10994f15fc2bb85850b161ed264fc5890afe16142c5913f1f11326e099845a8273033409c4c9987c211d420d4a7b8b3e166453d44af86da12ba5bcc02516f1020e25b80828fc30de43f0452b8a6e14aa63ec46d267531e622f93488ccb14bc3324c77805e018a636c52521e9199e0118666988b11847ac45278a4e40520d0c5b5034131062928c4094530bbc5144c3f88d63d0a5bcc01116f108ee0bf823a8113168c04449ab88be26aa05fc011017d199e00786668ffb33143fe48599c2e216261ec5090d7130c60548c4e9027204c58343b181520ec2617c051206d0d4e027830d07660d4a614c4532069304629685492539303e8ff8fb88d5f11a43574951893613e44a84c0785fa1a0a38fc5310e3d30162998347067247d42c384a9256e3e0c93d4be1891a05da0eac5af23ae075490e495192a2411a5efc26722c12dce4a89230969f11a49a54abd8a6e3d5a517d059083d284e17e91d8941f13e424d89fb864a2544917475d83521d724ecc593220d260e234849692a70d1c5ed49519d3a1b2a4a7c49b09f6138a498c08b0c25248e19283db01ae46520a3c0db028d20e641c8d24923b494c57948e391c61582163c053058d246e07e82b49207014c208904501ed23be175812f0e3123a67608e67022233fa447c38326461432429c5291261134629384d08c5f099c391432980760ca4317807c909706743798673264212fa0c8c1910b0e31a2424cabd18d9211e06a80d9126509be132826e90870cf4963483f89f238421d0c3c7074120f66a183a71a8120de6c48e869063014c9378354904f01dc1098db69037004c01280f29017009401490f3212e0d52313c6271016035c06d888e901723a406a8a12900f036c907480585fa17ea3fac2f915a91fb6028804d02e11a2e06292688593143c34582c88faf030409a47c38096024a3ddcc070b7d1eae2949212896712cc0c8475d9eb6133a392c315073d1bb62979010837703a40dd41b18a6206c448146e98a8617e2352c5c720dd193e5b98b871eb60ccc86a464d864a12f2206c3490819192e2a08c868c63192c318859d0e3a2bd2260d171098118c6318864b8b7649c2318c5470c610e8618683a0837706ec113464783f23db2318c59b160518b6316894f01aa283a316c0d701b2246a310c075078e0292059c0b31b8a36c41088dbc8c3f187c6fd8e730236330230fc61f194e045471c461f821e0434695460d8b2247a2171d29f09420b8a302c3832612458a2a9c0db0ede101a2a8c2ed04da038c86b452b8b92118c291c59513f514661778ec489d707e49684389823e3702153c52b0402148a12cc0ef04b2089a0c8c393211104a629b89d8819714d40d9921c816b225c46182f91155000e1d38445024e193c32686470c5a0e1c001807c816702cc7b382151df902ce10b82131de900161c48d61025235a428c80051ae2091c153875d1ad900160948d69071235840028c7d09d6359408880cb016a02cc0e98d6700661a9402f8d6b0c36064484a808703b2449431840b3800a13ac0594519825235a41c48d61000a31f42758d650222032c05a85191ada090c1238d6b1ae235d46be819106e20194043861b180a358a28cc1291ad20e246b080cb0a32)) (q (ReplayFast.packedGroup 6 0x1102507ca0f158d2aae04b80ab0ab92aa6133917e941f283c0fa848308be2a9e22085b51959283e0fa8483235e2b345078803803238042418802941f2b145698ac9141e2b3a512c2fd211d284e2ca82ef0d491a762a1848303fe289434e857d18da446c8f34a0b84ce27f624e81f90591267672c8dfc93370f642b691b323cd24c668e917c901f120c509466b803245a4297825d0aba150c49888948893036c15d863083eb2b1c54881f5101e25144cd8acd089219ac565444988d21122335c52f13c62b444c3819d03f2184418c90230ee601dc1c08cf90cd636d24cdc945159a2b2c1ee85c50a5e4864497812115a2261c2b18a44928b00648b4852f0a861574559881585fa1a72407c1f508d22a442e2801b0daa112656583dd13c624bc09080db20da1b14367905f0caa112491c90748dab14bc047812904b6406c7018c4a8ac7099c24e81f9228a0b3429c86890e3a1c042d58ac88a3b12748a24501809e303211fc537011e08fa0fac1f515890c4e2e2851d0626495a0fac9fd0a022cbc59884e9166a2a9c0fa83e1086a2cb20fac38303ea2ccc99491af0a6211cc4cd84472372455a0fac49d0706296c13385a90e0207d438a92648a0327f41a7850109d2158c5658019064a323440a86d50f662d1a36fc0ab02dd1b561ee8a610936099c50545639556323455845018b762cec55683dd101e135499491af0f8e14c4239928f16822674842838303f2111c7c08f750dba1b7c280822b0daa1c3c3848b391efe144c84884ed0ac5203e00c8aad16760f7440785ad167e13a45a08383094225142278473088e1b7c38780e10a2607e44ce853124c5251600c880f0a7232244478473024230fc4a247ffa01a1ffc63649fd958a2b2c5548acd09d22b1c1ee89fd235e11cc5688383088e1b7c994870f0a62455c4c349fd87ba0c945698ad113fa2b3a559c48923352abe1c190fe95532ab45538aab15660c941ee8ccd15620e0c5548aaf235e11cc8314aa9864a254427c8aa90b6a31a2666caa707ba150c09d86c520be1c745548951155e46bc9998c40991b0e0c19283dd02761b2c362870f20be205c954844698d30e0c1928619241a43fa228c5390e390fe601283f8862715f4189845120fd2ed67f98fed088a3ae23f6c01918d204c485c83930a4a0b644248521205e02143e846f584021bd4153420388ca0064173812f0fda42c4074820296e70bac8ee4b6d803233dc8a5802a8fdb089c13482e7025e357c3f690c522b9289622f84830b0e15ec22a851703ff120c2fb41bb837607fa4d5c463156920f61928ac68fff12c48a947fb8a4a380a3fbc4410b6a440c60191a88ebb00643ae41ff8032348c85881ff19ed1fce29790228fdf120c56a47eb829e06023f3c01901d228923f1c83d19191f7e1b58f4c8fb7330c08e8e608f9704540898ce88a3303b428c858b256d180e06b86028f7b0c8c24d8b728f3b03f41318bb48f1f03b495b477f88c243623abc58b0829155e17885568eab1bdc3264557811e14dc12044a5892647921c8c0ed05de4adc10cc58b052d016e069910c80af015c78140598226338200cc0190ff61fca02bc4e11e11006e298852280331ef400d84a50032016c02b81ed03de095c12d80590eae016c66540598f1e066c00d87eb094a016c02b84f90eaa1fbc2968391036e1f7c3ce82bb04c609ec33b866d043a086403c81f30efe44045b187f71e021f2a00dc4a50fb6155c02c801900b6006c17a87bd094a1d5c986455780360bd484787e70fd6150c3fb84a10032016c3de84a500ae13e42ab81ed06fe1fbc3f18d43036e0f6c36292c90f39155e3f584a500ae13e482587ee80371ef43f584a50032016c02b801b09f207b40f787ef0336155c2c881b706fe1e7418c834105761f8c959880705fa2d8c3bf401b8032016c02b801b0ffe0c0c2a187f703de096c3c782070396016c0fb8f288fff006402d8059261a33347a347eb894a1fac9a047fb894a47843ed47eb8f7a1d5e15e87568fb717fc3ff44a58032016c02c87fb094a4d043ed84350fce1fac2d685af06061fcc3de835b1e8239e41528e688fd700642e187fa894b10fc3fd4019856e4d045b687ff23c21fcc6a387e70032169c69284390ff61d5c3f185bf0e621b1c69a918f0efd00665b687ff23c21fcc6a387e7056e4d0402b8019003634941bf87fb09f21fbc1c892b1135242b46a187df0b0e12642c484a5237e14e412d86cb0fee1e3c103870f0a1e14340fc83830f961fac4d5848308a9351e15b84332681350e18c8341208e1f8a69ac2b72682015c21c87570fc60f6c69a879d01b20dfc18c84029a6b11ac90d859505de1bb48bc87df245e1fba5b6c2b716da349621f93409a430b9c3764b6d8bfe1fea101c58b19ee080c81f44af879217da18ec4af1ab60c747fe44af96da12bc6a74d1f8af6133a68dcfe11fb6142c7b94d19874e43ba0acc15908e2176c1e24d158ba61562355c81f0d564282489c5ff1225344e1088da48a670d541a88533243934461d5803b06ce0c24276931b0655343e6f18ff507523f92228c451078e0c4a53dc59d14f5342e1d383cf21a201fa682c8c315e62b945888b1b1282035c9964d03a016105234bc69f0d2e0cb2680c5310ab533f61f08ae899f717242c68cf787ee0fd401548379b1220dc6c683ab1d2533ce6638b0e942b) (q (ReplayFast.packedGroup 6 0x381600b80e11bd927064e080f29bff022c1e04dfb809a01440b94df384be42b26f7c017034237b663590ac8cc3121c24b448b8916198215fc2bf2575372e91691d49b8b37145b185ff15e627d457f88c323b62a8a6e2c0f50bfe16f46e24dc985de20d26e2c0051b832dac9244c2f8a5a1584008834525ae37021a6c011069a36b419c8591002e132c2c385810af630ba072c0e5256d3706296801709a63c5c1994dbba47e1ae26d6c01709a613341a68c42866f00ac621833723e92b5658b84fd15a936965858aeb15ee2c3456e8b0107b6366e2508c889b3312744c9893b231e1b2c35a870f1aee2b7c4918079064a05d41d785111b2f0e0c5814d77990e14bc6bb81be9b2713fc6bc4d8989f244ba6bfc5cb155935f6815840906fd35ee2e5891e9af32c2c27e8acc876b321c29783b5037d35de29c91b08cc7096c3314d75a4c2130a6b9c45f0bbd2ee62ff8bb8928b35cc4a24bb9968a13f45dc4d7389f213fc6b8c5ff169135be3bf92410f0d35b664d80c108b535ae29285410ab135a62af90b5264e10aa1fbc3f507ee0e6c09984589acf14bc0df4c958b2a244464a496381de258a6b2d2db092d358e29790250156184a6b0c5d90ab130be61784149ab717fc6ad4d5f8a9213ca6adcad509fe2c424b1c0e7005512b62ff896285030f6c06d828087e30fc42564ce7818203ca252c4a519cd35461ee914f2185351e5ce8ad29a8717fc56a4ccfa28e16fa5cec5ff03ea2b524abc52f2431148e2348522928b17fc5a2454f8a9e02923f7c7ef14891fd60198bc68fdf1fd454847dd973a48fa3ddc26703f2113200cd21700310c4e2a18525062507d60fa843b03ed1cee9648a348d1f07e491b466b82420f844a2456384c620fa226c38307c204848fe844c859b122433541f783ee22c212cc69d0906333a0fbc1f5085e119c2b18593159a07dc864825912222b4c3ee8ac9130e278c2ce819d01aa0a0c33d873b0b7e13e4347425995a60b3429881f721922b340fa842f0ac62b2454889e30b3a03546a8895683ef2b340fa84670ac6171400d82cd15a6351c21784670b8a006c09e891f130e164c17386a50ea21784562807903ee0fa43f791e704b246bc88e8099159e26bc27c8d9083ef261c5688acb158a2b240fb868f8f662b3a0fbc383093a167427c85bf0e621c4c0fb8512859b2b4c6a181f5085e2b344c385e115922a442ce82cd0d3a1fbc56891af188a12740fc8acf070213e43dd8512859b07d42178563159a2b242ce8a911596048434782cd1489354627c9329159d251699191568d1f07d42178ac915960f8454885930a8614944a287c70af62b3c28f8a45093607cc133868f0add158e5228563125e07d42178593159a17143538d5b155a2a4456489e3130e4b7c0ce86710cfa2f7c56982f50d0635422b1ca45125e07d423385c50036356c2c980ed05de08dc5098bd1159a1bb495b9267023e2ab42b14d5b857a2b4a2b1c1f5085e2b245488acd059b261c13385e115a212742b181f9228a0f84166853915961a243f786810bfa0bd45ef4d5184ca20fc56749458a86149434e89450bee0c4e18987fe9a9b0f849894d479162350e15e8a44906f07e46da479d8b560ae43ce4775906e1dd408a8d359a6a1f8e3f183a7074a37223f1cfaf075637323bac7e30eea0e941d58c909a6b373c7df83a91f6134961218f249a4741ec0b84d2181da0efa11fc2f1047d340e0f68cf903d133ee0f681e9009233e6057806c99ef2f948e78c3699d3214c95c4ce190360a6a666c0ab012d07d60fa8ac685a30b443ff40198032340a16bc01905ad32b600c8cfa991b006467b4c2f803230ba5e8c01917a106ae00c81aa91c700644714c0580323012635c0192335212600c88488c430064310480b8032202a345c0190d1531a600c91bc895b00642564c0180323002400c0191001015600c8054988700647ad48958032225261fc01925f9193e00c864e945300645144c3b8032310a3d9c0190f65288600c8a20940f00645034c0d80324cd259dc0191d752ce600c8edc86670064199474180321d02599c01922652cc600c8c3a84bb006412e4ab3803231aa558c0191dd5283e00c8c3e910f00648174755803240c236ac0192039029600c80a48057006401546018032402a227c54304022ac20fac6d5086a2b2456686d50b1e07d42e288b1155a24bc300891f0eaa113a300c8b10b8a07d456686d50b1e2ab449780d70b7617841a78ac5064a418407a86010d820f54723444f803214bc2d680e1141e113a36ac1f50b8a2b3456986d5125e221c48f89e301b62acc564910d0d9e19ec8fb8a44956700642e2891f0a5e0684243871d141f260c2a18c6b0d7240b248fc5951a41221e4588ac5064a035c20386cb0dee221c564822b159e13e48f9488792a22b3c8d7875588e6426c52246d58fba1b5444389e3154e2b2c1ee8ac515a622c4507891f159e1b2c24d84f90ea92ac63ff85f6955b11ac17586a70d4a020a36ac019154e0bac2e286ed0daa15c42b9808301c21ba463680a505b2413a553c01909062ff49a24a0f84561102443c5950b8a11ac3538a130105214e06d80d7110d080e3a884830405203e19288c48a4714dc2914803957a214c04141f583ea203c40147b78906479c3db84588e4f457c393480383ea283c401846309062a9a401c1f51006) (ReplayFast.packedGroup 6 0x28824a6ca5715fe2a8c5ef88c2924f2d5c4cc47e78a922ac2396c72d036a069c3f342bf87de04b492742bb802e1ecc15d846b0b76005c49385910a5a30445ed91c7215a156463483190336074c87e85df05de17fc9399093057e230a493c2bb08d6096449382ef08662534134896d06064cfc64a8d5f091d25b6235801718d2357c1818c94929b096415d8927129a10cc53d85ff14ae2bcc58d8aff15462c44572896b87b612741339180929b165400b852f190e409490c931d0a920bfc63492d321fa076c1bf492784b210cc2ff8aff13ea230c52b919f15e51cb6177872d053a03a451047e785de1f9c510829685770aec8b282bb124e4ca42ed894d180e151c98293290bb609a4599855f03b2357a4a6c547260a16cc603826917ce0efc599904317c21f5a4a3c2bd1249249e2dd92970576096449385cb123e10e42ff88c316d62b9458882e704d22bcc68280d7064a066c20384ad0d9e1c6432a8e089227244c4c5492784b217fc5518b1114ae2c6c133849d0872230c52b859f15e610cc57f918f07b645ea403c303100d244e54a84eb15dd20be54984eb15c1201e13482e717ce410416e44ad84d6338215dc017057616ec41742bb84b212b48e3819b17b60c645be8f710b760ce415d8807212520be3d992728cf310e412c44ad84b210e400b87b312da005c3d98c0b002e1ecc33c882f1226249c2568263057617fc4a68e2712d5244e33c84ad033a244a493c5ff125519e600b89270f6625f406d82bb234619e4366882f04b2443415d85ff241e267c1928946933f10cc5ae497d81b60aec8d186790d9a443412c8263057617fc95184bb128f10cc5d04927802e1ecc493494592f606745274927905e249c06d85ff150a2a349968a6a924f17fc4c0819d150920be12c84390a5e4ca42dd90930a5e4ca42dd9297105e14bc99485bb24e60aec13180db124e0c64951492784b230e43f9482f8a5e4ca419cc5ff14ad096619c8259105e06dc753857b1c0a350a347c2670d1d20be41783399ab609642248017067235e4226c52d036e28a475385891dd9112617685310f4606bc12d8be31a7e090219cc449124e13f412c8d5b002e119c6bc852d067206dc5c38ea712c6089c2178adf0bfe294449d8b1315aa2a749768af9196a099c2268b028b3b16742cf8a76924f112427e82591ab635e429681b7203e0e54815805315be2bb449d8993117a1f7603c8e188893356c00b8ea107690ef615e88bc84b309645a889e284b32d4412c8def16a216ec12c84490fba43242c9852d16c6356c161898715a22b3c5488b8703f2082c0e883bc905f356c0fa894484b309643be87dd96a22e7212ccb5115a22d443ee8259130d1f765a8892e84b309644a387dd08922d44233882f0a5a0d3404c82bb067216ec03c8927073e0b0c6398aca924f005c2968467069a2e1c19c802b1cb20bcc970482f96a22b123eecb51128e112412c852d067216ec00b8a6112fa249c52c81b9170e01e404c802b105e226406a800501821f7452e839f07060b0c6e6494784b23ab4224425984b213e45a88e9284b32d446ad8947133e2ee45928079168e2de452f85ff04b22d225dccd5b08922d447568b7983ea35c25a8cd5b16a213f44f74b5189fe11242c98d5b0b762d442378b790a620bc474e934b17712de62248b5108de164c2dd80171af214b419c834d180a2d8c42c82c30a5a13f46ad8017170e082c0158b79073e2c4c56f92ed23062c0a5a8cb511ab635e474384fd1626356c49d84491d5a356c8978adf04b201e44c942598892119c296859326960d3419c82bb1d5a02646ad85bb05e60b0c12c8dbb1b2e3732756c52d068e409481190a3231937be17885bb08d63a745ce44499bde11243be8b9c9d53117c65a4e7981b64a8a6f7c44916a3356c3be8d9288932d444f18b510892172c6ad8def05d611ac04191791cf137be5a88ac71ab62d4456784f9148a0aec749892f15a2350c8d184a10ce24b241ed8def15913a4e6ad8e7983ea2ee25a8c4fd1ab627bc27e84ff0892172c6ad8b5108d60bac8bc8b0a96a32d4427e8e7896a313f46ad8a510576098c6c9893b1626036c8d192a30cee0c6418f870f23ea2b7c24c8d768aa70c7c5a844498aa6278c22485bb0aa6432456385bb173a0534751846b148a098c5488e9301b222c2749d2a30c620c6456591f5196b15ec65a44498aa62b1c2a98a45173a0bcc5488d43125e3af4224845f1595154e2a984fd1ab627ba2a9c5531d2613f473c8263057613f46ad85bb1af205347518adf063e4a8c06c88bc9d47005c750cc871d3f40942a58c6a9af313fc6ad8d789d3b3af40a64e9389fa356c52845539ab63a1c27e84ff1cf20aec2ff8b0b05e624ec58b8a9d0b2214b45a78ebd0aa6112422f90e89d0f13f45284e799ab62bb2736c549014906b60d686009c13047c0a54d5b9c12356c5be8d42983314dc60c4e5b80361e8c87581049a7f473c0f546e58dca42f491d8d3e946328c469583711f713826704852d0ab215246f6c0171bd9396609887dc9c8f264458681f91535387615e88ba9c13005c3d98e088fbb119c1f4878708b612043ee4e1981ae001270bd07b09062012708c0f50009201e9398807252d247648e92729c17117c64d4d5b9ab6005c3d94e0989fe47ea65ac587090632d40ff460d85e21832703ce1d03d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c4f4431b81ca055c1a685bf0e6e1c0c39886f3063629445258a4f150210e4522835b1122138c5238539190d0c6e0728157069a16fc39886f30872127c5ce83e50ace0c6418d43e58b7e1cbc368867d0e6e1c0c8fd88bb15ee2c2c07e835b09421084271851908e64a2218dc0e502ae0d342df872f0da21cdc38187310e261bcc2ff8e0f0ace224418d804107ca2a9c56543e5893a1e3c55383e5131a2b643328d7b070220dc54b43e586b6139c0e483e51aee22ca1f2c0fd083e10841f283e125ba11e224fc0e5069a16fc39b87030e621bcc24f83190ace1394585449f81ca0d342df84670e6219cc48e849d093e2d4438f89ef1276251445e471f8e6e1c0c3978b250e3e278a48ecb0b123a27b224fc0e5069a16fc23387310ce616ec24e849f1a8e280c4f792df1325280e39b87030e5e2c944f4871f86b6280c271449f81ca1bcc707819b093a1c4c24f871f0b8a298248ec4a116491e3e48e878e96a322dc4f4894512691396250853d09c92d260cd8cfa940714e4368867d110a280c07e851908420bd499e4b479d4e06e425481d11a0506b60db81ac968b171438f4b33928e216a592c7310ce61cbc6d792c895ab0d6c7be4acf97aa1442565cadf1af619949769318954f14c412d82ed0b26119c488934b05fe396c2ae440d8b1610320ddcd8f0375281e2e58b72900711c440149ab8b9226aa166c4830599254e2d18c98862b15dc64f423780420c52067c587019d06b6503823703590cc611b8330928b0ae48b746f585d21bd248ec23717a1209e0fa8b44901b0b5465343eb87d631f2171c53b05c51e4e1e587929017095c41343158026202a067c315019d18de57791e3117d055e0ab83390f7e1eca0abc157098a21640728e490b7e1cc440686730b760b0c630879f2582066c8e384c510b2039472485bf0e6216ec3cf872f0bfe164c0ab8637155a212c6038998901b13142dd82c310b20394630871e8c6f22ec57b81c184c6070224fc23f101a18da18dc31b093e12f20abc4c50b760b0c42c80e502ae03d471d87530f661ea62ff891c82af10e40ab478181fa042473a4157898a4d342dd82c310b203940ab8953037214b404c85591ba2151c2ff8dc082af055c262934d10b203945538e490b7e1cc43398781050609f413189448f031e043d48acb0f6647ea565c7130de6127442588911aee2622553c4c50b761e7e939879f0f65055e2dd90a902ae1eca54dc2e913412a163988a850e5d2a36029903a950b12745424a8b864222ca503c237140d2a161ed901325f129ee29889d894ef03cc060925494bb3f6469d836b1fa513169a684c4923f014c1ab44c5a2ca247a1f6c58b07da0fac606829888db11b420a8c7d081a0c642628298923f29ec2e5891f0ea21ecc52e8a7694f729745428c071516321c29c8a7b0b7617fc84991fb21520ce457f892715460f6c24e92f304ce48aa545c0e50b7617fc84991fb21522bfc57283db259d2a161158a77190e45a4812854918d529de0728a6b8b7617fc84991fb0672230c572859f057a24c252eca5d0b961d4448f87b3085e10e419c8a618bfe039453d85bb1a8647ec8548ae51186127452f91a694bb10bc6038a5c905f20bc4c44a5d94f603942dd8a5d046e03b45e892b7063217fc8fd90a90672230c2b38a5f857a2e2a52eca7b01ca16ec21c8b9d0bfe47ec85483391186127415e85bf0e621bcc3898ff91aee2b9250dc267151528061778a0087430e8421649b18b1631f4206c26b12c61034510499f85f22f7a28cc0fd1eba4582128ccfd15cd070633e80fd22c2094415a41ad81da146495b81c1035908b611691148d37009c1cd432d89063112005c00b0d360cb21a0c341231925ae12d8d0081cb4d34072488f89f24a6a3c4cfa51f463e9c75780031b8d1c8697a8be304710236178808d036119e612d853105da1e8c5f181af1c0d039633c80e48b3b1f5c89e459b8f1207ba12cc4a12289039607282590a5a481c6f642bb89420e0c3474259857609642cd80e508663a8c2ce80831616005c45d8aeb15ee293c586919f01fa12844f6826902121c8429c84d90abe30d4069822703be0efa390cadd154e2c04586838315d6112c1758da5111e11cc08f8a0f0e323a5c014839e8b3b1674104834d11762c2c5758e4715ee293c54d8b0d01fa0f6c13384a10e4215bc38786170d5f143c12982b48b3b13e456f84f9069a2be45288a9d162625ac576459b8576096407284331d4635f42cd8add11762bdc5278aeb1616264449c807901fa035c61a800509ba206c79681d11b09166e15d825901ca10cc27c88bd15f22c4c6cc8aec8413286c104899e869b166c2ce40e5857609642dd89b114ba16442968b6301ca17fc2ac848507960f24219830123561abc082872b185e0d344ea8dc4869b005c52f40e58a5a005c237906506820d342c380e51885297e0db8a2886671624135826d066647d250dc99f09f238724d8c2bb04b216ec00b83b514ba14b42ac848514360f2c1e485ff14be193c5c3820712da07440c08303092e117c21981091361297e2ff8259057629742968559076a286c04b84390b2216ec4ea84331b89297615d85ff23f613e458b499f877a29424beca1b260925b613882e7036e1c640608226868709c45b240fb81f60a5a15dc25908720aea198c0ed05de0e4414b83430662) (ReplayFast.packedGroup 6 0xe0c57440cb81ca167c42c85bf0e6219cc0d685bb0196471c0cd92c116fa49ca065c5bb0586216407281ad0666032c02d81b3085e03d43d48e3a836714b42dd82c310b2167c2df87310e2616d40d0842f01ea38ec3a98627094210cc2438d77061e10b46f981fc819706b402d85bb0366032c18d43338b76016c0d6852d0b222d8c512843302990c6e2f4831a835b0dec8fd81ad06660dec072859f1c3a16fc39886c700b60fec2dd88bb127200e458084870866117c3fb437b86664d340d6805b01ca167c1bd841d093a16fc49887310e2635dc0dd437b8b3e0dec15e871d0a7210cc0fa8323137a43fc1ee838104f222e21decc6b20490cce9a681ad00b60ccc1de91fb00b606b49a68333077a0f9420ec2bd196d0f9604184c50b3e03942df89310e621bcc34387130ace0c641f2852f0ee60e0440b8db5124e14ec97643e5905e2b921dec3d9077a06843f8848718d10ef60728083077a0af443888ab116607e4192845124e90f662e28956866706b402d8859066647ec072859f0b7e1cc4379895d08662e72199c0e50b3e21642df87310ce606b402d8333077b03942cf837b8b7e1cc4379895d086607d2199c8bb054a27b218dc25b0a621c820ddc5ff15c906b602d81ad02ae0c6c2cf80e50b762bac4c588b5057a16fc39886f30e26383c0cd90930e3a14e4979881703e607e41c08a9504f20b9c1348083044e40fc5f481ba8037171400d431b82ae06b4262859f01ca2bac45a82bd0b7e1cdc0d782ed04b61e8c2988be3200207a40f585391d5506ee2da859504d216720d6c59f01ca21642df87310ce64d340ab8aeb13164b7c4f34157885e016e0d68a53035a2bec18d81bb01ca13141a681ad105216fc39786d10e621b1c0ab8aef036e13144b98b13117e1fe45c6918f06b624f456882ef0666016c14d41bb863613141a681ad1052055c0dd8aef01ca20a42df87310d8e2c4c45f8afb161a126c8c783db127a18bc0418a9e83770c6c0d784c5069a06b40ab80e50b7e1cbc36887310d8e0d345778973162622fc57d8b0d0936463c1ed893d0c5e107454f8473044e06ec069906d16090c6e0d6815714a627c442c80e50b3e098c2df86370e610abe4298ce9122d0a860fa8b36837b1d444b6864e835b055c2dd84411c92055c07281ad14920ce444b87bf149617143d9934d12f606f42df82b710b20a84527852d036e0d1c0e08b8710862f9c8158b33040e291c23c8a38854329445258951064a0c64523852f0fe6070461c41bd8e621b1c823918f23aa0c6449289cf068e0a8452741ad9c92055c0d682b710b20af426288b5117a22dc1ed934d094221c40de8e1d036e0d1c5f38319155222aa0dec4a107b625441928319116635ec33288ab07021a3a0d6c5ff1c92055c07285bb0b7e1cc433981ad098a0b0c0de879f0f020a9457341bd8eb21ecc46141ad81ca39242df87310e2619cc37985ff02ae06f45738af9116e1fa457f84a1269a171415289e9035a2b643268af71be614b40db83471e2e45040e0864f040e25b427242a584c64c020dec0e51c9216fc397867d0e621c4c0ab85bb054a0abc39886c7208e0c642ff83470636230c9a685c503790d1e296901e86374bac39886c7231e4434069904706320f6c391862f04c20c6c14b829b03c60dfa18dc2ef05ce24b2157d0930fca2bb42e284a1269a262c1578aeb0a5a26a43278b870a7225b428781f915290abe9a6898b15da128445a80fd055e24cc6bb8ad71afa01e40848d90855f03f42ca8aad152a099c0fc86ae854b03942dd82c3054a0f6c3c088bd25962212152c2c30f0222d2151c52d1dda28a2150c2ef150907062ca8dc8837b1c4c45a88bd1176347425088b3035b14bc90c8d76835706f42a881aa82af03942dd8157069a06b48548a5312e62c4c45f8afb057a16fc39b872f0e0619f4368843915a20d6c28c841f08420bd42b48473230a138a0d6c15701ca06b415b8859038210e455382a30542293a151ca51149629141ad8897069a039415183190ace1be4354837b0236045420881091bf10a8e5258a4506b6216407282a50dfe1bcc1518566854b292c522835b094214f427142a392f629141908a470fe635ec8e78a39210a07e47bd83751a2d070642c82b7069a0ef4553843903820a860db8b46838312842ff82bd118622dc42c82b71c3a2e741ad81c10632159c37886850dfa139c15282a1210e0f8445c899b08220efc45541c1857a22dc1ad84a110b20adc15786ff0e0a070436b856d0546107a157c859056e0e4415e88b706b6119c25084e705420aa40e086d3083e0f641f0841511723cb407391e702663a146bd8a8a83831d64379872311220f641f088b308da22e456787f2835b055c1a680e50b7e1cdc381831b035a294452584a108720abc52241ad863603940ab834d0b7e1cdc38184390a5a2e1c1f28347038206b40db844920563a9c24c858113b20b9c105849f09ca0abc56f899312764bb403c8dbc89cb263456c893508f22a5a157c35b055e138a24fc987158a24bc548847980f207e46de41c181ca055c18d83e5069a16fc3988673087216ec397852d170e164c1618fbb0efa11e424f835b13de070445e449f931a2d445b18a970416191a23cc5bb0586278c96081d116910f961a685bf087214b480f87310ce616ec161918d033638847dd89e313de)) (q (ReplayFast.packedGroup 6 0x14f40d780590ee6019c09c853d036e027c18191cf0ad202bc31b80fb19060c6a305c3671fa5127e1b683691f9d0c6e0b58e7081f70b1c07d853d0336165418d80b50dda05ac45d860b00b6242c06988ed265a237a18dc2c71a8e14f410c85950dda05ac1a7805b0f0a1b82163c26914ee0efa10cc0bf215d04e6181859508ce04e41348be705ba2e4c0d386a5040d04e602c877301f610bc084843b08ce027c18191cf0ad202bc31b8595215a1bb435284971a8e016c33a878506361b84460405980b209a41df8be7036a04e453b41fb88ce125a09cc05908ce09a45c985950d4a201a02cc2ff00b2003c00f809b03021d34079843b00b2003c00f82ff013606043a6882f01e5016666e821900b204e414b857f0b861d942c5857f0f4e110209cc059043204e487682c714320bfc5ea85690b2a1bb440d8c8303a2286421a90ed0b2a125417f8bd521ba07ec0698493063a170c352857d03da115c0cd86af073a1dd43b486e48273016410c8441027206dc36a82950afe127a09cc0590432125417f85951a8e04e43f8805b0f0a0b1c1b5413980b207ec10c844119de165424a8a1917aa43740ba834f0d4a016c1ce86511181016602c82970afe170c02c829704da086422090af052e15fc2c2858b053a0bfc2ca809d016a19ac09c86ed0c1736a46ca860a8cd711fc2164059843219ac87682c700b11fc62e38ab480b319ac21a8f2d05fe01643f848378b9235ca335c2190cd606dc81d83851dfd19ae10c82c71a8e437402c4219954e0862199c05b0cd5086623382ff0b2a10bc21d8837053a0a5c10c81a7036e06d42c5826d18760ccc6a381071c161a9402d87850cd620e6650861f1cde11b465c48378876119c17f8411106e28645ea85691072016c3c2917906d6351a41cc5950d4920de21d882f885e119c2ca86a500b60bfc7968785023a2302414c497251e0c5a3a6cf6500de01c404e80b51b2a1d323fccae31baa3ad46e947db8ff23e92370c6e10fb61fe41b683731f991fe673e81131da51fc63f788b1023b20e43f8811d022632e23f8ce5d022a337a3f4d29b09f61e4202cc2ff06d6016405a47e597de15045f547df9202387445147db9f420db47d247cb826a49523dfc947127d1b867408ed502263ea2335c90b10da23e447e88ad1202237c33588808897255455c89ad16aa2e0422580790242360220ec41d171119463ba8ab712962d543288b6089ef21b427b88fd114e23b437088ac84b3271412c8abe8f532f0c5ba8b95265a2efa3cfc26703f214ec164478f8a2a40fa3c0c06b03dd16762ce8d2d1d9e044473a47738e2201b4022829c8ee33a2c1b38e9087e30fc4396476d86420c8c4d1449fa1ba1e9a02cc335093e01622b4c5cf0b9217342e3810525a615a23b4c8c7119a4cb446247598eb20c723b2d0dd115e42ba3adc769004e0e7a3acc41117991cde2228d568e43332408b81111bf91bfe4b08bad157e19445c4436b8e421bfc1b583751fad1c867e78d3106de3f3238fc76d0ee23912389c02706a918de99b863682ef0e7494781768e0b417466146ff9a660d9c69b46f98c8e33fa23cc2a90293052423c86f88dfb42dc4e644f791f223f423a890e80b313dc02c81130df3489465e46e5964e1dd4468444d9442113210cc21908291b5e0ed88108d5f29645958aa50c9a2652354c6a909b613747de46a99e66136479e464d96562c8c23a8b208c8f3ccc1b78f368c6f429414e462f91a2233446488c70eca2312305d31f10d916763e587da89cb13947f44569878a0e722a8c027002a03ca29ed03b0539087e10f90408a33467470744e589ca0dd41b78f4889cb1f7c7a944c5806200bc002431d8dca0c7224fc11508f2052202cc059029111e61ba836b1d1d0bee1f082fa88db046c08a9244881b28c42364335981e10347c38d2a8667104419a833288db34b47e3836f1f7511462c48316889b258c14b444b96f603f4539442183f226b220ec961157e2a0c3708bac881b47c41b38d2685f70d6c17d42c780a60b1c01380f2870b2a3414e431b87d20c6c186845a81f70e1407d44078a6201cc037875b04790f96190883c8347182c0d143d998d61572128c44b04a10f366b1875486f7114c84e4333881a0a5a18dc3e9079a1e1a13cc325155d06f69478104836740d435c40cba48e211c45a405b8196294c9a681b30196016c0de852d06360ce444b8925148e06841158433085e1c744ba8a51148a292429c827909420c7c06b8a4d080e0e0c8dd86ca863714b48b481bf204a321c187c25f054b0f2405241bd8366032c02d8339112e293c4928433085e07d4524895d0646035c94541b38196016c3df8339035b1c742438a0e82af4144940413b836e3a9c253852d170e407c6bd81bd121a089a065c13b01ca167c06588290b7e1cc4363805b117e06b449e815715de035c203831903660d1c58641b3864610cc56841ad8276032c3fc805b085e2bbc22680e50b3e20a42dd8b0d12622b841ec90a8827703942cf80cb105216fc398867300b627c441488bf054a10bc57740cb8666032c0d681b7231a3a9c262877d0b3e055c253852d170e016c07285ff02762bcc92488c3076a2dac06b902b000a014c88b413b86321c7429c81d102761cc42df82b7086633ea09dc4990d8e1c4c6bb850d1d5206cc203813b126e035c45c41b395ae) (ReplayFast.packedGroup 6 0xbb43f2805b0f0a0bfc2ee83471a8e01ac12982590136005c3888a5c80d717442ca8289052603bc205806b0e5115a6440890111be0c8423f451d80921086962806c87eb206c1be866a87e34afc91f8d6c874333141d08119022637d21d0ce13021e39721cec259082a069c0da85688723051442d43318f224a6c3f486d50f7a1392188c441195e42bc1d042a180ea0a644d8805884b31d5c14c425387da10520ebc79106461b5209cc1b718e102fe52382f9152501ae2158d0280b32eac8f58d6e8047165402c846b0d4a008c48888068047016423585950d4a016c17f806b00461bb42bc85c30f0a4c945e7402380d606dc0d7805904a602fc23585950d4a06d417f805b054210fc19887850272008c14b8e7b22ba1cb408f88c10eea075c0f0855f0a720bfc3c2877504c20df4228838106220e2c3b5839104b22eea1c8c785107a0ff4192849b16e22adc4d28a690dc21a3a1c5cf9f021e39da188ce3d1c5638fc3b48e4080470a8403581b50272094c21f85b9036e0164198846b0b2a1a9402d8785034e066c17f80d301c60a2c15f81e10ac2157c2e685390dc6008c3d489bf0622470c1fa8cad134e126423985ed0e8e1bcc571874d09860c9457843118f5226fc3c29093137249c420086c50e862e0c2f642bf979e0dfc18892e88273016423585950d4a016c150843f0f0a01ac0db81af04a602fc17f8139052e20440eb81bd8eea230209cc2a100b211ac03581b5034e0a2c09c81bd029e124c6c78c8d08ad06f60da81a708d632cc24b8c8d090231ac0528d690f0104e602c859505fe01ac0d782530542038c0de815b08d61a9402d843f0f0a3424249813903c22f3c39e9242827304e42af80170fcd06f623586a50f12125c0de88348543016423585950d4a01ac0db81af04a602fc0da82bf0716170c21d86fd0afa15fc2bd834f052e0a843e2872d062e20b4235816f08a6125a150c05908d61654352806b036e06bc0cd81b504a602fc15f838b0876170c2bf829701a620bc1a7857b0afa069c17f863705421cb41cf8017093e193431742a18336034c417834f05fe20a424982a1062e0e7418e83c9167e2d0446688270a761b6a150c34f0336034c18b882f069e0bfc1ce831d0792074435782a1064a4cb47e88fd50bca2d32150c2a1166a2cbc52d88c702562cb21c5c2ff00b611ac3c2844101da0e4414b915d19ee098408f8775115a242c48788811c62241a15fc06b036e06bc02c8253017e11ac2ca86a5036a0bfc02d8c830f0a11040768391052e457467b8c7f04c2047c3ba8539115a242c480851d1101094e219805908d61654352805b086a1e1417f82530a5e1bb48b48837020a2f3c396838b239e312a129c43500d606dc6a3805908d61654352805b0f0a10bc0d78d09036a066c17f834f058e3dbc2108253052e034c07182bf058e1d349458650857f318c2ca8fd3002e0fc2129c1b5035e11ac2bf826d05160afc83d915c80d70bfc02c846b0b2a1a9402d829d052a28042c585850afe09ac35388350dda45e42e187850eb61104035897d0cd61c9c12987a7105b053c88847a788d6125c8d2902908a61142129c05b05fe1e1422082530e991c9e02c846b0b2a1a9402d82ff053a0a542c288350dda45e42bf85c30f0a1d6c500844100d609ac07180e90e5a1b8c393425386fa11441ce83c903a2094c429406b8b2a1614353858b01c6280423587a7092e1e242408825014a31ac03581f08f4f15fc2e180e902b605fc3d3872d06ae005c423882a8f4f008c7368c7e8f1311ac24b867520f646923adc05908d60a542c291790afe170c2ca86a500b61e14376858b05fe0afc3ad8433052a162c2bf85c30b12280402d834f0f4e351a3bacca119d91b6e36d8faa8ee739bc75780bb0f111b6e74181151a7918de3b986370db5193608e815b092620b41b587750c9920be36a87910fde0c8c41746fd845a10242cd447f9ede3c2c10a8dd2827304e437e8fde857f11fc15f4465825e11941fa839708b51c9e00b807500e60bfc42b87851a3512fe24d84e3221212fa210cb9108422ae2228c58b08a1094e44787270976094c79f488f9faa12ec78848539fc2094c7a3472784a63ba2305c7910daa4a6c272849b07b6169c393449f8c16127c7e683731fad182e7ec860b1fb9211e6eb8fdd07563f4a41ecb91157227f44d6482f8f221b5494d84e507b6126c6ba84028dc740e42aa403380661b8a416ce7f1a7204547d347a787220c5c163872d002e3f4a3b4c4dd0ed5139657f8a4b05f22a5a23cc4fd09fe2e1219ac33508f213923b2cd3b1fba0dbc7ec4385a68e08e2163c2c7070a2e223a6c05b161d1b9694b899700f22b8a370cb67105a16a453446d593a62bca335c1d103d9194616392e3109a2f021c2c31f06462da2163c32106462d52033c79903f21f6202cc06700b22f9c0da82c68433117c942405980b210fc9a68219118232dc10cc06700b20e140db80670ca2086402d90930b3b42a494b878515fa2c7452a8b0f132e2a8484d849d03f2099c2f282c88433016403383850ca202fc17f85950d4a35ac0b581e1092a086407d859c8ca310cc02c4385870a14f4034837e817f02fc0834601974a259c4e58b6f12462e3a10cc219023915a62c387cf0c0104e67b98f910426375a07dc791111e1e12033c43900b301643b980670272))) (q (q (ReplayFast.packedGroup 6 0x7042ff8b1114ae167c4a08aa300b635ac58b84f902721a24913811f024249c46778ccf129904e627c8a570b3e1ccc2df411b885e424a06ec0dd023616542e586a6823703740d7822705ce14c412d82410096082408d8d7b143a024a06ec2690ea2037409c81b7054504e606e81390b2a172c01182c1155a1d3209cc0dd05ce172c2ca85251069037608d819901ba04e415440dd84d20b9c2aa80dd07920f2c0de8025031e12b2154c52505ce172c4ec852500460afc1548525004615446bd856103ca247c1bf42a98046149415482bfa176089a154c2e70b2a149441b8d7b00460b0408d80d305522c3c8499271162a1e8483686cb0dee47cc27d8ad28553046c6bd8d431b2629aa0ccc023055206640ef855e8333046c13482e70b96008c16080dd095a10bc2dc89a103323e3215ecbe313410aa617385951ac21a920a4c90115062e7c5a180fd02910a8614c8199053f1f5c38c42998fae40fa08dc5cb0b2a046c3538d6b0236008c160916500b6020c587411ba69a0b9c134811b134207cc29c8d6b00b6008c1609041044e471c0698d7b24aa047c587929721521b940a592a125e5046e4b58d6b04d20b9c08d87511abe0a1e635855e835706dc421859505da14d40d58d2f25fe0d142c3857b0f6a0e1212ccb4b16520e0c59e42539546099c52b420984d2080454d41bf80b62c6452a899709d62a820ded0411341063e62287ca82371d9c4d040ef8796123a06ec30316a501ae3908705195501a627d91f28047008c17682ef0bba176c03580dd00d20464077818f204a0cfc197825f077601d4510829903c210fc39485db079212141c9833b05ce0bfc177811b086604243ba8cb709ed063e03480dd00d6008c17682ef0bb6063c28e83550379063e21d806901ba0464077834907d601ac01182ed05de17442ed8595085e45a42dc83ed1442163414c818f096a156428b81be823306dc7538589053103be077843f00d2046407780dd00d6008c17382ff05de165408d837d037a10cc0da82870b720afa0dec29904d619aa08cc43901df01a403580230bb61474077834f21e606dc33540ef887601a401185db00d603bc446851d189a19ac2ca85d1242e0a1c400842f0b7103be0db81b904b101a608c80230bba0bbc176806b01de10fc03440efa04a4cbc12f90a121460244009866a80d3008c17782e705fe0bb403580dd068e0464077811b0bb606f42b08559086604241bf92d900d2076c14c858904a6005c5108451079212141cb92ad04120e2c71e420985fe0e840ba82090ed63c3437f4209841217fc8fd92b30c01094e7d488471e8e3a041548a46837b4b1404b411b8c861b543c280b501f6035c71d82bd067103be08c843d01dd04661a380dd00d6008c17782e70bba176c08c85c30b6215f42bf8415053206f418a811b26a2408a08dc2ff053e0a841298f9f1c7a34c408d88b084a7094c084877485430a8469883711f990a861bb83691a650a7e7e98e411f52297469d811b04a7231c40788cc837b0cc43f7411980460b9c17782ed00d603740778d470bb6046481190a1063904666a381bd05fe0a7c8508253054240cc08c42a1858e11e427e855284a7351c0de82ff04a63f4a14fcd47037a0bfc1b542539a8e29ac16341199ba63e7c71e8ed102320e420dec7e90daa1e44191828881df037401182e705fe0bbc2ee839d04a6016c038806f01361e143c581811b29037601182ef01ba0a4c0de806b01de0fd2144d29b0f0a02d43c891f31fce297c19c4259970e4b14036866a81bb008c14980d300d60b9c17f82ed05de17742e885db0b2a4634077881b037a0d9421f85610ab219ac38d81db040a01a440e84330fe6339c07982a10b72031428489c1237e35b406e825905120a7c27b87f305fe0a7c18881750dfe3c3458a429f84120a7c7d2431185fe125c3ed8473053e10743fc8f0d12c90a7e10485ff25661f8c5b742899fa63c3c7ee8dd71ee601048b58d0a84b31e343c280fb0c163bec14f8338837b008c2ed81bd008a10820dec02305260bbc077881b00d619aa077c023052601ac2e885db0b2a03bc21c843b085e16e49628d0300da19ac205819280d7008c17382ff190601ac6b5805b08661e14084825905120df40de428984b201ac01185db0ac210cc0848c8305ce35ac02d878505fe0a240f081bc85130a6436b837e84b301ac01182ef0bba176c2b084330212156417382ed1ad6096464185d10b2a0a24149871b22b20a841be805303da03cc062842a8543016c2a88433265e0dfc0348ce701e603141f883330b3a112a12cc43900d7008c17382ed05de176c035825905420d54188447f809201b21aac1b7036a0d3c1aa830d037d0c463f28c83243a0a641a7858b0afe09b418881be85430bbc14980530aa214ca12cc02305ce0bbc1768c830fca01ac02d878505fe176c1a38d4704b20dac85087f305420c560f085608543016c3c282ff058e38f47cf8299062a424c2b480d70f7d09661a382ed05ce1f9464182ef0bb60a4c9628b991036082c0f8871b0fe60b1c23f899680d7008c64182e705da1f9402d878505fe176c03584110a3a0bb417387e519060bbc2ee85db04b206dc2ac8d470a7210bc02d8109081a20e43ef890b114e220450588ac84b310bc3f2921d05420a640df858b04da041c64d8775066501ae0118c8305ce) (ReplayFast.packedGroup 6 0x74470b82bf0bbe01640b740f382462e4a073c01b05de165423586a480b3102411881e68037006401180e70032006c1348b9317ce06d41df82e700b2339c821405980b2006400d8be7036a069c3a8811a81cf016400c801b17ce06d40d3826905ce1d442e5859508c2113483080e70b6a471424540e78272006400d826917262f9c0db83bf05ce06d407390dd034e07443a8844d00b232340cd8ea923ce10e424181ab082207dc1c08d65207a0cd40a4897f125229a4543849b00f20c848d040598032008c00c801b17ce069c3a883bf036a0164345826917260b9c14c859525022fc438e40598032008c83080f300b2006c13482e700320efc5f381a717260a7c0db81c481e710e402cc44100b2006400d840f077d016600c8595003609a45f381a717260efc17386a5053d006e00c8023144a006a02ac2fd0dd1006e1a090610272006c274801900aa0cc40d782ed0a7a012c0d840558272015400d8019182611046be832e803704e4233801b0876016202ac019036e015408c852d231a4b14029855901e6007c44a4055836e006408c8411231900669a680dd0032165402a826901f60fbc754928081f7015413482e70ea2006406e859501f6063c0d682a107ce206c14f40fb80aa09a4173875101ba00642ca8227036e03ec8218137026a303438e908f090e08ec9488bf119d503ee02a822701f6037209bc3f302ad015606e8a25003304dc02a859508d6244406e8055026e0064241820317fa03843e44019827603742ca805505de11ac09b801901da0a1406985c5058204e45098167955a2e245b48b9f17762edc5d68383221a128436586c50e1e417c2898d4b224104ee09b8055003203b41488c71027504de02a801905220bbc06e813704b6059a09bc0550032037409b814f8a22120c0a78313100904de06e8055003203b4160813909d204b64cb8a55162a2b8c5508251160e2c642d482ba8247096c3d187fb194d00669a6801900aa0bbc06e8123044e026414d412380aa006406e848305de048c0ef8a0f0abd0266241812d0b1615fc154401980aa0bbc06e846b1cf600641348227034e077c50982070abe0b7450791cb1129006602a82ef08d639ec1608099034e06dc0da81e322ba41ec013801906ae0cb204cc05505de11ac06e829b0afe09b483d82bf02d9015633c80dd00aa0a441478285062e1d4404c8137095a074434e87190182339c02281eb04be081c63587eb091a33aa09bc09900aa04dc06e843903ea1444852875881330c5c02a8285051e0a4406e8099095a13a414f409980aa0a3c14283171e5a04e41608137013203740c7829f087200a41cf81f5189a0c4444088df120e2404436807909f60c846ef431781ba0d0406e82c102720166274833080ab04dc16080dd00b21d441738269044e04240d381b503c603ec18b83330686323422f848308aa1fdc02a837e8667410c09a8583065b0dfc220431785ce09a41139043034e06d43a8833302121d4406e877f062e0c341964333826a006623384390031016609c82c1026e026406e805906820cbe274832f06650d0634e85110906117c50c83f70f6e115434d8132867f15ec636433b800a32040868d8280b304e41608137031e037402c8331932e24fc52a8ae315fa2a8458387bb163106e64278371241104de06e81b70a5a463409b828f00a63af420980f3240e37cc00f80a4826f06dc75384a901ba074408482c10272089c0dc88c11d4e4634296857b0b12161c754813701a20cc419d806b002e193c220433b86fa1472198c8050302026c47141b99d4e16242c3918d0a5a06e41a0851d03d63aa412f813701a2310c6d68777030201aa197c997127e2b8c3ee8af080b31dfc241843900b10c5e1138343181902666d48ccd214202640f5801303a1059e00d853102ce0902189c57d23cd0c464cb893f14aa2c645718afd160e01e407e83831b19016602c8c44857f124c40242a99c2e479a151c51f0a4212c41cc428998e2016a10cc31d03e9082612f8c00838b14942ca81c5123e2d8c2a841c58a4a4b620dec1bd0f9d00ae0158397109106fe274805a837b161c41241ab88220c5a0ccc54d0b660bf42fc418f8a4a0f0c06e414b8a860c4c2fb413980b603742a1805b024314942ac411b8906117c10c8b6c81f7077c3fd40dd823603ec0db8ea70b0231c48b280dd0356112208dc0230582037407d81b718e23a9c24c916500b61e144cb8b151632295458e879f154103ee01180dd02360b043c2879100b614942e381c11ad603ec94d85ff0936190c05a812115ca180c84984391a8e0c84144412194ae0374551825302361e4401182c10f0a016c6b5929b093603ec7f382b702422c248248319051104863c28121212610bc50d84e482430f74910411ba69a04842e385250382046a090c023058204e4587899714aa03745508267163a169415b8b19037e12740fc868905921a0429c853b05622c540e284f2823704e401182c1127e2c3c06e8aa114aa230415b8d6b162a126c08d927102421a2434686810ca62f7c57e842f19de439c578811f0dca035c0a54121927e2a8458e8a55161e2304968922703e6047c677819115fa2b8c5ef867f0de61b1c506918f1a8e10e4849411b84ce2c742d282b70242489c34486810e022f7c1ee811b15f904e606e802305820adc02d85c70a4a)) (q (ReplayFast.packedGroup 6 0x399a19bcec1066e33fa040cf391e660d546d980811d8202b419a83431e690cd60568cff005e0cd479b833d219a02c47958f3705b30e146924081866a3cdc19e836b19fe02bc795824704863cbc79283450d7e1af435086ad0c52020479a830b074e442c895838708323a942218e6705b2420a040cf370a360e1489b8ee703164104182820f05b20d1c040438587460eac66a830d1e610dae79b833d0f5e0d5e02e8175067a42ac1999250866b3cf41248f2b015e33fc0588ec1067a3cdc1ea86bf0d7642ac1ab902724a214fc23d88e9022e105c19a4357867a1a8485583610f62494420b8e67022e0cd21aac0ab014e07ba1a4d0ab18ed0d1e0a08ea4868b0cf41ea8f36868733fc0178f37067a4c3a1a0ce2906723cd219fc1450c763c1219ecf371e660db479d4339827a050475280c117ad0cde474811708520cd67968e2886673b0467f833191d2045c86e8e28865f05c40f98388865b31ac532431b8b5e16dc2204131855e231c4a180d513f100ae098802a84cf099c27582f90d121a048b04317879246fc1cc91f500520054645431388a6454a068c5870b120342188c4111ec10c3e18783110ee23a62188c36906da3a22187ce911d1e0dcc74242fb81fa042474842ef803249ca176cfc1074e37420cac195218503a600780e881ff02dc07f42e7898a0182171c0750a5a42b4187855885bf0b0c2cd417382e605bc06091f885bb35ac02d422d831611ac42285cb05d645e40e18dfb02fe081c03985250d4a08b46008e2e845b149411641c3831600640e142cd867a0532164c19d18110b065ec841917890afe00c82c285770e9485942a986ce0f42153d095212210643a5822285430de41b68d32853f0044389429d8b5a0afa14dc1350e3105ae24b816b1e8a157a14cc4dd20110a5e22f8454852b005c03988511076206456a806780ce215a148c85f11ae23541408888851f099416441f1a14233346d481f0850b14b45c3834b066d09c682c906c84df08547b142278a4a089a136d2cd23e5094e0ce89848477169c27d91ad221248f2118d025045f0d3c18e420386460c8456b4129840600f402d825b232e14a4094822d8a361562101c05b0a5200641e18202844f30042ac42018c4212ba097cc03215e09c416f40eb894a04bc232914d01d62cec3c7403d807a03b600c885881cf16ec00c89d4807b006407684f900b600f42ff80e682af095c81240e781ce192c58b40ed807a016c1168157044e0804806838f01d9089e01e805b02ae08b4166881482af08b401e805b0a52171c2dd84b708d2089c11782311fce055c60c85e908722e7493f853924e217fc58b825315fe126c17d42318a52150493f422f85d2080448885771341089e8b484690a520e4c11383c1011608bc600855c845b08b401e80e700b508b602d82038bfe35ac10142278a6e118c1c989ab0ae61eac6ff8c0082770e4c15386f50b0e1fb201ec0190079025e2cf85be807b21642ff8097007a06fc02d819b0672098c41f8d6b162d025e2ff805b09d227d201ec289007a2b7400c8289007a016c2ff8b110276025c4c8413b851200f409d8939198e17fc588820f00f2016c2dd89390a4a150c5558a4f13da2bdc45d82c301aa03f40028f2d1b0d04ee2178019051200f449c89ed044e0394663813b15d5089e144803d23f608662a1871c825b04b478341eb88ea1de20d7c325080904de0ce8cd2812f096c3fd403d8b760064167803d00b635ac2ff84f900b614942ac8543162d00f602d8525007a025c2ff813726522b9209bc05b0032279457285430d3a1c7409b409780b635ac2ff805b0cc6149400c85590a86025c4fa81af03d5080e2dd833924e606be58b81af133100f602d80190bfe00f457285430d3a1c743e389e5026f0d345238adf026e126c39d413795b60f8456c403d80b6149401e825b02ce380c09b41678a4a45d209bc01902ce04da01ec05b0a4a00642e382891ad60bcc4ec803d0a861c741a6893103571d7c4f3403d80b614942e3801905e627641018aa3007a06aa101c019181507de03c83831bcd07ae4c0892b033a01e46d8402180260082067c3c9019d07161be8cf6804300843ae41b7827a18b20dac5a105c506c62ff85bc835f06742b141ad89421de20d5c26504de20fc1928d6b171d069e8b89204832701c403a8458812f333418d8096831f043472f412d809604b20b3c7310ce62a8c4fa88c3176625020abc5bb24e6424c09d9248829f003c63541498b223d2c266413b81b6159492d85be827313943f7835b253504de54485be825b08341c2412388be115a08dcb5500f226b208cc3f9032503ee55b8383157503ce100833f089d0136026822c81bb01e41c191a0803303cc00c80dd0ea21eca079c0dd180e006600c80dc81db14bc2a18d9d07b1039e29783c281c7428c2b0405984be157200cc0190047321c8b48e9e80371b4c20f40198032008c83080190046006c00c8059077e038c5f381b5034e1d4485780e70b6a1a2c243842c81cf04e400c805904d22e4c5f381b7077e034c0d3801b1a42172c177859501ce23bc0b340598032008c00c80f320c20162074c09b00d902661bf821880b3006c0738019027201640da809901da28940a7812c813311ac177829722ba09b404c907a80b3006400d846b0b8a0bbc2ca829d052a03a4071857f04d6) (q (ReplayFast.packedGroup 6 0x2ec04d41278002049c0548cfe824f03c46d9815b1d82000c09e81790cb642ac0b28001185630b432392791dce08d441a40f181e2040e67f8f3702063cea092c003212a18d45fb812505ee0b1417e8f2e8207000c1bc908b24a103c60788f3101f3000405440f1827a00040788b991e6e0d9408140f1827a000c67f908d1e6d03360018bfb0d7d03260008249110e3cf2061ccff00062fea04dc00302f2040c32f8db30d86002c1e7407f80020e8c1d587c31b65014e29689a9001a1b641e591870909011e1e384848083236c46f84f911b900be35086bf0551002672188f080073cdc03f800300823b040ad8e29001233fc01886f90f59002600180411d823ccc00091cf06ca002473380a91e62124c79c84190199002600180430002060c084400380123cc4023802f1cce36cc0208ec1000230ac61680a919fe0434714805301363cbc0c087eb027a05740af84931d4a177c79c80bb0006093479a8f25061a14541128b392109026e17e8303003206043f582eb062211f401280c30a4a40fc1128206805f04246d990dd1c5200dc6018ea50286011c8578011082e0004799802f1e6a31241b2806d0df100be0208ec1215e0094000809b1e5e0934792802f025e060204dd0af003e2cc418185b5040101fe02080659d8200040c0404780123cc40208ec117ca07ba004c00900770dcc79d4009801233fc6d9834900fd00266d983ab007601940078011008e3b9c79d84bb01363cac89b828d0c560024853409b9e660eac01d80411d820c24688832b0d521a5461f90911e721f3420c8417020e399a032cf3b00ca36cc0f08ee7075601fc34c876306123cca03fc3ab07ad01966d983ab00763cac0f483d10d7a18a403f820f04263c9485681c2808300040328cff0136399c0858e29015201147998f311e6e0c241b3801901923a940208db30282040a020c09b1cce042c714806519fe011400080a91e623cdc799830906ce00640648ea50176002c07c80f100821d1207cc06519fe00040548f311e6e3ccc18483671e76078477387630d320f5a005cf3b00020e8c04a820f0082078489d800b1dce3c941928327030e068a020cf2b03d208a4692400b83c244ec7738f25008212ec0c3800a81e33cac0f483d104861af47928649031608a461282048193030407880f7027a05541fd8db307560ca204dcf3b0136019467f8f37223a105c00080a91e663cc41b480cc8137019467f8001013602a479880c9002201b479b8f3301f20422064c00101523cc40648f371e66041c07cc365082e033688287cc819338a400080a902ea1c448e7801902d23cec7738f310976041c01f84171e660c241b48639055e1a5a054c37d0092340c0f084b88137019467f80010103011413b406582ea01741984051803203d2017c30504aa3cf2000c001005e36cc0538333005e36cc0538cff1e6e0cf48458064805f00047608f37067a00bc1e786c10cba05ec04d8e2900023b04028813d02820202017cf37075600bc798409b9e6e0004760833d006e05140818f31005e021e995807c805f014479b809f07460e9c8e48f3480030004017818d013e2acc6d980ad19fe02c47958f37067a31dc30e82470492090c3148f2f1e7a3c9440682d5040a146c1078d191e6900be04f8ab31b6602b467f802f01623cac79b833d1dce31dc10b861d0492090c3148f3d1e4a346403f83851e69014622180c9019a3a9404d8db30282050c7608e29015a02c4043805103cd021e000844301920334752809b1b66050c71480c3010e1e1c07c409b810e00042c58443019a115c23185dd0bb21e1c22e8ea5019204f404d80a91d8204fc71480c300964c1c3b0828b04d2288413583970259033600080c9027a033409982db05a6330479740c981923b0405681271b66021c79c83431e660cd479a40c9824e36cc79b80871e72000419e80c91cce040c798819708ee1b9c31f8f050681065e0438f3908323cca093c001024e032606490ae824f02a476080a711d205e432d90ab05b1040e1d5932b18c9021e0438cff015e3cac1238f2f04921cd479e4087800201742498ec1020602ac79582431e4a065c0e6858b024e3cbc1248f3d101a0b543c980cd2382021a093c05d09263b0408180ab024d0b6667f833d00c9073679b82d9067233fc0e68336867300040578f2b0492090c79e8f250bea0b5418040f9827a006407c42d99e5e026c04f82d91d822cc409342d99e5e0ce416c8cfe868338a400c80c306210ce679b81cd868a3cca040c7d71d4900060408f371e660d1c6d98355015a3b040008f31075600ec16c8f2f1e760aa435f86bd0d421ab431487cd09da0d0420b86a90886073216cc0af024f091c795400186aa02bc79583471b663cdc00083a71e6a092416c8f3c80030d540578f2b068e36cc79b833d00023b9c995913680030d541be80af068e36cc7998081067a30ac6168357000207d42648560800302b47608f37067a19d422183cf0d7a192435686290682482c5ac80011e6a38a42298339024e3a921abc37d0092109c211858d098e31d42188d4686ab02041a38103066f124c76041039b6633fc79b833d02ea0d5c19b865b0d7e0d5479883cf02060e8c1d38ea524be3cd21a0cb5900fa482c1a0435587560f421a3c081067a029c0548cff066e019479b833d21150d1620b84290fa6) (ReplayFast.packedGroup 6 0x187c3ba84e525361fbc021c35b08da47bc651403b856e1b6421a843f0876170c18d8011006e05fc23585970af2034c0ae803b00834bec6d3834f005d00ee01f803b253500fe3b282a11fae0dc469b403b863a0c6427286d507b60d6c20186c50da2107c08a824d0e82345a01bc2b72356027408e847301a6139494d86d50fde0f6c83891910639004615b85c3087e10ec18d846b0db20044852803b1731004615b843f0b8610ec18d846b0db200dc17f801117ca40a401dc0af02d5004615b843f239e10d408485c308760c6c235857b0db200442ed84cb078a00bc00a8034805f2b143f789af159a0f9473b4015861e127c087929b0f2213ec0174011856e10fc8e785c308d615e42be8c47186e124c81e8011002a348c90089a6806f473c07482b705d630dc81e93370026074459881e8806b0bfc05a849e805f37f472b8e5106ce392c0e28be505d6386c17f8113016a3902005c52d25b1001e23882f1011e0cbc11f4003962a1e149598fa8800300bc79980071e6a012c7148003067a442c86d8625000233fc0188060800300d409e80871b66002c760833d02a2058c0b0909f000e3cd40178f3322161a7c3198f370002060c5f28092806b002c032402f882e0424799800b1d82399c0178419025900be01f802f009638a473380071e6a3ccc0058ec1006a442c020863d0d5a18a4905844300763ce42228ea5008604f40a88db3006e01f2021c00b1d820d943ea81348083001c79a8f331cce00d41858363009638a405b80030002088c0808f391d4a01c44438140806b012c7148003006900fe7338f33000e3cd40258e29000600fc37c8035221500fe7338f3308323ce401dc00b066d00d6351864117f100be7338f370746001c79a800b1d820e9c1d28db31e62013c61883b1027a3a940258e2900163b040018be519fe1be40188061024a186a005c003000200bc6d9803b1e6200fc1d18c4f027a05e432d8035005e36cc799800b239e1be2005c0071e6a0c2c005403f9e6e000c1e986c10cba05f201dc02f1b663cdc0038f3500060e940288cff00760c641e786c10cba05e409e86aa806b3ccc1b2803f006a3cc201fc0071e6a0c2c79b83a5079e1afc005c00b0d420d7201ac365005e36cc79b800300020df4061865b0d7e00d40bc400b882e002c20c807e806b04f48718c4e8017002c7998035025e3cc201ac00101e2002e79c800b005e36cc0278f370006012c714803519fe00c403086250d8601bc00080c9014a3cac1e58f3d049e3c9402183d0805f012c0178e28806b0004054800b9e62002c0038f35009638a40018f37074a01441e78cff0d7a18a45ac91cf1b65002e0258e2900163cc401f8365000e3cd4799830b000610fc79b83a5079e1afc35086991e7613b419584d5096e1994020400b86ca001c79a8f330616012c714800300020df467f8f3b0062018400b861b21220d7c44386a8800f012c714800b1d82001c6d9802f828a021a003cf33012a00d479b80071e620d9c0058ec10746012c7148003078e0e3479c802f02f20f3c09e813f0d763a9415380c71ccd00d60058ec1000e3cc40018f37012a0f1c01a409580ea00040524035805e05e409e881f19fe0dd406683d4805f3ccc32b8155005e000c79c82a700fd00be003803b1e61002e79b8f330006001c798800b19fe00d431286c30286040c6d9802f1cce041c00880071e6201d400080a507923cf412782491e4a0aa47958043874644ea017c143005e000c0038f31001633fc01a861b212a088c096402f8096049c714400b820636cc0038f3100ea0004021806d06ca3ccc79d8309001600bc1af82a50d51002e00081031b66010c0368f33000e3cc418483650096002c71440938002010c0258e291e6200fc00187cd005e0e8c04983b1012a04f47528d2f017223cc19280de8287001c798800302aa186c01a814319fd055620b80071e6242443e68f328287105c0818db3000e3cc40258e290086473c1b28f3306121f34017800b87460ec475280b90015040e0038f310206105c7998f37075600bc3e64103809638a40818ea50286021a097c3691e75040e88e8e6709263ce40258e29016e001c79880031e6e3ccc1b382230832191486d8638800f012c7148003020636cc0038f33010e05140a18ec11d4a2f9467f86f905ce186c88e8e67054e04b62498f38824f02dc05c8e67223a3a92081c04f00020ecc0499141061a30b4235860d25d103e634986be810f3ccc79b804b1c5200dc07c8f3107560d9c04340f981f2040a003c30d082e01d40018001024e0d941be8f3319fe3cdc79d92510186186c35f909106ba0d8400386a9025e0f240fe8e66824f049c0968cfe824f049c03a8001054a3ccc20b8003009638a401b80610c3642441b081418d523cea097c00323a6190408082231d4a3ce48718312825b000423f4127800203c605486f8817702dc20c92330445026e1dc834e810342b40f08ea680ff04247334051806a31bc15d404b8002012c0408cff00a23cdc37c807f1e62104404d83a3079e030c35f409b80fe3cc402580030002313c4868db3061a494479a8625074e2022028c4390096014203fc04b000601fc01a8c6f216502065cc843900a1012e0018001027a03c46d9804b02b605547608ea5024e3cc479b81790cb642ac01a8cff007602047998e670612))))) (q (q (q (ReplayFast.packedGroup 6 0xf043f98613061a30a400a877d06020bcc02d87850526365449f40678a5a038a01fc0031306012c2968591106e038c30940038a5a158401f81d303be004404385590926019c025859100b6022c5b18ab1141e0bf42a48002811714b42b080870162286405240878a5a158424a849300ce00fc8b481930032077c3fe801700ea01bc0388fc91f8e3f0475982ed088a208a042c0170f321e2c42b882b03ee2102033c52d00ce132c4d4808520f204141e492d2810b0044296806709962f9424a8493087e158405889a9086a00fc02585911b4e08cc3a786d9230e0424242830303020f24206813d16c6054c3f7877280cf00fc296857b2176170a01fc52d0ac202c40c080671d4e160429684951b4e10d421f8019092616443be8109135214e48c68be50632471c24c8587002210ec0258b6302ba054c14e80d1024601fc142803f010a16ac043826301160944998917f0d12244a045c2630b5609448bf8af2810f27c44fa825113d627944758c88810b02144f889d713ba07ac4e8403f85fe2b24272803e810b02140438a411476290c0f58a3c810f09948ed92b5114902165388a6314ea07ac53640418b960102040d1c7009614e444a916905122c5442b882b108206b441d40678a5a02148568019135212540a4804b238e02c40c081530b222d8c8c6825b0a0214e4753857b0932161c15b84930246033c1e0828900ce152c0a688c1087210cc04040678a72155455885fb0f72215c3ec806705ea0a3a042d1c70a5a13348c684a917ca19aa040c081172a28dc56191db1751020658c8b0715fa07ac571407f81421552032c25f044d012e85682e3034a08247c74037800a38ec32c8e37053238d2015c6a91995005601b802b0029010e8cc82e4805714bc2318393037a0644259852100563004042902c802b0054231852f006e172402086b908a6010c2eb8577207d010e2e484630a5e0e3403a832d0bbd01062ca91de806f00541c680730779005629787d108c600542978037140e0eec297803708c617242ef80ab14c900de29780370fa100ee297855a806f15d42f8801508c614bc54783ba802b14bc174801504b600dc120823901160b5c2ae4037806e14bc23182e90b9245e42958015007608a43e8403b84b60ba4203852f047a022c443855c806f0e3403a825d204900562318193002a118c2e482e90a5e4a6422a4015827614ac35c4011856e00540768011114e1b6421a843f0876170c2d788a9113e226444e857d0af6165c452835b006e416c823847308ea1b2c45087030076228c29f894e8077117c22a852d21e231e485c8484806f0c64191831f11464d3c44d401181da005400882b7006e21b436c8435087e10ec2e185af10de218c42e88610afa165c434835b00760104433823b064621ac82d847308ea42e44324041802a0044076803710da0adc2e1857b00764d3c18c8041087e21742d78869086a218c1ad85970876218436c886f20b611d46b383b50726219201dc015002200dc15b80ed10da10fc42e85c30b5e21a421a886306b6165c2bd857d0876218436c886f10be488c18f86cb20b61bdc2398475141a219401d8866806f005415b803700c21b6421a843f0876170c2d7857d0af6165c02188c511ba238446b88d50096019418c91f480cb0054462835b11aa416c23984750a5a236487882968097236c27d87bc8087018415b85c30af216bc21d843f0db2163c00a801108d2010c2918abd008222f407a82ff016a012c06588b1117613ec720404b802a2212021c0150032018421d8435008622141318871116a22dc140819b033a31c445d404380c20adc2e185af00221b641da4037a69a00da020c2b70b8615ec97f4037874603b400a82b7006e220436c8435087e10ec2e185af110621dc43988750afa15ec2cb887d24460d6c18f86cb20b61bdc2398475141a21e443d803b88be14b48788454806f018415b8011074607c400a843b116a004400c843b01ea01e4002801501b6221200ac015086a018201ac7831c2100be6fe84dd1be1005600882b700c21b6421f843b0b8616bc2be85970032005452289cf149629244928a5714a247541ed835b0d8a1b3c368865520ce254c20f8473149a044c22f8457023e051a00ac2b9122a278c4f389e913de0f6c8c780fd06b628ba008c0610022027c23582b700c21b6421f85c30af215fc2d7801505d626846238be3005e01b400984b9044a324a017c061056e170c2d786d90afe005417589a117c611ac2bc8c47005e149410f81ec805f018415b85c30b5e1b642bf801505d626845f1843f013e12e200ac061056e170c2d7857b0af200ec21a8109087610fc36c858f013e11ac01b8497006a177c395815d0ab20f24816804117ca020400a802e80830adc02087ef0eea22c2020c2b7007e139405a929b0086187a01ac061056e170c2bc803b08d616bc2bd8435021210ec21f86d9013e176c020804b002b0c7401a87111732133c00a404b8bb611ac97d8da7069d00de03082b70b8616bc01d8435021210ec21f86d908d6124c00c80650bb6014401b804a80cb027c050875480c300641674051a39e05ca008c01100770adc36c830280230adc2e1857f086a1b64008866720ee123c6344011856e004421f843502121b6401d804b816a00fc458403b856e00442e1843f08760c6c21a86d90076) (ReplayFast.packedGroup 6 0x17c00488f509ba341a02fc01f0072011c001800f006e10d4005804b17564114031806700d61f04026802d15920dc4879805f09ba02040858cda80d7034c2e785d120fa1c2c0b68019036e2562033c02d006e003c160804d005a002c025804717560c6401c80370f82019c1b8836d06b6017c48288fb11ba18141c18419197d017e00f8039008e14b4002803f0f82034c0058351006e000c2c8809d0032170402f862680cf007c01c80470a5a001401f87c101a6002c1a8804d005a0c6401b800300961644029809d00321704098805f96c609ca029c067119e231c46884a109b2433c286404d805a14b4002803f0016012c0238bab063200e421a8037003e003c00187c1009a10ec1a8830700a6018c035805f142a021c033807b2009021e1ad836f120a23ec46e8605070601ee20c8e9480c74114031405f80d6002447a88f7200a355c74a8031016e02ec0da81c70c11014e8228bab1caa041c035899d0011013e098862706b6222a016c00b0096011c5d5802d007210d4296801f000a00fc01b8bdd0f823fdc0018ee1009a39446a78117001210ec1a880111f760064753819b063216442e083e304c209cc5b1862721960a442508383256a2392016c52d009a00b402780052555013e01b800b0096011c5d58011003e000c7db8ecb1a52045c2068066809b011c00f800b0032240a016c037007210d400f800b0096011c5d58003087639346518e15208a041c6fc811100ce0de472740058016011c01c8435003e10ec8228107009a011c01c843b001616442c08589003e15ec1f1804f208a129c48684a3086a131c25485bb006e003c001804b00a600b4002805f00f632a464b8419010a13740e88c9c810b2e8c5cb838316b501ee25b861480bf328c70a8df91c4a04440428066805b012c001800b001e00dc01c84350952128c02384c7003e15ec253843b121a16442c0858907c600b4027804d00a641142dd84b700be01ec0438ce3021632f2043c117031d01ee25b804b0006002c007801f006e00e42dd84350952128c02384c70876129c48690450b2216042c4857b07c600b4027804d00a6017c03d811706e21dec19d407b809a12dc02580030016003c00f8037007216ec21a84a90946011c263843b094e243482285910b0216242bd83e3005a013c029805f00f61374040810b03a2336a040c1d1196101ee01c801f0af60064023843b001616442c0858907c6411425180030a5a189c5b1907b0555017e004806700be01ec1ad890511f60e0c46e407b991e338c678814500f6083c10a82071a2d017e02f8371010202146d58145178d02163fa813d026a06e2040cd8b028a1d22033c8cb11a20e0c462405f80ce020402f86151cbd020630a8ede80bf106402f861b0c46425437580ff0a06072c0e88ec280cf368c6cf84191b05014e0358009142a26740298ee51bd63a6c0338f2280a7014c20c8de51dc23c7c033c1450fe9014e6c88e611cca0514840404d8072007c2bd8019008e10ec00585910b0216241f1804f005a4114253890d00962eac2dd8037001e000c25b8063009a39548028ee31fee379c03580531d29018e21a8106809b019c031813d009a0dc476d8e4d028a3782031c08106e2018c348850681033b6c5e38e8c80cf33946aa8ca51a92324465f810b00a7106419f404d81ea04c4002877b194901261ad82fa808f00e421a801f0a5a132c00c843b0096002c39284d30336004401b800f000615848d5831d009a03d40988ac90e3e23144fb8dcb163d00e601b801f0016012c023803904b20c74025800b008e000c00791ab0072012400c849708ce1e0c2ee801f00220c6482290f30102014c5048b6116aa18c473c806701f502063c189f117622e443188e791582019e130877d0535014e1c18a27170239e41318a7e8073012c00580190a5a15642b080850006003c8d58047092e119c3c180f50a72007c008803700ce020459e8949165227fc029831900722d2a042c52d18462eac18b40819caa394c1bc8ca480a714b42698317009a1c7a01cc7830022002c01c805304fa19dc35a83af0efa046a029c26314e500e6029803880cf1e0c469890b11be23f4436889311da41b418f80538d960b8473c404992d2257c1c1894a808f012c02d403f9b42133201bc01f001e002c001852d062a13348c684a7009207ec1a8401f801e000c21f8011235610e41b2804b096e006407a801f058638e471d83d501ca03e200fc0190096016c3c1400f809614b42ac90ad0796003c2aa91c70946074c914803e801f011c85682570a5a15641e58df3000610e400c800b00964a3c2398487112a37b421f8071001e007c037801101ee02040b481d30336077c3a980371e75011e005804b251e14b42ac85610796096c0298047090e31ac0a6806f00cd014e296855907961584005843b00a6077c0a78394808f14b42b0825b04be15641e584730016012c0238b7d010231ac026808500b60a52042c52d0ac215641e58c6b04b6002c025928f0b222d8c033c05b0109011e296803f81de1562005c003001614444c19169009614b41e6400b8006260c025852d001610fc4d48053079607542aa400b807e0534166800b108500fe025803f238e1df42968047174e0d2c0484047807e000c4c1804b0a5a471c2348047078100fe001898308d2012c296803f00ce)) (q (ReplayFast.packedGroup 6 0x15cc2b881db09e9013660b85d50bae174c5e5806f022e3cb402640338b1e165416785730ae2305462f8c6b00fe135462c84f51232074c0ed83c9183a2f2c0198c5a80ff30542c78595059e317c03f80e506ca2c54066800103a6076c60e8bcb18ba422c3f0407f8162089a039c09f044d01be0378bfe804b305401282dd04b601cc03f8c1d014a163c2ca885480ff00942b981d3245101ce2c7806080df2f2c0888c16804b16442b985930b2a096c012807300de005c3e78b9b012a309c6288bed0052085403f87970f361e5429d8c7a804b02ec05780250b1e16540f282cf18be316400084dd162a089c07240bb804a163c0618b150176163c03080c9019e077c60d84dd1841033e00080cd89ba3162061c0c304be163c0308d150192005c60080e48193309c0ef8c5e8187009405dc19b182a07b205cc5730f9e016c04a40a58b22163c587409584b616442c78595002e2e6c9418c26804b07640ed85d50aee175c2c785930ba616540308bcb03a2004c01280f7009a42bc5ff810d118200a415e82ff016a315a049c5a305f241aa025c01913c6012c21a8a4511622b2498a843b005d012e0018d46809300a45c48435001e2dfc5bb83e100522e2421f81f511ce0064508858f001629bc084826301fa16ac04a8b85009202ec1ad804b1cd1012653781f511ce2e140248b76807731a48d583c90e5645da014c02900160384235800f00b6150c3748d9d0a4a00ec151911b0e8205fc17e855d05d61b7a03dc52f08d2003c10c8661156646da01dc54318d600ea014c003007a00a400c800f005e293c4f68939014a2c02014c019007a000c663400b89d2002a013c6d10cfa098c41080fd056a137c20f400b8ae202e4005853724ee2d3a005c5ad0b6a16cc017800f00b626d400180c9162a030c00c8597001607d4013832309f6421c1318a53138e29e2013ca83173e33cc13191511181002e2d685b500b6000c01780c900162a0c5cf93151181002e2d6805b163200bc00785e106ca024c05c85ad0b6a016c4da80030b662c5406185710192002c18c807b263a230403080d914563544129400b8b8a15c4376852f22d2408c0058161130612241de400b8cca14bc81185c50ae21bb400c82f3001630f40138bd70051032602d801913e501ee1ff807b0d9502e62d6805b0b662c5400180c30b6a003c4da802f0032165c06489db143e28b45138a1713e228241c1934d12ee1a3c4f090470d961b1404186b51a1a02e2064c5ad00b629542d6805b001e16cc58a8003018616d44da802f259219c498188c0818f004496f40c3893612845dd40bb8b8a04640e840b992c224844ad8d4d125102de2708000810b36dc0428d131b7d029e58d8a5305f22a7a052c0db20a900be9a6801100062bac4c5801913ce06740528af1005e2bb452492df0cee1bdc9718bbc814b00640d5802f805e0b74578402fa30e16bc017843f003210d415b8aef13ce02dc052809501722bca052c9e71492098c21f8ac7056e000c575921f204a262c05381e5033a029205cc8b515ce292407e89e704c62b1c2c7800315d62b5c1a7820302562ba42e48109262206744c586a701ea032c6fb40b7916a10d45738a4901fa098c563800315d64bbc4c5921f069e080c0848e8a8093105c02440ab81b21592054c4890e81028621d85ad0bc212dc050809306ca170c0f2809d045d029e0ef85c2814b4c441bb837319e9028600c89eb269a178404980a109f613a436c82b7160a263c4198a4c814332ec00c8a23014232ec53e40a184c632ec36c82b70bc213a49a68093175e26ec0ce902526220c845af409d81c245a41de40958b5a170c2a384f303b2157a049cb09037e000c0fa843f160d02460018b008117109495340878426085c77840859b6e202c10a8ef68103164c2c7844080f71c3c6bb4043a17e46d48ab400781a6001a014c01908d217cc2f7800f0ae240d41db80292696081c02182f280db075c3f7406b801e3c6a033c01104f9018e06b888480bf00644ef4053a14a01b4053816e809b2fcc5fa85de8097137426b873e808f069c96f403fa18645b44bc403984c61c5a01bd34d10e100be2a0802e8017002c6dd40098b760022010c025004100be2d784f10a4a12442e1402d833a12740fc90bf0cee19c438786850a1e0954633401f84ca067485f86770ce21c3c34291670bce398a007c483235e144470084830006003c21d924b087e029459881f5015a08c2007c00f003e0064700854b112a2cc405682de803f006434e848308be07fc2be84550d720bf2007c0190d3a3804241845f0bf617f4007857d0a9611548f38ab10d7204cc01390250735003e058848308be17ec2fe857d08aa0f24007401581962452007ce010149002e00a81b280130184094400588d22af2001c005000642b42888009238e128c005857d03a613d2005c003000a117c8568497090220946354009800a117c001804b0a5a125c2408484800b00e43e0843b0a5a00e40028ea7008e007c00581890012012c5d5803f00c60d44183804d005a0c6421a85bb006e003c00184b70032240c02f802f0a061c24848850506e232946549099192d00be26e835b005e383464e811100a5017e5648371194a327426e8084801300e40028ea70f82062400f8039008e00dc21a800b00962eac03180670f8201340168ac906e2) (q (ReplayFast.packedGroup 6 0x12c19083a30a4a003c0bb800101460e0c030805500b222347d7405980920184001800900960c841d18525001e05dc00080a3070601547e18faf189a3edc3d981d1016e044a02ac049057d00ae1d185c5005601542bd800b24fa29ea015c5430a4a0e8c007802b001601bc3ff8059015100ae2a185250746003c2e289d9005601bc2fc82d1019900ae2a1857b0b6631b40898be300c20afc0154055801e03cc02a404381da0674021810080d301a4219804b096e032400782190e3a08ac217807b0002028c29c8113020a13ec557861101fd03260348433009610bc849811500c209fc17740b989861b3c2b5928680d310cc02584b7022e171c2928219023203b42f4842f019e032405c9093252e000408282ef023203b406d890904b6059c36581130dee01a208bc0a3033610cc02580fb023203b429885e90192000412d8239048207cc03b8117204a03e207dc0a3009612dc00c800f0e3a08ac21780010a72044c27d934d00f6041455780fb033a262203dc1a100f5046e06c8114823306741774117893a0e0c8aa832106b1001e3398687000d00260048b0e80d7002403541158012230201ac0090069044e0048b148223002408d410f801228ca086c009142d041e00489b4820b002416341038012287a080c009154103fe0048b5481f7002450440f980122b8a07bc00913e503c60048a5481df00244d640ed8012265a073c00916390346004893e817f00244db40a580122552051c0091631009e27d804a80130024013408384b6155a02bc3e90001002621c80030012015a02dc8ab217e2212004d34d001100f622a800080531e1c0004009807a029404184b70b76002402d85c70a4a35ac03081c10052302c05192a4814b12dc2dd87310012016c6b5806100523f9c6c485be805310e401440a38ce6212c0ce92df09f242fc51f4083807a0bac23580a50105027605f8ae481330c7c02540918a5e0242035c6830bf617e458a84730a72366a024c04901da10fc06940498132122421f80e9014610fc36c81e3239e03b404e804b08764d3407380d101de1db40788f9d1e4237a4024828d03ba06147af404981da027421f804b08760c7c1d480492006149c03540f1813a10ec9a6843f00961db4076898906d2343c18f806b09a20122077c0d1087e012c07691cf0db2078c073809d013211cc21a934d001e00047f88fe5131203bc001855f0a8e26cc1ad89c281df13ec3fd855f0a8e27243028af881a310ec9a6843f009603b48e786d903c6039c04e80ef01a203c44c4836d1bb20e9c7f187fb00d503c636c81dd048a3d3a077c3730eda0d9c6f28f1f1f360eac146818503ba3d52073c0ef01ce0dcc1b38de51e3e085c7cd40e781a2039c1b68ddf042e3c62077c0ef01e20da47ca8f15042e376a078cf9d1e42085c6f440ef9bc63e6410b8f1c81db027421f843b01bf000c1a7409d8b5a027204cc0030b5a10ec21f80e1013a0d3c06f80990ac203a42ec8c692066125a075c19d0505039e78982171bb1039666884451a81038e1788f8481bf037c0f286d881bf10fc21d834f01a70c7402540d19f2e0db47c9403b8022034401d800315ee00cc0ce843f0876012c017827f116d028600085c9014100ce0198afc800f42fc861819b000d00ce0018af70b7600cc068c01913d100ce57e803300b500ee9a6898c80672bf401980110b8e0b7405d809515f20d344c68a9709f204da019c00300650096012803a819f009443f40cd804a052a064c025106d030e01287f08177009435340b9804a1bb2052c0250d4902860128c84812f009441a4093804a3772048c0250bbd01962d5891a804f000c004c027009613fc01e805b0b760024007809100ca018404980190bfe16fc2178a5711862a8c4fa872f15fe098c33e82f722c1024e3d282eb01d64b82032c009001e01940258027005e0024007809109fe04a449881ba812316642cf8a568013012c01384ff00020024014802f183e1b3439c85ff01ce025c52b4009803200940258027007a016c43f84ff085e39242dd80610b7e1cc433986f3001202440498a0d05ba44ba048c025085e392401e84ff00b616ec43f8061001216fc39886f30ce6024c1908d7f0121024e52389e525be2622048d1f3033227bc4c992df14a1009e527801913da16ec679805700b6012c8fd800f085e000457b88bb004e1f1c585402787c2167c27e8027146901be2a185f680af00a48fd400180062c040128a4d003227ac131800101422c2403788b90022024457a8057005e478c33f8d7f01262a62048c4350001015e21d800180022c1c16e8b0280030094037925d16122c1c014846f00b61a941758543168a029426a80910252052c2bd82bf18da2f8c116800100ae01bc92e8b09160e00a45a280190a8a263a058c0251005029600c8812812b00946bf4081864201fe21c804a80df01bc45c40738646012a037c06f160e00f4048406f886a2bd421d806f005e4c54526406f803227aa002c025000900ce02d84e9007a47ea012d327006600940404033817200ca032c5ff01cd01363c18029036100ce60a858f0b2a0b3c62f8033004a01bc032804d03b6000403980cd162901ce012858f0b2a0b3c0198c5f00ca01340728073014501962c788c100ca0392037c0330b1e16541678c5f004a15c4037804d118203948e68c6a80df) (ReplayFast.packedGroup 6 0x46ac0b483a106f634d404e400f807a003a010cfad08fe34a200ec01d03520082006c04f039d0016006800480a310dc002404f8b5e0012024c5db11fd00c624b80311fad01166018c33011500c67ee808701523f3c5f28d3680130044002843f000a002400c80451c720104018843500f2013a018c057009201040228e3917ca34ac0188be51a5604f4004849300a2373c87b816302a20162028cbc90c3a18a403e83a301bd01260028041008a0064024843500f2014c2358fb900d6473c028816904420bac09c8fa480f303840024053800a10d402080451c72002400c9187009f013c7dc40459f72001400480190db23f1c0358087008a3ec42088311120603d4060847100a60bac05a82fd1f490166081806e8013004401e8059001234aa02cc005087e001400c801100b201840828e39008a33e47c58049087647e407a80c108d6014c1758301048e3e92030c0052312042202cc005015a004421f847f00af3ec47dc80871f8d010621d8004807b10fc0024035886a0012019c0051a3e170a010c2370041003e035800e8053161c0494017802e00a4019803500fe045c66b40359fd6111475b4033816e02940724029805202dc0528d448053356403f8fee802f042c5da80bf0239003e694800980d63eec05b8fb8800f461c002c003269a0014007800701f20024030801901ee02e401a8032800b0064003800901f203b407b800501a201e4040819d022a018406a8a6701f628ac0644007a43e006407680290146018408a80070012034407b80d5002d00a607680f71ad600240308115000e001421c800b022603cc24d810f01aa4a5a003c00b05de003c0028029001600ac01d80e70202388c01e80070da6254c050403d9c46003c08082650016039c002802b00760024076819d022a09ec338867d133e03c2019c10104ca03b40ce827b0cee1bdc1648033022500a69a68029001e040407680b9007a00240ce806104ca00a40078005005600ec03d81130066021c8c980ce8067099498887e5014500a6030934d01da002c94b811b01f200240028081005201e402c811b00160024002802b0066046402b85e30bce10e4020809107023104051849d048e4bc2014c02900b3002c073405780120014040800b023201e406e80a300ae044c6208bef070207cc7358d0c8053046c0058009000a00ac0768033252e046407c8081005203740518057022631041c08c531c5a343202bc059000900a603c85a3000a020401480410702015c0518c410226016621c807a80af213437886fb0e8619bc0834041800a020468686b300b200f600c80f68053001402b80790102119c23985e5005200f408f83810d6e34348d088170d661ac42b580a300b21a14165852501ee0104080411b8236487c00284390016002401580ed0066046403d81131ad6028c24e8e0f0de21c346bb411ba43e001421c8087000a10e4079800b0012321c6b38d6b0a720e040518817093a1c5407686ef0232130a02cc05900ae4bda048c009022603cc04840b98872001201ec0570079024603d84be811311c4048406984e20222026c3db0b46183a002c0050032002c01780e701ee0134080806900660f6c2d18003001202e436290570936127408980cf9ad6028a05cc069208e00ca026c02f269a01a401d83db01da006407b800500060024007819d009a4a5405c8404800b0064005802f01ee01a401983db00060024192811b01f2033c00280ed02321004030922c819f01a401980f702020994711915102290326089876f014501ae03580a9019a34aa035c0c91a590006035923f000101a603480ce823b3afc80384452005045e6a984451ab100ae00184310055044606c80fa8207040c7df408b81160002087c19d22e603aa086ce3b1c6a033471c410b9aba1cdc66c41078bda142c10d41059ce6042c76641039f8a111475840dd893a03b408c80f901ba4a5a01ec059007903fe00c89ee81f703ac8b882c881e7044c0138008819303247e340ef8882038618d85c2819f000c004404b86ce012a066c36d009503261b7804a817f0dd402540b786f2012a054c371009502961b9804a810f0da4025407f86ee012a03dc35b009501de221848e8003115c000406f88b20002035c45b00010166230800080ab117c00040438462012a011c023008636e41088dc28087021c13740358642012a015c0690011008e7788dab04263be2005c0230015005e0ce8a2b01d60c6433b87f30cda01dc0ab821c8017002c02480f8801f0254004400b809200ac00780010092028c1c1804300aa041c00580350bee11cc22386dd0dde038400180090032005c30c8e0f00b2279a00bc017050d00d6024800f0002028c021800b07060154083806b01c20e8c0018009003214e42a385f5102e044c38a86ef0d922834025806f002e31a402681af014a4d346be8111006901be1c180030012205c38a86ef0746159c7078279021a01660ce934d01dd015602480a300060024219822b0e3a012c07d81130a7213ec28c4043801e000402480030012010c29c85470a86044c0518383102e1c543778a0d00fd010e21c801900921564298800300121494051849d0bb610bc00780010096018402a857f0b66044c50684fb0de2417c386915503e60164807811f207e010c08740598ada0f8408192ef017d015602480030012)))) (q (q (ReplayFast.packedGroup 5 0x98c33f8013002a00ec36985e50835005624d82630b4200ac017804922fe00ac01781c90936098c014819f002a0092014c4c1005100c600284db00a600c402bc041005d00c633982630b42126c391803107fa4382024c02b00a201cc0174015817a03641ed83df0c11001602b805304c614e402c8005005e01cc13a896b001a0092002c05300b2009c24d82630a761684015803b00f6139c3838617002a01242f58fff000a22fa02cc05300ae126c13185a10a72016421c802e80b3014401d83db0e4619fc024896b10e1015e02982630b42031c0ce86770ce21bdc33e910f09b6179c00a40538a7614e40018121161900460088110809f0044133403f802200fa023c011008d012e00880ea809300440324043802202aa01cc0110329007e008801e805b00440164033802200e2018c01122d900a600892c0804b0044951402380224582010c01123c5007600891da802f0044907400183ca000200ac0110561004e00882b2801b25bc06c88708013010401e8003001a2f9402180090cd10036004803d2066034a004d34d0002002c00a82ff0012004c24a8493007a0104001800d01a608348e781e503c6005c0368031009602947ec401780160bfc00b801d019a00c47bb8f151f2a08443c6401d85fe02cc3c68fd2802f0bfc011878d1f9900560008013009e00f400582eb01a60c0c0ee84f309ea20440144009807a124c24a8013001205fc00a400980e201d40748008802b12ac027854f09dd004e00981530082000c01e834f053e41f404440138082000c01e834f18aa006441884950926004c2ed809b02e1004e009809702e20d4c30340138ba20094643400f8022016a000c0610001002600b806e800f023c071808280030064020800101ea00f400380110219001e065801500c600ba000c0010022003a000c011000200f4005800906063e840668fa8800300f401a8007239e11ac020800b0032000423f8be5015e05cc17882eb0f1a04e45e9801d0409000601e91cf08d6010400c800105d605cc0bf80090026012c0528fba8027017401e8021019a3eca000c03d008200d400582ff0002078407780330012016409c806d1f590006005803d239e11ac02080350032004c5cc91f9214a49bc04f80c1018a46ac0b980770092001400040138012002c17f803d239e11ac029901702b2012481e93370186004c10580850f1a0162029c009007a473c0358053266e015a035c00b05fe00f405a80599f3e02947d44057807a473c029903d00260234004800b05fe00f48e780410032015c7cf8dc71c66387c1d5897101b2268a02bc00b007a473c3c682050109014e00582ff006a) (ReplayFast.packedGroup 4 0x22f454e826500250086020802f00e600248d5803508e600ec1ed89fb245e0334366905b262e010c44b401b808200bc000800515be22cc5498d6b01b209945709293269a262200ac8bb002a010401780011616001406c8009006a260c01d847307b61e745274015808200bc0028add007a004c1318a4e802300ec02686708003015c008803d004e00140008073008e00dc008803d0002001406c8263002900460208001000600140088051117600ec98a802e8023004400188ba8023010401780050002004401a803a802316a413183db01fa01ec010801a8003000c5278057000a00a40188001063200440154001a04a00041bf4031800a00ac0088325148d00ae9a6897a805300140398011004e09b401b40118022225a00ac073004900160208885005e00f401489cf001627d42d2934d12de000c4f680350076005400280ff001235ac4f8804f00be025448a80f501ae426c034847300aa01144c1834f1bed001624d8027000a01ec25e910909c500a6020800313da00bc01e8072802b00644e780fd0075004e04c80d90049001600284d50a72048450240058032001429d89f10a4a4a32002c00509c2136c00985eb055a3a446198ffe8027001426d805304c61684018867f0026005401d802907b6015a014c053000a136c27080310b42)) (q (ReplayFast.packedGroup 3 0x22fc01688aa800f01042388006802f010401780d904c6002c98186710cf619f4009803b07b6008c2d5856f093a029a009c041005e0124012400f808200bc0008005153a002c58b88bd14a24a6c2d280d90066092c01c400d807a010400a802f00e6005c0208015002600bc0398005012a00d401d90470d961b3c35a867b00360eb41c086070176007406c800d033a003a00ec04b007d006e020802f1526007445940138082005401780730026005e9a68041002a00bc00280cb004a005c131819d12f5004e020802f00e6025400d8095004e35ac0208095000a009c01780210ad6127400988be804f01040178001000a) (q (ReplayFast.packedGroup 2 0x1046b5802f0196002c00488bf001e294a005c0410196002c01788c314ae003e1319315002600ea004c041093a032c01780110ada1004365870f243e35da003c00d002a02c400780091ad6001a008c041005e019c0098010800f002c006801501620014003801b002e25ec52b8a53003e28e200dc00510e2) (ReplayFast.packedGroup 1 0x32000c020800d002a00bc0008005000e002449d80db117a003c5284009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32656 : (runProg 6 (evenMask 217) (s32656,get4 s32656 0) p32656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h23 h32 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s32656 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4468 u32 32) u96 96),(R Z7831 u99 99),(R u1 Z5 1)⟩,⟨Z1058,Z5363,Z1058,Z1058⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6200,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),Z7056,(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u56 56) 64)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4782 u76 76),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5495 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2429 112),Z6716,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3575,(R Z7263 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4892 u76 76),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5626 u32 32) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2687 u56 56),Z6809,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3787,Z7523,Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5221 u91 91),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6901,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4072 u32 32) u96 96),(R Z7676 u116 116),(R (R Z4072 u32 32) u96 96),(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z5389,Z1104,Z1104⟩,⟨(R Z2214 u44 44),(R Z6374 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4805 u76 76) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1343,(R (R Z5519 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u57 Z2518 57),Z6739,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7300 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z609,Z4950,Z609,Z609⟩,⟨Z1724,Z5654,Z1724,Z1724⟩,⟨Z2769,(R Z6832 u99 99),Z2769,Z2769⟩,⟨Z3833,(R (R Z7559 u104 104) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R Z885 u20 20),Z5257,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,Z5806,Z1923,Z1923⟩,⟨(R u57 Z3029 57),Z6940,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4266,(R Z7734 u99 99),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R Z5427 u91 91),Z1128,Z1128⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6452,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3427,(R Z7143 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1435 84),Z5582,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2584 u58 58),(R Z6759 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3692,Z7413,Z3692,Z3692⟩⟩,⟨⟨Z654,(R (R Z4990 u32 32) u96 96),Z654,Z654⟩,⟨Z1752,Z5694,Z1752,Z1752⟩,⟨(R u120 Z2852 120),Z6857,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3875,(R Z7598 u99 99),Z3875,Z3875⟩⟩,⟨⟨Z910,Z5291,Z910,Z910⟩,⟨(R Z1974 u104 104),Z5864,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u108 Z3107 108),Z6983,(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨(R Z4328 u91 91),(R Z7757 u116 116),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4741 u76 76),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1235,(R Z5450 u91 91),Z1235,Z1235⟩,⟨(R u126 Z2380 126),(R Z6564 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R Z7200 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z464,(R Z4858 u76 76),Z464,Z464⟩,⟨Z1497,(R (R Z5604 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2632,Z6785,Z2632,Z2632⟩,⟨Z3739,(R (R Z7472 u99 99) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z692,Z5045,Z692,Z692⟩,⟨(R (R Z1790 u3 3) u39 39),Z5730,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6884,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4008 u76 76),Z7633,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R u84 Z1008 84),Z5338,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),Z6032,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7016 u99 99),Z3211,Z3211⟩,⟨(R (R Z4428 u32 32) u96 96),(R Z7796 u116 116),(R (R Z4428 u32 32) u96 96),(R (R Z4428 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4482,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u87 87),Z5371,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u108 Z2164 108),Z6244,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3323,(R Z7063 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z288,(R Z4788 u76 76),Z288,Z288⟩,⟨Z1320,(R Z5502 u91 91),Z1320,Z1320⟩,⟨(R u112 Z2435 112),Z6720,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3593,(R Z7267 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4897 u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z5631 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z6813 u104 104),Z2719,Z2719⟩,⟨Z3793,Z7530,Z3793,Z3793⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5236 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5777,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2962 121),Z6909,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4104,Z7691,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5396,Z1108,Z1108⟩,⟨(R u108 Z2222 108),Z6404,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,Z7097,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4812 u76 76) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1349,Z5523,Z1349,Z1349⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z7326,Z3658,Z3658⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4964 u91 91),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1734,Z5661,Z1734,Z1734⟩,⟨(R u126 Z2806 126),(R Z6841 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3840,(R Z7576 u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u84 Z894 84),Z5268,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z5816,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z6951,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4282,(R Z7739 u116 116),Z4282,Z4282⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6470,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z7149,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R Z4840 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5589 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2605,Z6765,Z2605,Z2605⟩,⟨Z3710,Z7444,Z3710,Z3710⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5000,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1756,Z5701,Z1756,Z1756⟩,⟨(R u120 Z2857 120),(R Z6863 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3890,(R Z7605 u99 99),Z3890,Z3890⟩⟩,⟨⟨Z932,Z5303,Z932,Z932⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6993,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4366 u91 91),(R Z7766 u116 116),(R Z4366 u91 91),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4746 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1268 121),(R Z5462 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6584 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3517,(R Z7220 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z483,(R Z4863 u76 76),Z483,Z483⟩,⟨(R u126 Z1535 126),(R (R Z5609 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2639,(R Z6791 u116 116),Z2639,Z2639⟩,⟨Z3754,Z7492,Z3754,Z3754⟩⟩,⟨⟨Z699,Z5052,Z699,Z699⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4018 u76 76),(R Z7645 u99 99),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5343 u32 32) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6068,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3221 64),(R (R Z7029 u104 104) u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩,⟨(R (R Z4436 u32 32) u96 96),(R (R Z7801 u99 99) u116 116),(R (R Z4436 u32 32) u96 96),(R (R Z4436 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5376,Z1077,Z1077⟩,⟨(R u108 Z2177 108),Z6272,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3331,Z7072,Z3331,Z3331⟩⟩,⟨⟨Z294,(R Z4795 u76 76),Z294,Z294⟩,⟨Z1328,(R (R Z5509 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6725,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3613,(R (R Z7276 u99 99) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z551,(R (R Z4924 u32 32) u96 96),Z551,Z551⟩,⟨(R u65 Z1695 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6818,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,Z7538,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5241 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5784,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4204 u32 32) u96 96),(R Z7703 u116 116),(R (R Z4204 u32 32) u96 96),(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5410,Z1118,Z1118⟩,⟨(R u108 Z2271 108),(R Z6422 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4826 u32 32) u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,Z5528,Z1363,Z1363⟩,⟨(R u121 Z2550 121),Z6751,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3671,(R Z7357 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z644,(R (R Z4980 u32 32) u96 96),Z644,Z644⟩,⟨Z1740,Z5666,Z1740,Z1740⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6848,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3859,Z7589,Z3859,Z3859⟩⟩,⟨⟨(R u84 Z902 84),Z5277,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1956,Z5833,Z1956,Z1956⟩,⟨(R u121 Z3047 121),(R Z6957 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4296,(R Z7743 u104 104),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2332,(R Z6486 u116 116),Z2332,Z2332⟩,⟨Z3454,(R (R Z7156 u99 99) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z436,(R Z4845 u76 76),Z436,Z436⟩,⟨Z1475,(R (R Z5594 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2611,Z6771,Z2611,Z2611⟩,⟨Z3716,Z7453,Z3716,Z3716⟩⟩,⟨⟨Z680,Z5016,Z680,Z680⟩,⟨Z1760,Z5712,Z1760,Z1760⟩,⟨Z2865,(R Z6868 u99 99),Z2865,Z2865⟩,⟨(R Z3984 u76 76),(R Z7612 u99 99),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5316 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6002 u99 99),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u126 Z3199 126),(R Z6999 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4384,Z7773,Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5469 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),(R Z6602 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z7251,Z3563,Z3563⟩⟩,⟨⟨(R Z487 u76 76),(R Z4868 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1546 126),(R (R Z5615 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2661 u116 116),(R Z6799 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,(R Z7505 u99 99),Z3775,Z3775⟩⟩,⟨⟨Z703,Z5197,Z703,Z703⟩,⟨Z1828,Z5748,Z1828,Z1828⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4032 u76 76),Z7654,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z5348 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2123 121),Z6124,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3255,Z7040,Z3255,Z3255⟩,⟨(R (R Z4448 u32 32) u96 96),(R (R Z7810 u104 104) u116 116),(R (R Z4448 u32 32) u96 96),(R (R Z4448 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5381,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2207,Z6316,Z2207,Z2207⟩,⟨Z3341,(R Z7077 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z298,(R (R Z4801 u76 76) u91 91),Z298,Z298⟩,⟨Z1338,(R (R Z5513 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,⟨Z3635,(R (R Z7285 u104 104) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z558,Z4942,Z558,Z558⟩,⟨Z1712,(R (R Z5648 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2758,Z6823,Z2758,Z2758⟩,⟨Z3808,(R Z7544 u116 116),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5246 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨(R u57 Z3019 57),Z6926,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4248,(R (R Z7713 u99 99) u104 104),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1124,Z1124⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z6432 u104 104),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3420,(R Z7132 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1397,Z5549,Z1397,Z1397⟩,⟨Z2563,Z6755,Z2563,Z2563⟩,⟨Z3679,(R Z7375 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z650,(R (R Z4985 u32 32) u96 96),Z650,Z650⟩,⟨Z1746,Z5674,Z1746,Z1746⟩,⟨Z2825,Z6853,Z2825,Z2825⟩,⟨Z3863,Z7594,Z3863,Z3863⟩⟩,⟨⟨(R u84 Z906 84),Z5284,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R Z3069 u91 91),(R Z6975 u99 99),(R Z3069 u91 91),(R Z3069 u91 91)⟩,⟨Z4308,(R (R Z7749 u99 99) u104 104),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4730,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1220 84),(R Z5443 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2345,(R Z6542 u99 99),Z2345,Z2345⟩,⟨Z3470,(R Z7170 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z456,(R Z4851 u76 76),Z456,Z456⟩,⟨Z1487,(R (R Z5599 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2619,(R Z6777 u116 116),Z2619,Z2619⟩,⟨Z3733,(R Z7463 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z686,Z5021,Z686,Z686⟩,⟨Z1764,Z5717,Z1764,Z1764⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6875 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R (R Z4000 u32 32) u76 76) u96 96),Z7620,(R (R (R Z4000 u32 32) u76 76) u96 96),(R (R (R Z4000 u32 32) u76 76) u96 96)⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5323 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u126 Z3207 126),(R Z7009 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4416,(R (R Z7780 u99 99) u116 116),Z4416,Z4416⟩⟩⟩,⟨⟨⟨Z267,(R Z4776 u76 76),Z267,Z267⟩,⟨Z1302,(R Z5479 u91 91),Z1302,Z1302⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),(R Z6680 u104 104),(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3569,(R Z7258 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z491,(R Z4874 u76 76),Z491,Z491⟩,⟨Z1566,(R (R Z5620 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2668,(R Z6804 u116 116),Z2668,Z2668⟩,⟨Z3782,(R Z7515 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z780 u8 8) u15 15) u48 48),(R Z5208 u91 91),(R (R (R Z780 u8 8) u15 15) u48 48),(R (R (R Z780 u8 8) u15 15) u48 48)⟩,⟨Z1837,Z5757,Z1837,Z1837⟩,⟨(R u121 Z2954 121),(R Z6896 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4046 u76 76),(R Z7667 u99 99),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩,⟨⟨Z1032,Z5353,Z1032,Z1032⟩,⟨Z2131,Z6172,Z2131,Z2131⟩,⟨(R Z3259 u128 128),(R Z7046 u99 99),(R Z3259 u128 128),(R Z3259 u128 128)⟩,⟨(R (R Z4456 u32 32) u96 96),(R Z7822 u99 99),(R (R Z4456 u32 32) u96 96),(R (R Z4456 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4470,(R (R Z7835 u104 104) u116 116),(R u1 Z7 1)⟩,⟨Z1067,Z5364,Z1067,Z1067⟩,⟨(R (R Z2160 u44 44) u58 58),Z6212,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩,⟨⟨Z284,(R Z4783 u76 76),Z284,Z284⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5497 u91 91),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 Z2430 112),Z6717,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3579,Z7264,Z3579,Z3579⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4893 u76 76),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨(R (R Z2688 u20 20) u56 56),Z6810,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3789,(R Z7524 u99 99),Z3789,Z3789⟩⟩,⟨⟨Z811,(R (R Z5222 u32 32) u96 96),Z811,Z811⟩,⟨Z1879,Z5767,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z6902,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4080,Z7677,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5392,Z1105,Z1105⟩,⟨(R u108 Z2216 108),Z6390,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4807 u76 76) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1344,(R (R Z5520 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u121 Z2535 121),(R Z6741 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7301,Z3647,Z3647⟩⟩,⟨⟨Z618,Z4951,Z618,Z618⟩,⟨Z1726,Z5655,Z1726,Z1726⟩,⟨Z2770,(R Z6837 u116 116),Z2770,Z2770⟩,⟨Z3835,(R Z7564 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R Z887 u20 20),Z5258,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨(R u57 Z3030 57),Z6943,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4272,Z7735,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4648,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5430 u91 91),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨Z3428,(R Z7145 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5586,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R Z7416 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z657,Z4992,Z657,Z657⟩,⟨Z1753,Z5696,Z1753,Z1753⟩,⟨(R u120 Z2853 120),(R Z6858 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3880,Z7599,Z3880,Z3880⟩⟩,⟨⟨Z915,Z5298,Z915,Z915⟩,⟨Z1975,Z5871,Z1975,Z1975⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6985 u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨(R Z4350 u91 91),Z7758,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4742 u76 76),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1239 57),(R Z5454 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),Z6572,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z7205,Z3491,Z3491⟩⟩,⟨⟨Z472,(R Z4859 u76 76),Z472,Z472⟩,⟨Z1498,(R (R Z5606 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2634,(R Z6786 u99 99),Z2634,Z2634⟩,⟨Z3750,(R Z7477 u116 116),Z3750,Z3750⟩⟩,⟨⟨Z693,Z5046,Z693,Z693⟩,⟨(R (R Z1791 u3 3) u39 39),Z5731,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4010 u76 76),(R Z7636 u99 99),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z5340 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2097 57),Z6036,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3218 64),(R (R Z7017 u99 99) u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩,⟨(R (R Z4430 u32 32) u96 96),(R Z7797 u99 99),(R (R Z4430 u32 32) u96 96),(R (R Z4430 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4484,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1074,Z5372,Z1074,Z1074⟩,⟨(R u108 Z2166 108),Z6248,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3325,Z7067,Z3325,Z3325⟩⟩,⟨⟨Z289,(R Z4790 u76 76),Z289,Z289⟩,⟨Z1322,(R Z5504 u91 91),Z1322,Z1322⟩,⟨Z2439,Z6722,Z2439,Z2439⟩,⟨Z3594,(R Z7270 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z547,(R Z4899 u76 76),Z547,Z547⟩,⟨(R u1 Z1672 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6815,Z2735,Z2735⟩,⟨Z3795,Z7531,Z3795,Z3795⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5237 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z5778,Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z6910 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4116,(R Z7692 u104 104),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z5404,Z1110,Z1110⟩,⟨Z2234,Z6410,Z2234,Z2234⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,Z5524,Z1355,Z1355⟩,⟨(R u121 Z2544 121),(R Z6746 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,(R Z7336 u99 99),Z3661,Z3661⟩⟩,⟨⟨Z631,(R Z4965 u91 91),Z631,Z631⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨(R u126 Z2807 126),(R Z6843 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3841,Z7578,Z3841,Z3841⟩⟩,⟨⟨Z897,Z5273,Z897,Z897⟩,⟨Z1937,Z5824,Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R Z6952 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4284,Z7740,Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6472,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,(R Z7150 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R Z4841 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5590 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2607 u116 116),Z6766,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z7446 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5010,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1757,Z5703,Z1757,Z1757⟩,⟨(R u120 Z2859 120),(R (R Z6864 u99 99) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z3974 u76 76),Z7606,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R u23 Z935 23),Z5306,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u71 Z2023 71),Z5990,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6994 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R Z4370 u32 32) u96 96),(R Z7768 u116 116),(R (R Z4370 u32 32) u96 96),(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4747 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1270 121),(R Z5463 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6592,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3527,Z7221,Z3527,Z3527⟩⟩,⟨⟨Z484,(R Z4864 u76 76),Z484,Z484⟩,⟨(R u126 Z1536 126),(R (R Z5611 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2652,Z6793,Z2652,Z2652⟩,⟨Z3756,Z7495,Z3756,Z3756⟩⟩,⟨⟨Z700,Z5053,Z700,Z700⟩,⟨Z1822,Z5742,Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4020 u76 76),Z7646,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5344 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7034 u116 116),Z3231,Z3231⟩,⟨(R (R Z4438 u32 32) u96 96),(R Z7803 u104 104),(R (R Z4438 u32 32) u96 96),(R (R Z4438 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨Z2180,(R Z6276 u104 104),Z2180,Z2180⟩,⟨Z3333,Z7073,Z3333,Z3333⟩⟩,⟨⟨Z295,(R Z4797 u76 76),Z295,Z295⟩,⟨Z1331,(R (R Z5510 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z6726 u104 104),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3620,(R Z7278 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z552,Z4936,Z552,Z552⟩,⟨(R u65 Z1703 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6820,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,(R Z7539 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5242 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5785,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4220,(R Z7705 u99 99),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z5413,Z1119,Z1119⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z6424 u99 99),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3413,Z7128,Z3413,Z3413⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4827 u32 32) u76 76) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1364,Z5530,Z1364,Z1364⟩,⟨(R u121 Z2551 121),Z6752,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3674,(R Z7360 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4981 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1741,Z5667,Z1741,Z1741⟩,⟨(R u126 Z2815 126),(R Z6849 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,(R Z7590 u99 99),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z903 84),Z5279,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,Z5837,Z1957,Z1957⟩,⟨(R u121 Z3055 121),Z6961,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4298,(R Z7746 u116 116),Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2336,(R Z6488 u116 116),Z2336,Z2336⟩,⟨Z3456,(R Z7158 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z440,(R Z4847 u76 76),Z440,Z440⟩,⟨Z1476,(R (R Z5596 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2612 u116 116),(R Z6772 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3718,(R Z7456 u104 104),Z3718,Z3718⟩⟩,⟨⟨Z681,Z5017,Z681,Z681⟩,⟨Z1761,Z5713,Z1761,Z1761⟩,⟨Z2868,(R Z6869 u104 104),Z2868,Z2868⟩,⟨(R Z3988 u76 76),(R (R Z7613 u99 99) u104 104),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5317 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56),(R Z6004 u99 99),(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2054 u8 8) u39 39) u48 48) u56 56)⟩,⟨(R u126 Z3204 126),Z7001,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4392,(R Z7774 u116 116),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1282 u91 91),(R Z5471 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2401,(R (R Z6634 u99 99) u104 104),Z2401,Z2401⟩,⟨Z3564,(R Z7252 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z488 u76 76),(R Z4870 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1547 u96 96),(R (R Z5616 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6800,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3776,Z7506,Z3776,Z3776⟩⟩,⟨⟨Z704,Z5198,Z704,Z704⟩,⟨Z1830,Z5749,Z1830,Z1830⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4036 u76 76),(R Z7658 u116 116),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨Z1023,(R (R Z5350 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z6130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3256,Z7043,Z3256,Z3256⟩,⟨(R (R Z4450 u32 32) u96 96),(R Z7815 u116 116),(R (R Z4450 u32 32) u96 96),(R (R Z4450 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5382,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2210 u44 44),Z6350,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R Z7080 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4802 u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1339,(R (R Z5515 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,(R Z7290 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z560,Z4944,Z560,Z560⟩,⟨Z1715,(R (R Z5649 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2761,Z6826,Z2761,Z2761⟩,⟨Z3809,Z7545,Z3809,Z3809⟩⟩,⟨⟨Z864,Z5248,Z864,Z864⟩,⟨Z1920,Z5795,Z1920,Z1920⟩,⟨(R u57 Z3020 57),Z6934,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4252,(R (R Z7716 u99 99) u116 116),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,(R Z5420 u91 91),Z1125,Z1125⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6440,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3422,(R Z7135 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1398,Z5564,Z1398,Z1398⟩,⟨Z2576,Z6756,Z2576,Z2576⟩,⟨Z3689,(R (R Z7378 u99 99) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4986 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1749,Z5681,Z1749,Z1749⟩,⟨Z2836,(R Z6854 u116 116),Z2836,Z2836⟩,⟨Z3864,(R Z7595 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z907,Z5287,Z907,Z907⟩,⟨(R Z1971 u104 104),Z5858,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩,⟨Z4310,(R (R Z7752 u99 99) u116 116),Z4310,Z4310⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5444 u91 91),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2346,Z6546,Z2346,Z2346⟩,⟨Z3471,Z7192,Z3471,Z3471⟩⟩,⟨⟨Z459,(R Z4853 u76 76),Z459,Z459⟩,⟨Z1490,(R (R Z5600 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2620,Z6780,Z2620,Z2620⟩,⟨Z3735,(R Z7468 u99 99),Z3735,Z3735⟩⟩,⟨⟨Z689,Z5027,Z689,Z689⟩,⟨Z1773,Z5720,Z1773,Z1773⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z6876 u104 104) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4002 u76 76),(R Z7621 u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5325 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2086 57),(R Z6022 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),(R Z7011 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R (R Z4422 u32 32) u96 96),(R Z7785 u116 116),(R (R Z4422 u32 32) u96 96),(R (R Z4422 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4778 u76 76),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5480 u91 91),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),(R Z6710 u116 116),(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩,⟨⟨(R Z492 u76 76),(R Z4878 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u23 Z1568 23),(R (R Z5621 u32 32) u96 96),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2669,Z6805,Z2669,Z2669⟩,⟨Z3783,Z7516,Z3783,Z3783⟩⟩,⟨⟨(R (R (R (R Z782 u8 8) u15 15) u32 32) u48 48),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R (R (R Z782 u8 8) u15 15) u32 32) u48 48),(R (R (R (R Z782 u8 8) u15 15) u32 32) u48 48)⟩,⟨(R Z1842 u44 44),Z5759,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2955 121),Z6898,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4056,(R (R Z7668 u99 99) u104 104),Z4056,Z4056⟩⟩,⟨⟨(R u23 Z1038 23),Z5358,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R Z3260 u128 128),(R Z7048 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩,⟨(R (R Z4462 u32 32) u96 96),(R (R Z7824 u99 99) u104 104),(R (R Z4462 u32 32) u96 96),(R (R Z4462 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4472,(R Z7840 u116 116),(R u1 Z15 1)⟩,⟨(R Z1070 u87 87),Z5365,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6216 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,(R Z7061 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z286,(R (R (R Z4786 u32 32) u76 76) u96 96),Z286,Z286⟩,⟨Z1317,(R Z5498 u91 91),Z1317,Z1317⟩,⟨(R u112 Z2432 112),Z6718,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3589,(R Z7265 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4894 u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5628 u32 32) u96 96),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6811 u99 99),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3791,(R Z7526 u104 104),Z3791,Z3791⟩⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z6904,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4084,Z7688,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5393,Z1106,Z1106⟩,⟨(R u108 Z2219 108),Z6392,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,(R Z7088 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4808 u76 76) u91 91),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1346,Z5521,Z1346,Z1346⟩,⟨(R u121 Z2538 121),Z6742,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6839,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3837,Z7568,Z3837,Z3837⟩⟩,⟨⟨(R Z888 u20 20),Z5266,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,Z5810,Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z6949,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4276,(R Z7736 u104 104),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4678,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2310,Z6464,Z2310,Z2310⟩,⟨Z3430,Z7146,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R Z4838 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R Z5587 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2586 u54 54) u58 58),Z6763,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3707,Z7417,Z3707,Z3707⟩⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨Z1754,Z5697,Z1754,Z1754⟩,⟨(R u120 Z2854 120),Z6860,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3881,Z7602,Z3881,Z3881⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1976 u104 104),Z5964,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4352 u91 91),(R Z7760 u104 104),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4743 u76 76),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1242 57),(R Z5455 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),(R Z6576 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3495,(R Z7213 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z473,(R Z4860 u76 76),Z473,Z473⟩,⟨Z1499,(R (R Z5607 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2635,Z6787,Z2635,Z2635⟩,⟨Z3752,(R Z7486 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z695,Z5049,Z695,Z695⟩,⟨Z1818,Z5738,Z1818,Z1818⟩,⟨(R u57 Z2940 57),Z6886,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4012 u76 76),Z7637,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u84 Z1013 84),(R (R Z5341 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2099 57),Z6040,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z3219 64),(R (R Z7020 u99 99) u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩,⟨(R (R Z4432 u32 32) u96 96),(R (R Z7798 u99 99) u104 104),(R (R Z4432 u32 32) u96 96),(R (R Z4432 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u87 87),Z5373,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2173 108),Z6260,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z290,(R Z4791 u76 76),Z290,Z290⟩,⟨Z1325,(R Z5505 u91 91),Z1325,Z1325⟩,⟨Z2441,Z6723,Z2441,Z2441⟩,⟨Z3595,(R Z7272 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z548,(R Z4900 u76 76),Z548,Z548⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3799,(R Z7532 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5238 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6911,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4196 u91 91),Z7696,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨Z35,Z4566,Z35,Z35⟩,⟨Z1114,Z5406,Z1114,Z1114⟩,⟨(R Z2241 u99 99),Z6412,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3376,Z7101,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),(R Z4824 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u121 Z2547 121),Z6749,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7337,Z3663,Z3663⟩⟩,⟨⟨Z632,(R (R Z4966 u32 32) u96 96),Z632,Z632⟩,⟨Z1736,Z5663,Z1736,Z1736⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6846 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3854,Z7582,Z3854,Z3854⟩⟩,⟨⟨Z899,Z5275,Z899,Z899⟩,⟨(R (R Z1945 u46 46) u54 54),Z5826,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z6953,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4292,(R Z7741 u99 99),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4694,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6476 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R Z7152 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R Z4843 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5592 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2608 u116 116),Z6767,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,(R Z7448 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5011,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1758,Z5704,Z1758,Z1758⟩,⟨Z2862,(R Z6866 u99 99),Z2862,Z2862⟩,⟨(R Z3976 u76 76),(R Z7607 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5312,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5992,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3197 126),Z6995,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4372 u32 32) u96 96),(R Z7769 u99 99),(R (R Z4372 u32 32) u96 96),(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4749 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5465 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),(R Z6596 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩,⟨⟨Z485,(R Z4866 u76 76),Z485,Z485⟩,⟨(R u126 Z1544 126),(R (R Z5612 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2657,Z6795,Z2657,Z2657⟩,⟨Z3757,Z7502,Z3757,Z3757⟩⟩,⟨⟨Z701,Z5056,Z701,Z701⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4028 u76 76),(R Z7650 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5346 u32 32) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6094 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3237 u61 61),Z7037,(R Z3237 u61 61),(R Z3237 u61 61)⟩,⟨(R (R Z4440 u32 32) u96 96),(R Z7806 u116 116),(R (R Z4440 u32 32) u96 96),(R (R Z4440 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨Z2187,Z6284,Z2187,Z2187⟩,⟨Z3337,(R Z7075 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z296,(R Z4798 u76 76),Z296,Z296⟩,⟨Z1336,(R (R Z5511 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6729 u116 116),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3632,(R Z7281 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z554,(R (R Z4939 u32 32) u96 96),Z554,Z554⟩,⟨(R u65 Z1704 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2755,Z6821,Z2755,Z2755⟩,⟨Z3805,(R Z7541 u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5243 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,Z5788,Z1911,Z1911⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6923,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4236,(R Z7707 u104 104),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z5414,Z1121,Z1121⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6426,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3417,(R Z7130 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z387,(R (R (R Z4828 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨Z1365,Z5534,Z1365,Z1365⟩,⟨Z2556,Z6753,Z2556,Z2556⟩,⟨Z3675,Z7362,Z3675,Z3675⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4982 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1743,Z5668,Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z6850,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z7591,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z904 84),Z5281,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1959,Z5853,Z1959,Z1959⟩,⟨(R u121 Z3056 121),Z6965,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨Z4300,Z7747,Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4714,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,⟨Z3458,(R Z7161 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z452,(R Z4849 u76 76),Z452,Z452⟩,⟨Z1484,(R (R Z5597 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,⟨Z3719,(R Z7459 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z683,Z5019,Z683,Z683⟩,⟨Z1762,Z5715,Z1762,Z1762⟩,⟨(R Z2877 u87 87),Z6871,(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨(R (R Z3990 u76 76) u91 91),(R (R Z7616 u99 99) u116 116),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z998 84),(R Z5318 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),Z6008,(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u39 39) u48 48) u56 56)⟩,⟨(R u126 Z3205 126),Z7003,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4404,Z7775,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,(R Z5472 u91 91),Z1288,Z1288⟩,⟨Z2413,(R Z6644 u99 99),Z2413,Z2413⟩,⟨Z3566,(R Z7255 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z489 u76 76),(R Z4871 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,(R (R Z5617 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6801 u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3778,(R Z7510 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z758,Z5204,Z758,Z758⟩,⟨Z1831,Z5752,Z1831,Z1831⟩,⟨(R u121 Z2952 121),(R Z6894 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4042 u76 76),Z7661,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u23 Z1025 23),(R (R Z5351 u32 32) u96 96),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u121 Z2126 121),Z6132,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z7044,Z3257,Z3257⟩,⟨(R (R Z4452 u32 32) u96 96),(R (R Z7818 u99 99) u104 104),(R (R Z4452 u32 32) u96 96),(R (R Z4452 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5386,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2212 u44 44),Z6362,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4803 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1340,(R (R Z5516 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u57 Z2512 57),Z6735,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7295,Z3642,Z3642⟩⟩,⟨⟨Z563,Z4947,Z563,Z563⟩,⟨Z1720,(R (R Z5652 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2766,(R Z6827 u116 116),Z2766,Z2766⟩,⟨Z3823,(R (R Z7547 u99 99) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z882,Z5252,Z882,Z882⟩,⟨Z1921,Z5803,Z1921,Z1921⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4262 u32 32) u96 96),(R (R Z7725 u104 104) u116 116),(R (R Z4262 u32 32) u96 96),(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4628,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,(R Z5423 u91 91),Z1126,Z1126⟩,⟨(R u108 Z2282 108),Z6446,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3424,Z7137,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1404,Z5565,Z1404,Z1404⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6757 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,(R (R Z7381 u99 99) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z652,(R (R Z4987 u32 32) u96 96),Z652,Z652⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨(R u23 Z2838 23),Z6855,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z3866,Z7596,Z3866,Z3866⟩⟩,⟨⟨Z908,Z5288,Z908,Z908⟩,⟨(R Z1972 u104 104),Z5859,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u64 Z3089 64),(R Z6980 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩,⟨(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7753 u99 99),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z4739 u76 76),Z141,Z141⟩,⟨(R u120 Z1224 120),(R Z5446 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2347,(R Z6550 u104 104),Z2347,Z2347⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩,⟨⟨Z461,(R Z4854 u76 76),Z461,Z461⟩,⟨Z1495,(R (R Z5602 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2623,Z6783,Z2623,Z2623⟩,⟨Z3737,(R (R Z7469 u99 99) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z690,Z5028,Z690,Z690⟩,⟨(R (R Z1787 u3 3) u39 39),Z5724,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6881 u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z4004 u76 76),Z7622,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5326 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2089 57),(R Z6024 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),Z7013,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R (R Z4424 u32 32) u96 96),(R (R Z7789 u104 104) u116 116),(R (R Z4424 u32 32) u96 96),(R (R Z4424 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4779 u76 76),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5483 u91 91),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2427 u15 15) u39 39),Z6713,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3572,(R Z7260 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z503,(R Z4881 u76 76),Z503,Z503⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R Z5623 u32 32) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2674,Z6806,Z2674,Z2674⟩,⟨Z3784,(R Z7520 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R Z5210 u91 91),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48)⟩,⟨(R u108 Z1859 108),Z5760,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2956 121),(R Z6899 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4060,(R (R Z7671 u99 99) u116 116),Z4060,Z4060⟩⟩,⟨⟨(R Z1048 u5 5),Z5359,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2145,Z6188,Z2145,Z2145⟩,⟨(R Z3261 u128 128),(R Z7051 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩,⟨(R (R Z4464 u32 32) u96 96),(R (R (R Z7825 u99 99) u104 104) u116 116),(R (R Z4464 u32 32) u96 96),(R (R Z4464 u32 32) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4478,(R (R Z7846 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R Z1072 u87 87),Z5369,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6224,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨Z287,(R Z4787 u76 76),Z287,Z287⟩,⟨Z1319,(R Z5501 u91 91),Z1319,Z1319⟩,⟨(R u112 Z2433 112),Z6719,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3591,Z7266,Z3591,Z3591⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4896 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1659,(R (R Z5630 u32 32) u96 96),Z1659,Z1659⟩,⟨(R (R Z2692 u20 20) u56 56),Z6812,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3792,(R Z7529 u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5235 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5775,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2961 121),Z6907,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4102,(R Z7690 u99 99),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5395,Z1107,Z1107⟩,⟨(R u108 Z2221 108),(R Z6394 u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4811 u76 76) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1347,Z5522,Z1347,Z1347⟩,⟨(R u121 Z2541 121),(R Z6743 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7325 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4954 u91 91),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1730,Z5659,Z1730,Z1730⟩,⟨(R u126 Z2803 126),Z6840,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3839,Z7572,Z3839,Z3839⟩⟩,⟨⟨(R u84 Z892 84),Z5267,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z5812,Z1928,Z1928⟩,⟨(R u57 Z3032 57),Z6950,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4278,Z7738,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6468 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z7147 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z4839 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5588 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2596,Z6764,Z2596,Z2596⟩,⟨Z3708,Z7428,Z3708,Z3708⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4997,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,Z5698,Z1755,Z1755⟩,⟨(R u120 Z2856 120),(R Z6861 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3882,(R Z7603 u116 116),Z3882,Z3882⟩⟩,⟨⟨(R u23 Z930 23),Z5302,(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6992,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R Z4364 u91 91),(R (R Z7761 u104 104) u116 116),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4745 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1248 57),(R Z5456 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6580,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3505,Z7217,Z3505,Z3505⟩⟩,⟨⟨Z476,(R Z4862 u76 76),Z476,Z476⟩,⟨(R u126 Z1533 126),(R (R Z5608 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2637,(R Z6788 u104 104),Z2637,Z2637⟩,⟨Z3753,Z7491,Z3753,Z3753⟩⟩,⟨⟨Z696,Z5050,Z696,Z696⟩,⟨Z1819,Z5739,Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4014 u76 76),(R Z7641 u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5342 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2112 121),Z6052,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3220 64),(R Z7025 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩,⟨(R (R Z4434 u32 32) u96 96),(R Z7800 u99 99),(R (R Z4434 u32 32) u96 96),(R (R Z4434 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R u108 Z2175 108),(R Z6268 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3327,Z7070,Z3327,Z3327⟩⟩,⟨⟨Z293,(R Z4794 u76 76),Z293,Z293⟩,⟨Z1326,(R Z5508 u91 91),Z1326,Z1326⟩,⟨(R Z2453 u79 79),(R Z6724 u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3596,(R (R Z7273 u99 99) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z549,(R Z4903 u76 76),Z549,Z549⟩,⟨(R u65 Z1694 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3800,(R Z7537 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5239 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1900,Z5782,Z1900,Z1900⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4202 u32 32) u96 96),(R Z7698 u99 99),(R (R Z4202 u32 32) u96 96),(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,Z5408,Z1116,Z1116⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6416,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z366 71),(R Z4825 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1361,Z5527,Z1361,Z1361⟩,⟨(R u121 Z2548 121),Z6750,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7353,Z3670,Z3670⟩⟩,⟨⟨Z635,(R (R Z4979 u32 32) u96 96),Z635,Z635⟩,⟨Z1739,Z5664,Z1739,Z1739⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6847,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3858,Z7588,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z901 84),Z5276,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5828,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6956,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4294,Z7742,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2330,Z6484,Z2330,Z2330⟩,⟨Z3449,(R (R Z7153 u99 99) u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z431 65),(R Z4844 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1474,(R (R Z5593 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2610 u116 116),Z6768,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,(R Z7451 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z679,Z5013,Z679,Z679⟩,⟨Z1759,Z5708,Z1759,Z1759⟩,⟨Z2863,(R (R Z6867 u99 99) u116 116),Z2863,Z2863⟩,⟨(R Z3982 u76 76),(R Z7610 u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),Z5996,(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R u126 Z3198 126),(R Z6996 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4376,(R Z7771 u104 104),Z4376,Z4376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5467 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),Z6600,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z7248,Z3534,Z3534⟩⟩,⟨⟨Z486,(R Z4867 u76 76),Z486,Z486⟩,⟨(R u126 Z1545 126),(R (R Z5613 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6796,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3763,Z7504,Z3763,Z3763⟩⟩,⟨⟨Z702,(R (R Z5195 u32 32) u96 96),Z702,Z702⟩,⟨Z1825,Z5746,Z1825,Z1825⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6891,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4030 u76 76),Z7652,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5347 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3254,Z7038,Z3254,Z3254⟩,⟨(R (R Z4446 u32 32) u96 96),(R Z7809 u104 104),(R (R Z4446 u32 32) u96 96),(R (R Z4446 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z5380,Z1088,Z1088⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨Z3339,Z7076,Z3339,Z3339⟩⟩,⟨⟨Z297,(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),Z297,Z297⟩,⟨Z1337,(R (R Z5512 u32 32) u96 96),Z1337,Z1337⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6731,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3633,Z7282,Z3633,Z3633⟩⟩,⟨⟨Z557,Z4940,Z557,Z557⟩,⟨(R Z1706 u99 99),(R (R Z5646 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2757,(R Z6822 u99 99),Z2757,Z2757⟩,⟨Z3806,Z7543,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5245 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z5791,Z1914,Z1914⟩,⟨Z3018,(R Z6925 u99 99),Z3018,Z3018⟩,⟨Z4240,(R Z7710 u116 116),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4602,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,Z5417,Z1123,Z1123⟩,⟨(R u108 Z2276 108),Z6428,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3418,Z7131,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2560,Z6754,Z2560,Z2560⟩,⟨Z3677,(R Z7372 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4983 u32 32) u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨(R u126 Z2818 126),(R Z6851 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R Z7592 u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u84 Z905 84),Z5283,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨(R u121 Z3058 121),Z6972,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4306,(R Z7748 u99 99),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2344,Z6534,Z2344,Z2344⟩,⟨Z3469,(R (R Z7165 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z453,(R Z4850 u76 76),Z453,Z453⟩,⟨Z1485,(R (R Z5598 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2617,(R Z6774 u104 104),Z2617,Z2617⟩,⟨Z3722,(R Z7461 u99 99),Z3722,Z3722⟩⟩,⟨⟨Z684,Z5020,Z684,Z684⟩,⟨Z1763,Z5716,Z1763,Z1763⟩,⟨(R u120 Z2908 120),(R Z6872 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R (R Z3998 u32 32) u76 76) u96 96),(R Z7618 u104 104),(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩,⟨⟨(R u84 Z999 84),(R Z5319 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R Z6012 u104 104),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨(R u126 Z3206 126),(R Z7007 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4408,(R (R Z7777 u99 99) u104 104),Z4408,Z4408⟩⟩⟩,⟨⟨⟨Z247,(R Z4775 u76 76),Z247,Z247⟩,⟨Z1291,(R Z5476 u91 91),Z1291,Z1291⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z6650 u99 99),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3568,Z7257,Z3568,Z3568⟩⟩,⟨⟨(R Z490 u76 76),(R Z4872 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u23 Z1564 23),(R (R Z5619 u32 32) u96 96),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6803,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3780,Z7512,Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z779 u8 8) u15 15) u32 32),Z5206,(R (R (R Z779 u8 8) u15 15) u32 32),(R (R (R Z779 u8 8) u15 15) u32 32)⟩,⟨Z1834,Z5755,Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4044 u76 76),(R Z7662 u104 104),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u23 Z1027 23),Z5352,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3258 u128 128),Z7045,(R Z3258 u128 128),(R Z3258 u128 128)⟩,⟨(R (R Z4454 u32 32) u96 96),(R (R Z7821 u99 99) u116 116),(R (R Z4454 u32 32) u96 96),(R (R Z4454 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5388,Z1103,Z1103⟩,⟨(R Z2213 u44 44),Z6370,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,Z7085,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4804 u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1342,(R (R Z5517 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u57 Z2515 57),Z6738,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,Z7298,Z3644,Z3644⟩⟩,⟨⟨Z599,Z4948,Z599,Z599⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨Z2767,Z6828,Z2767,Z2767⟩,⟨Z3830,(R (R Z7550 u99 99) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z884,Z5253,Z884,Z884⟩,⟨Z1922,Z5805,Z1922,Z1922⟩,⟨(R u57 Z3022 57),(R Z6939 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4264 u32 32) u96 96),Z7733,(R (R Z4264 u32 32) u96 96),(R (R Z4264 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R Z5426 u91 91),Z1127,Z1127⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6448,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3425,(R Z7138 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1410,Z5575,Z1410,Z1410⟩,⟨(R (R Z2582 u54 54) u58 58),Z6758,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R (R Z7390 u104 104) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z653,(R (R Z4989 u32 32) u96 96),Z653,Z653⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u23 Z2843 23),(R Z6856 u99 99),(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z3868,Z7597,Z3868,Z3868⟩⟩,⟨⟨Z909,Z5290,Z909,Z909⟩,⟨(R Z1973 u104 104),Z5862,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6982,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,⟨(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7754 u104 104),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4740 u76 76),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5449 u91 91),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6562 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3475,(R Z7195 u99 99),Z3475,Z3475⟩⟩,⟨⟨Z462,(R Z4857 u76 76),Z462,Z462⟩,⟨Z1496,(R (R Z5603 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2629,Z6784,Z2629,Z2629⟩,⟨Z3738,(R Z7471 u99 99),Z3738,Z3738⟩⟩,⟨⟨Z691,Z5034,Z691,Z691⟩,⟨(R (R Z1788 u3 3) u39 39),Z5727,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6883 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4006 u76 76),(R (R Z7625 u104 104) u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨(R u84 Z1007 84),(R (R Z5327 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2091 57),Z6030,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7014 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R (R Z4426 u32 32) u96 96),(R Z7794 u116 116),(R (R Z4426 u32 32) u96 96),(R (R Z4426 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4780 u76 76),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1312 u58 58),(R Z5486 u91 91),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 Z2428 112),Z6715,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3574,Z7262,Z3574,Z3574⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4882 u76 76),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5624 u32 32) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2680,Z6808,Z2680,Z2680⟩,⟨Z3786,Z7522,Z3786,Z3786⟩⟩,⟨⟨(R u112 Z799 112),(R Z5220 u91 91),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5762,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4070 u32 32) u96 96),(R Z7673 u104 104),(R (R Z4070 u32 32) u96 96),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z1054,Z5361,Z1054,Z1054⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6194,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7055,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,⟨(R (R Z4466 u32 32) u96 96),(R (R Z7830 u99 99) u116 116),(R (R Z4466 u32 32) u96 96),(R (R Z4466 u32 32) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32656 ok32656)
