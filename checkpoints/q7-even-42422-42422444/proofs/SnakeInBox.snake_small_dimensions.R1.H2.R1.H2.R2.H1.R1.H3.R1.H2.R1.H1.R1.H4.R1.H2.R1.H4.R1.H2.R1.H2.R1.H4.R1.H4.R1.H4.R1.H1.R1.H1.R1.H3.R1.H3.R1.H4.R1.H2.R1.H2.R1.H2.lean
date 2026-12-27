import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s26445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948912001035) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 8486529194683838267446) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 828753600967917590) (lf 1630279) (lf 1630279)) (lf 7986667575)) (node (node (lf 79174032212100) (lf 94562832187416) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 119854821228616) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 7453340383171314171946) (lf 62127843418185) (lf 62127843418185)) (lf 3309863)) (node (node (lf 11879587985) (lf 8043645193033766928412) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 7010429355525432049672) (lf 1466419) (lf 1466419)) (lf 15369789603) (lf 3375461)) (node (node (lf 15944730714125) (lf 8486322028001467220020) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 5682272791614206427148) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1062978719843958954) (lf 85771235803164))) (node (node (node (lf 1335429) (lf 125351037042699) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 8053653562) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 7010483408616565243930) (lf 44535120453641) (lf 44535120453641)) (lf 3187075)) (node (node (lf 95118293082253) (lf 5771952152) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 119854821228620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14094467220) (lf 3391797)) (node (node (lf 14161240211) (lf 8412697168098940895260) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 8191029983444245594120) (lf 103916265447603) (lf 103916265447603)) (lf 125909249589412) (lf 3457393)) (node (node (lf 2214846491) (lf 1080962874132201524) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 7674566187574735667212) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13503521126143398363182) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 9329115212) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1026926274868215872) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 828755800662294560) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765)) (node (node (lf 1187975) (lf 125352379449368) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 131949449314390) (lf 11879702695) (lf 11879702695)) (lf 122060489244826) (lf 3375425)) (node (node (lf 47830836387863) (lf 8855247897879028072492) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578662) (lf 7674611221371986198536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1108016365720846534) (lf 3383707)) (node (node (lf 14966579355) (lf 8855464075059188760628) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 7305586274501646270484) (lf 106115691323553) (lf 106115691323553)) (lf 7584211025) (lf 1080962874132037643))) (node (node (node (lf 13221798021) (lf 1053967664244621323) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 119852807848008) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 7010555471708161441828) (lf 6375989323) (lf 6375989323)) (lf 3326231)) (node (node (lf 2214731789) (lf 8855247889082935050268) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 1080990362460094566) (lf 106114751783085) (lf 106114751783085)) (lf 1827023) (lf 3260747)) (node (node (lf 1269787) (lf 94563771973676) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8191291192222633558024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1621357445350457416) (lf 119856096296984)) (node (node (lf 12953329821) (lf 981884780365283382) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 828753600833699860) (lf 13624713411) (lf 13624713411)) (lf 811091) (lf 1035927976698888203)))) (node (node (node (node (lf 548869) (lf 105557948629003) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 8855473083357955145782) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 882806692101259286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 25233924214)) (node (node (lf 352267) (lf 98961147199512) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 125352379449416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948559) (lf 999900284157935664) (lf 16174948559) (lf 16174948559)) (lf 3260715)) (node (node (lf 1204243) (lf 981870486714122268) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 8191020976244990836744) (lf 3691405347) (lf 3691405347)) (lf 15772442819) (lf 3342697)) (node (node (lf 103914654638235) (lf 1035926877187293236) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 6125012663782550487052) (lf 12953559197) (lf 12953559197)) (lf 15906726061) (lf 1035913685531148316))) (node (node (node (lf 1335431) (lf 131950455947336) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 125351037157434) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 6272631660065350516762) (lf 4899512329) (lf 4899512329)) (lf 3318163)) (node (node (lf 774698310208405636) (lf 128649974579224) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 1053968763756265548) (lf 1433647) (lf 1433647)) (lf 12618104422856248672326) (lf 3359031)) (node (node (lf 29139004497941) (lf 8486529180390187106332) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996995733) (lf 6125039683181291503624) (lf 103915996995733) (lf 103915996995733)) (lf 7449927751) (lf 3424627)) (node (node (lf 2080595991) (lf 1035926877187440692) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 6494019602851450667020) (lf 12819292335) (lf 12819292335)) (lf 16175194343) (lf 94567329103916))) (node (node (node (lf 4630618117) (lf 126450683002891) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 105561169920064) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478159274122) (lf 8781442900588476366880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3326221)) (node (node (lf 1302667) (lf 131949449314328) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 8855473103149164445786) (lf 12819226795) (lf 12819226795)) (lf 745549) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 8855256905078282829868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 891813890416492552) (lf 101717107957927) (lf 101717107957927)) (lf 1108016365720617126) (lf 9329115143)) (node (node (lf 1318945) (lf 1035926878395613236) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 7010456383720266088468) (lf 106115288670369) (lf 106115288670369)) (lf 1657386792661942320) (lf 100059450884107))) (node (node (node (lf 319495) (lf 1053968763756265483) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 131948912148552) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 7453250308979743342630) (lf 7449862223) (lf 7449862223)) (lf 3244315)) (node (node (lf 3288473609) (lf 8412535038512355262492) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 5682227753418909384712) (lf 132504104607919) (lf 132504104607919)) (lf 1827025) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 1080958476085723180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 6051198665889813790732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1630363545429098538) (lf 128652189450264)) (node (node (lf 2617548835) (lf 100063611781174) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 7305676346494193844244) (lf 14161600707) (lf 14161600707)) (lf 2023635) (lf 100064618807350)))) (node (node (node (node (lf 548875) (lf 105562445381696) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 1080969471201902650) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 999900282413105174) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577847487)) (node (node (lf 1400971) (lf 1080962874132037656) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1080992560946430024) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 936856486981271620) (lf 1794259) (lf 1794259)) (lf 3457325)) (node (node (lf 10134659219) (lf 1080949679992668188) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 6124994647185017716744) (lf 12148170899) (lf 12148170899)) (lf 6778560549) (lf 3457387)) (node (node (lf 103914654638221) (lf 8486367063997741006900) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044384964764) (lf 7010456379322219577356) (lf 864795044384964764) (lf 864795044384964764)) (lf 1080994218402152620) (lf 810742494416699403))) (node (node (node (lf 1597579) (lf 119856096297036) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1080989262411497530) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 6494019610548032061466) (lf 58829979623499) (lf 58829979623499)) (lf 3547567)) (node (node (lf 385041) (lf 125351037075480) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 131949449314380) (lf 7449485359) (lf 7449485359)) (lf 6376087579) (lf 3359035)) (node (node (lf 10537312403) (lf 8855473069064303984668) (lf 10537312403) (lf 10537312403)) (node (lf 103915996881045) (lf 7674566185375712411656) (lf 103915996881045) (lf 103915996881045)) (lf 61029808136231) (lf 3408249)) (node (node (lf 6375596055) (lf 1026919677798563892) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 909828289194442764) (lf 35738356162593) (lf 35738356162593)) (lf 16175194287) (lf 98965375107124))) (node (node (node (lf 10000343173) (lf 1035947767908483083) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 1026926274868330560) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 909828290536620064) (lf 44535388872717) (lf 44535388872717)) (lf 3260687)) (node (node (lf 1433735) (lf 8486276978811053899804) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 8634112179761805312100) (lf 16040583343) (lf 16040583343)) (lf 52232909938767) (lf 3211591)) (node (node (lf 100066162565254) (lf 94563100852268) (lf 100066162565254) (lf 100066162565254)) (node (lf 101717107859607) (lf 7305766411889671651336) (lf 101717107859607) (lf 101717107859607)) (lf 6913040457) (lf 94567328481304)) (node (node (lf 10625473221738958618640) (lf 100060390441014) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 869299194036617376) (lf 6272613642368306118676) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507057660081) (lf 100064618446902))) (node (node (node (lf 1368199) (lf 126451891093515) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 126450683002952) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 891813892429758502) (lf 16040730831) (lf 16040730831)) (lf 3244321)) (node (node (lf 5436219409) (lf 85766739279900) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 7231754255613330292744) (lf 106114751766673) (lf 106114751766673)) (lf 14899871904) (lf 3391835)) (node (node (lf 8043492070650799079562) (lf 981879284820557868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 828743704692031500) (lf 12953526455) (lf 12953526455)) (lf 130307900137643) (lf 774704907143184412)) (node (node (lf 6644097059) (lf 1080963973643862070) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 891813891221798932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1728691) (lf 9328721978)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 125351037042746) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 6051252716781923729434) (lf 44535120453701) (lf 44535120453701)) (lf 16510730430)) (node (node (lf 80999653353768227677749252) (lf 8053538840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8053768268) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 7674737351848366751806) (lf 14698569875) (lf 14698569875)) (lf 3244337)) (node (node (lf 10403111059) (lf 1080949679992700956) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 7231799291609604079624) (lf 169328347856932) (lf 169328347856932)) (lf 125909316706469) (lf 3260783)) (node (node (lf 846764701413228684) (lf 981883680853655604) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211759) (lf 828750301761896460) (lf 35738356211759) (lf 35738356211759)) (lf 62129856897071) (lf 94561892663307))) (node (node (node (lf 7158066364012550996100) (lf 131950724382796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 131949449314362) (lf 15503515811) (lf 15503515811)) (node (lf 120410416439491) (lf 828753601639006240) (lf 120410416439491) (lf 120410416439491)) (lf 3227913)) (node (node (lf 647199) (lf 1026940568519524376) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1080989262411497558) (lf 4228243495) (lf 4228243495)) (lf 122610245066955) (lf 3522875)) (node (node (lf 12147990677) (lf 1080949680529866780) (lf 12147990677) (lf 12147990677)) (node (lf 846776247694688404) (lf 7305658325498614562824) (lf 846776247694688404) (lf 846776247694688404)) (lf 135805726941383) (lf 3539321)) (node (node (lf 12819112095) (lf 8855419039062914973748) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 5903633724897170210836) (lf 106115691421881) (lf 106115691421881)) (lf 16040911055) (lf 981883684142137396))) (node (node (node (lf 11074117765) (lf 119854821228555) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 8855473088855513284672) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 7674737335355692335136) (lf 5436465223) (lf 5436465223)) (lf 3162391)) (node (node (lf 1695919) (lf 810733699934355484) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1053967665184194660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913148743045081579550) (lf 3342663)) (node (node (lf 18143619768329) (lf 1035922479140896812) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 7453376393276635529224) (lf 105015642841239) (lf 105015642841239)) (lf 8121098341) (lf 9060286488)) (node (node (lf 10805829789) (lf 864791188845625398) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 7305631310497920057364) (lf 5033730115) (lf 5033730115)) (lf 132507124760752) (lf 981884780365135883))) (node (node (node (lf 9739988966106397196292) (lf 131950724448368) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981860438154) (lf 1026940568519524424) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972615) (lf 1071957877524906022) (lf 14966972615) (lf 14966972615)) (lf 3162407)) (node (node (lf 14026940557) (lf 1080949679992553500) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 5903624711100845686792) (lf 16174817457) (lf 16174817457)) (lf 7181492323) (lf 3244383)) (node (node (lf 1286173) (lf 8855473077860397006892) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 7453151215494289850380) (lf 34638576050203) (lf 34638576050203)) (lf 129207851638955) (lf 85771235573788)) (node (node (lf 15235063971) (lf 8412697182392592056374) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 6272613643467817746454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8121147479) (lf 125351036928011))))) (node (node (node (node (node (lf 90117) (lf 131950724382778) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8634103147273783115830) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 7453250300183650320406) (lf 56630687899719) (lf 56630687899719)) (lf 2023655)) (node (node (lf 1138699) (lf 1026915279751708696) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 1035953265466703944) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 7674737340853250474026) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326247)) (node (node (lf 14027071633) (lf 8486367050803601473564) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 7231790284410349322248) (lf 3691421747) (lf 3691421747)) (lf 15772475619) (lf 3424613)) (node (node (lf 18143888187405) (lf 8855256909476329340980) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834533905444192282) (lf 828744804203675660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1071985919098699946) (lf 981870490002604060))) (node (node (node (lf 1597573) (lf 125353654517832) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 119852807847994) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 7231844337501482516506) (lf 4899528713) (lf 4899528713)) (lf 3195139)) (node (node (lf 95118293049477) (lf 119852807815192) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1035953265466703948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232641470535) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 8486484144393913319452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8781325793804024987656) (lf 101716973740197) (lf 101716973740197)) (lf 1062975421309026468) (lf 3482023)) (node (node (lf 2214846487) (lf 98964100153396) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 7010501415318493364236) (lf 12953575607) (lf 12953575607)) (lf 13503516619794991923246) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 119856096297046) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1035933474257174592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 7674611234566125731872) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3195149)) (node (node (lf 1302673) (lf 1080990361923141656) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 8486529214475047567450) (lf 12819243183) (lf 12819243183)) (lf 122060489179290) (lf 3408193)) (node (node (lf 47832447000599) (lf 819749695013699628) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 828759097586614280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1108016365720846502) (lf 9060286475)) (node (node (lf 12819095703) (lf 1026919679140855860) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 6051225691885624573972) (lf 106115557171377) (lf 106115557171377)) (lf 7584210993) (lf 1080962875944468532))) (node (node (node (lf 1105927) (lf 1080989263955099748) (lf 1105927) (lf 1105927)) (node (lf 101166882259080) (lf 125351037075528) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 7453277329477995986980) (lf 7449731147) (lf 7449731147)) (lf 3490073)) (node (node (lf 3288473613) (lf 819740898920677404) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 1080992561483350122) (lf 132503030849709) (lf 132503030849709)) (lf 1826975) (lf 3342667)) (node (node (lf 50031738724379) (lf 981879282807177260) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 5534689831825006821388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925227) (lf 125353386082328)) (node (node (lf 12953329809) (lf 1026920777310076982) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 7305658332095684329492) (lf 14161584323) (lf 14161584323)) (lf 811059) (lf 1053942377691824182)))) (node (node (node (node (lf 548871) (lf 105562445021248) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 1035927977907241014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 891813891356016662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941693)) (node (node (lf 614411) (lf 981883680853491736) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 1053968763756265544) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16174948497) (lf 7305766433879904206896) (lf 16174948497) (lf 16174948497)) (lf 3309867)) (node (node (lf 1543675923) (lf 1026906483658915868) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 5682272789415183171592) (lf 3691405331) (lf 3691405331)) (lf 15772442787) (lf 3359083)) (node (node (lf 86322065875085) (lf 1080962874132086836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 6272586616372495335436) (lf 12685058221) (lf 12685058221)) (lf 16175177957) (lf 1053928084040663068))) (node (node (node (lf 1597575) (lf 9060679752) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 131948912230458) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416009) (lf 6493992588950267789338) (lf 5436416009) (lf 5436416009)) (lf 3449251)) (node (node (lf 774704907479523466) (lf 131948912115736) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719403) (lf 1080990361923141708) (lf 3288719403) (lf 3288719403)) (lf 12618104422856248672278) (lf 3408183)) (node (node (lf 29138736029701) (lf 8855464061865049227292) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 828750301493461000) (lf 99517816152213) (lf 99517816152213)) (lf 7449927719) (lf 3539315)) (node (node (lf 4228112411) (lf 1053941275965358132) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 7453250294686092181516) (lf 12819292319) (lf 12819292319)) (lf 132507192058063) (lf 819754091852234763))) (node (node (node (lf 4630683653) (lf 131950455947350) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 981890277923455040) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 855785095008075808) (lf 44535388921925) (lf 44535388921925)) (lf 3162383)) (node (node (lf 1433739) (lf 774704902646890524) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1035947769116541018) (lf 16040452267) (lf 16040452267)) (lf 745501) (lf 3178821)) (node (node (lf 819742003734659206) (lf 94562832302124) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 909828288926007304) (lf 101717107957911) (lf 101717107957911)) (lf 9076870067985174806694) (lf 85770966892568)) (node (node (lf 18143888220177) (lf 8855491096656953032756) (lf 18143888220177) (lf 18143888220177)) (node (lf 869299194305118384) (lf 7305604288900155785236) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507192107217) (lf 100064886734902))) (node (node (node (lf 581639) (lf 1080990363466727526) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8053686344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 828759099599880230) (lf 14027448523) (lf 14027448523)) (lf 3277083)) (node (node (lf 5435957257) (lf 8486322014807327686684) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 5903588682303826657288) (lf 12953460909) (lf 12953460909)) (lf 1826977) (lf 3342673)) (node (node (lf 120407194837147) (lf 94566053675052) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 6124985642184786214924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545428901930) (lf 131950455947288)) (node (node (lf 2885984291) (lf 981884780365316150) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 828759098391920660) (lf 15235342531) (lf 15235342531)) (lf 2023603) (lf 100064887242806)))) (node (node (node (node (lf 286739) (lf 9060319304) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 5100863546) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 7305793441184017317910) (lf 126457193447558) (lf 126457193447558)) (lf 16577716415)) (node (node (lf 1663115) (lf 98964099989528) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 128650914381896) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 936857586492899398) (lf 1728707) (lf 1728707)) (lf 3522861)) (node (node (lf 10403094675) (lf 85769960620060) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 6272568599774962565128) (lf 12282388643) (lf 12282388643)) (lf 1603336999258325028) (lf 3539307)) (node (node (lf 103914386137229) (lf 8855301945472603127860) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 7231817308207136849932) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 810742500255236140))) (node (node (node (lf 1335443) (lf 125353654517836) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 125352379449402) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 7010528444612839030810) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3383707)) (node (node (lf 647185) (lf 126450682920984) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1026940568519524438) (lf 3154468903) (lf 3154468903)) (lf 6107521051) (lf 3391803)) (node (node (lf 12147925139) (lf 1035913684256079900) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571364) (lf 8191075019440519381000) (lf 846777897163571364) (lf 846777897163571364)) (lf 131407143526599) (lf 3424633)) (node (node (lf 6375858207) (lf 1080962874132316212) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 936849886958714892) (lf 175926223028272) (lf 175926223028272)) (lf 16040943847) (lf 864790088797028363))) (node (node (node (lf 11074084997) (lf 1035947770391609434) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 981890279936835648) (lf 11879620745) (lf 11879620745)) (node (lf 5436448781) (lf 936849888300892192) (lf 5436448781) (lf 5436448781)) (lf 3293455)) (node (node (lf 1695879) (lf 8855211860285916020764) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 8855473108646722584676) (lf 1450033) (lf 1450033)) (lf 12913148743045081579550) (lf 3227975)) (node (node (lf 819742003734659206) (lf 94563771940908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 7305793433487435923464) (lf 135802102669479) (lf 135802102669479)) (lf 8121098343) (lf 98965375057944)) (node (node (lf 10625612834976808796176) (lf 100060658876470) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 869298094524989600) (lf 828750302298767380) (lf 869298094524989600) (lf 869298094524989600)) (lf 132507124990160) (lf 100060658843659))) (node (node (node (lf 1630343) (lf 126453166309478) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 128649974693960) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 909828290939273254) (lf 13893198023) (lf 13893198023)) (lf 3277089)) (node (node (lf 9731940489) (lf 85767007715356) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 7305541231908302716936) (lf 132504104607917) (lf 132504104607917)) (lf 1859683) (lf 3473755)) (node (node (lf 981871590655615114) (lf 8486529189186280128556) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953526453) (lf 7010429357724455305228) (lf 12953526453) (lf 12953526453)) (lf 131407411962059) (lf 810733704162213916)) (node (node (lf 11208532131) (lf 100063611813942) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7674737328758622568468) (lf 1613893) (lf 1613893)) (lf 135255098540210) (lf 9328754746)))) (node (node (node (node (lf 1106053) (lf 119856096297032) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 126450682888250) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 6272613645666841002010) (lf 4899528773) (lf 4899528773)) (lf 16510599358)) (node (node (lf 81000833945388945089052676) (lf 105557948629016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1026940568519524428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728709) (lf 7674737355146901635140) (lf 1728709) (lf 1728709)) (lf 3260721)) (node (node (lf 12013723795) (lf 85769960652828) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856916) (lf 7305586267904576503816) (lf 169328347856916) (lf 169328347856916)) (lf 130307497435301) (lf 3285391)) (node (node (lf 846763051944411276) (lf 1026919677798449204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576148527) (lf 7010483400919983849484) (lf 34638576148527) (lf 34638576148527)) (lf 61030076833839) (lf 94567328596012))) (node (node (node (lf 1089541) (lf 8053686279) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 105558217130048) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 7305658338692754096160) (lf 129206509461699) (lf 129206509461699)) (lf 3260681)) (node (node (lf 647215) (lf 1035947767908483096) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1080990361923141718) (lf 7449468967) (lf 7449468967)) (lf 122610245066907) (lf 3244351)) (node (node (lf 12147925125) (lf 810742495758942252) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163456660) (lf 7674593206973476683784) (lf 846777897163456660) (lf 846777897163456660)) (lf 135805726941351) (lf 3187075)) (node (node (lf 14966595743) (lf 981883682867068980) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 6272568606372032331796) (lf 106115691421857) (lf 106115691421857)) (lf 16040911023) (lf 1026919677798285323))) (node (node (node (lf 13221601413) (lf 119856096542810) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275492) (lf 1035933475465379904) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 828753601907441700) (lf 6376005711) (lf 6376005711)) (lf 3227927)) (node (node (lf 7600842271574581133446) (lf 8043591149838238384156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1080989262948466788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14967070927) (lf 3162443)) (node (node (lf 18143619751945) (lf 1053936877918814252) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 7674737322161552801800) (lf 105015642742935) (lf 105015642742935)) (lf 7584129097) (lf 9328721944)) (node (node (lf 12953329823) (lf 8412580088802280210486) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 7674566191972782178324) (lf 5033746499) (lf 5033746499)) (lf 132506990543024) (lf 1026920777309929483))) (node (node (node (lf 79791760533807327459983364) (lf 85766739034136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053936882281627786) (lf 1035947767908483144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714439) (lf 7674737338654227218470) (lf 16040714439) (lf 16040714439)) (lf 3211559)) (node (node (lf 10805715081) (lf 85769960505372) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 6124985639985762959368) (lf 16174686353) (lf 16174686353)) (lf 15504023779) (lf 3277151)) (node (node (lf 18143888236565) (lf 1035922480349102124) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 7674512144379207122956) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1071986469458690250) (lf 85770967253020)) (node (node (lf 11476983971) (lf 8486484158687564480566) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 828750302432985110) (lf 15369543875) (lf 15369543875)) (lf 8121147447) (lf 125353654517818))))) (node (node (node (node (node (lf 155653) (lf 9329115194) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8855464076158700388406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 8191120063133374562326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023607)) (node (node (lf 106507) (lf 94566053412888) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1053967664244621384) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 882806693846089776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162411)) (node (node (lf 14027202705) (lf 85767007830044) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 7305577260705321746440) (lf 3959857203) (lf 3959857203)) (lf 15504007363) (lf 3539301)) (node (node (lf 2214830093) (lf 98960878813236) (lf 2214830093) (lf 2214830093)) (node (lf 12953559221) (lf 5903651734897633214476) (lf 12953559221) (lf 12953559221)) (lf 16175177963) (lf 1026906486276390940))) (node (node (node (lf 1138823) (lf 126452897726536) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 126450682921018) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416069) (lf 7305631313796454940698) (lf 5436416069) (lf 5436416069)) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 125351037042712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1080989262411497548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65427317907527) (lf 3473717)) (node (node (lf 1220629) (lf 8855419025868775440412) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 5903651732698609958920) (lf 101716973740181) (lf 101716973740181)) (lf 129757741613220) (lf 3359091)) (node (node (lf 4228128799) (lf 981883680853688372) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 7453223273088327909388) (lf 12953575599) (lf 12953575599)) (lf 132507192090855) (lf 1053936877918584843))) (node (node (node (lf 1409392645) (lf 125353386082390) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 1053947873035092032) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173398212746) (lf 7305703374689027883040) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 3244301)) (node (node (lf 1433745) (lf 126451891093528) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8855464095949909688410) (lf 16040468655) (lf 16040468655)) (lf 120410617757850) (lf 3440961)) (node (node (lf 84022336846697872777953286) (lf 819749695282135084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 7305703361494888349704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1071983720075411622) (lf 9060401163)) (node (node (lf 14966579351) (lf 8634112153373526245428) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 6272586620770541846548) (lf 106115557171361) (lf 106115557171361)) (lf 62129856716849) (lf 98965107179572))) (node (node (node (lf 73735) (lf 125353386246244) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 126450682921032) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 7674737337554715590692) (lf 6375989319) (lf 6375989319)) (lf 3162395)) (node (node (lf 5435957261) (lf 819740899189112860) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 5460866824533992112136) (lf 12953460911) (lf 12953460911)) (lf 14967070927) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 1026915279751970860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 5682263784414951669772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076604459) (lf 125353654517784)) (node (node (lf 864779649745649808) (lf 1035927976699035702) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235326147) (lf 6494019607249497178132) (lf 15235326147) (lf 15235326147)) (lf 1666396739890462770) (lf 1080963973643681803)))) (node (node (node (node (lf 155659) (lf 981890281211904064) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 8855491097756464660534) (lf 11611185315) (lf 11611185315)) (node (lf 127007486173379) (lf 909828289865531414) (lf 127007486173379) (lf 127007486173379)) (lf 1933500)) (node (node (lf 1155211) (lf 1026919677798285336) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 1080990361923141704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131955422773392) (lf 7674737344151785357360) (lf 131955422773392) (lf 131955422773392)) (lf 3391789)) (node (node (lf 1812111379) (lf 1035913683047874588) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 5903633718300100444168) (lf 12282405043) (lf 12282405043)) (lf 8634112179769926238370) (lf 3391851)) (node (node (lf 103914386186389) (lf 864790089333997620) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058205) (lf 6493947545257412608012) (lf 12685058205) (lf 12685058205)) (lf 16175177901) (lf 85770967646236))) (node (node (node (lf 1204363) (lf 9329115208) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 119854821228602) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 6272640667264605274138) (lf 1663051) (lf 1663051)) (lf 3482023)) (node (node (lf 774704907278172292) (lf 8053653528) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719399) (lf 126451891093580) (lf 3288719399) (lf 3288719399)) (lf 12618104419007622332438) (lf 3424567)) (node (node (lf 10182728842672787832836) (lf 1026906485001322524) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 7231844327605877866504) (lf 103916265447573) (lf 103916265447573)) (lf 6912794663) (lf 3252619)) (node (node (lf 6375596059) (lf 1080962874132234292) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 882806691430170636) (lf 864796144030826654) (lf 864796144030826654)) (lf 132507192058031) (lf 819754097556504628))) (node (node (node (lf 4630814725) (lf 9060679766) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 1035933474257207360) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 882806692772347936) (lf 44535388921869) (lf 44535388921869)) (lf 3211535)) (node (node (lf 1695883) (lf 774704902915325980) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1053962167626055770) (lf 12819226791) (lf 12819226791)) (lf 630813) (lf 3195205)) (node (node (lf 86871553228934) (lf 1080958476085575724) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015777091751) (lf 936849886690279432) (lf 105015777091751) (lf 105015777091751)) (lf 7584145509) (lf 85771235328024)) (node (node (lf 35736342732825) (lf 1053941276905127988) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305118368) (lf 7453178241490100633620) (lf 869299194305118368) (lf 869299194305118368)) (lf 132507192107185) (lf 864791188308672523))) (node (node (node (lf 1122439) (lf 1080990361923141643) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 119852807929928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 855785095410728998) (lf 14027448519) (lf 14027448519)) (lf 3293467)) (node (node (lf 3288604689) (lf 8855256896282189807644) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 6272523563778688778248) (lf 11879686289) (lf 11879686289)) (lf 14966988961) (lf 3359063)) (node (node (lf 120407060603027) (lf 1026915279752052780) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 6272559594774731063308) (lf 106115288719541) (lf 106115288719541)) (lf 1630361895557480490) (lf 9060679704)) (node (node (lf 6644080675) (lf 1026920777310109750) (lf 6644080675) (lf 6644080675)) (node (lf 14161633475) (lf 7010555462912068419604) (lf 14161633475) (lf 14161633475)) (lf 1859795) (lf 105557411708939)))) (node (node (node (node (lf 548883) (lf 9328754760) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 5771952186) (lf 12148121765) (lf 12148121765)) (node (lf 126457663250566) (lf 7674737329858134196246) (lf 126457663250566) (lf 126457663250566)) (lf 16040845503)) (node (node (lf 42333143965709) (lf 100060390408216) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 131949449314376) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1071965575314260038) (lf 1728659) (lf 1728659)) (lf 3178801)) (node (node (lf 12013707411) (lf 1026906483658948636) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 6493929528659879837704) (lf 12282388627) (lf 12282388627)) (lf 130307497681093) (lf 3162479)) (node (node (lf 720662262378037388) (lf 98961147363380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244535) (lf 7305604284502109274124) (lf 35738356244535) (lf 35738356244535)) (lf 62129856929895) (lf 819749693805658123))) (node (node (node (lf 1597587) (lf 126450682920971) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1080990361923141690) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 7674737332057157451802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178761)) (node (node (lf 253963) (lf 131948912148504) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1035947767908483158) (lf 4228243499) (lf 4228243499)) (lf 52232909840411) (lf 3440955)) (node (node (lf 99516339626117) (lf 8855491083462813499420) (lf 99516339626117) (lf 99516339626117)) (node (lf 846777897163571348) (lf 828753600028393480) (lf 846777897163571348) (lf 846777897163571348)) (lf 131407143526567) (lf 3449251)) (node (node (lf 10805829787) (lf 8412697181293080428596) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 7674737324360576057356) (lf 175926223028256) (lf 175926223028256)) (lf 16040943823) (lf 98965106786356))) (node (node (node (lf 13221568645) (lf 1053962168901124186) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 8486529200181396406336) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 999900283084193824) (lf 1695823) (lf 1695823)) (lf 3326223)) (node (node (lf 1433759) (lf 774704905868115996) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 1035953266674679908) (lf 62126769446957) (lf 62126769446957)) (lf 1576312102422429726) (lf 3260743)) (node (node (lf 18143619768341) (lf 981879282807144492) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 7674728314962298044424) (lf 135802102669463) (lf 135802102669463)) (lf 7584145481) (lf 100064886702104)) (node (node (lf 10625612834976808763408) (lf 1026920777309962294) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 7010483405318030360596) (lf 1597507) (lf 1597507)) (lf 132507124990128) (lf 100064886882358))) (node (node (node (lf 1122313) (lf 128652189565034) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 131948912230472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 936849888703545382) (lf 14966972619) (lf 14966972619)) (lf 3195173)) (node (node (lf 10805715085) (lf 981870486714007580) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 5534689829625983565832) (lf 132503030833297) (lf 132503030833297)) (lf 6913040483) (lf 3539291)) (node (node (lf 981870491076804746) (lf 8855464070661142249516) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565532897460) (lf 7231790286609372577804) (lf 105565532897460) (lf 105565532897460)) (lf 131407411962027) (lf 819740903148535836)) (node (node (lf 11476967587) (lf 981884780365398070) (lf 11476967587) (lf 11476967587)) (node (lf 42336097181763) (lf 8191246162823429537812) (lf 42336097181763) (lf 42336097181763)) (lf 2023543) (lf 119852807700491)))) (node (node (node (node (lf 1138821) (lf 125351037042695) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 128649974579258) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 6493974574551758274586) (lf 40136939708425) (lf 40136939708425)) (lf 15973728446)) (node (node (lf 81000834017446539126980612) (lf 1026926274868150296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1035947767908483148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728661) (lf 8191246189211708604484) (lf 1728661) (lf 1728661)) (lf 3309873)) (node (node (lf 14161207443) (lf 1026906483659030556) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 7453160220494521352200) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 129757741859012) (lf 3309935)) (node (node (lf 846764701413179532) (lf 1035926877187407924) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576148511) (lf 7231844329804901122060) (lf 34638576148511) (lf 34638576148511)) (lf 110620845065368920025317422) (lf 94567328710700))) (node (node (node (lf 872488965) (lf 9060679756) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 105558888218688) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 7674593220167616217120) (lf 129207314800843) (lf 129207314800843)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 119854821228568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 126451891093590) (lf 7449600047) (lf 7449600047)) (lf 122610245001371) (lf 3309887)) (node (node (lf 810733704834072708) (lf 810742496027377708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 7231889363602151653384) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 3219847)) (node (node (lf 10671579287) (lf 8486529193584326639668) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 828744804740546580) (lf 106115691389105) (lf 106115691389105)) (lf 8855513644349823500462) (lf 1026919680415924276))) (node (node (node (lf 11074183301) (lf 1035953267681312868) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1080969471739166784) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 7010528450110397169700) (lf 7449747535) (lf 7449747535)) (lf 3277079)) (node (node (lf 1187857) (lf 8412526031313100505116) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 8855491124144743727206) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1827035) (lf 3195211)) (node (node (lf 1261025489527685140) (lf 1080958476085690412) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505322663) (lf 8191246156226359771144) (lf 135802505322663) (lf 135802505322663)) (lf 8121000009) (lf 9060319256)) (node (node (lf 106113677893777) (lf 100060658991158) (lf 106113677893777) (lf 106113677893777)) (node (lf 6644359235) (lf 6272631656766815633428) (lf 6644359235) (lf 6644359235)) (lf 974947) (lf 1026920779927552054))) (node (node (node (lf 9740205138888510980100) (lf 981870486713761816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 1053962166686400584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 891813892698193962) (lf 16040845519) (lf 16040845519)) (lf 3227943)) (node (node (lf 11879456905) (lf 864776895194464284) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 6272559592575707807752) (lf 132504104607889) (lf 132504104607889)) (lf 15772459235) (lf 3318163)) (node (node (lf 18143888236557) (lf 819754093060210740) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 8191020978444014092300) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1071986469458690218) (lf 85771235688476)) (node (node (lf 12013854883) (lf 8855419040162426601526) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 7010483406417541988374) (lf 15369543813) (lf 15369543813)) (lf 7986798679) (lf 126450682773515))))) (node (node (node (node (node (lf 286725) (lf 105562176553024) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1026920778652483638) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 855785094336987158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781943)) (node (node (lf 221195) (lf 98960878764056) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1080989262411497544) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540187664) (lf 891813893100847152) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195179)) (node (node (lf 7674638256168252833928) (lf 85767678918684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 7674512142180183867400) (lf 3959873587) (lf 3959873587)) (lf 15504007331) (lf 3309929)) (node (node (lf 88521223397525) (lf 1026919677798334516) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559213) (lf 6051225687487578062860) (lf 12953559213) (lf 12953559213)) (lf 15906726117) (lf 1035913683047514123))) (node (node (node (lf 1204359) (lf 126450682888203) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8053686330) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7674566195271317061658) (lf 44535120437257) (lf 44535120437257)) (lf 3293443)) (node (node (lf 702640716170477700) (lf 126450682888216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 125352379449420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232641372183) (lf 3522869)) (node (node (lf 29138736029715) (lf 981870488727535644) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996995749) (lf 7305604282303086018568) (lf 103915996995749) (lf 103915996995749)) (lf 1892455) (lf 3391859)) (node (node (lf 6375612447) (lf 1026919677798481972) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 828753600296828940) (lf 12953575583) (lf 12953575583)) (lf 16175194347) (lf 94567060668460))) (node (node (node (lf 2483134469) (lf 126452897726550) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 1080969471201968192) (lf 12416508069) (lf 12416508069)) (node (lf 1053962173196812426) (lf 7453277327278972731424) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3260685)) (node (node (lf 1695889) (lf 128650914381848) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1026940569861783642) (lf 11745452199) (lf 11745452199)) (lf 999919527894007962) (lf 3522881)) (node (node (lf 84023517438318590189256710) (lf 8412535047308448284716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 882806691161735176) (lf 105015777091763) (lf 105015777091763)) (lf 1108012517094375590) (lf 126452897726475)) (node (node (lf 14966841503) (lf 8855473082258443518004) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 6493947549655459119124) (lf 106115557105825) (lf 106115557105825)) (lf 7583965233) (lf 98965375615028))) (node (node (node (lf 188423) (lf 125353654681700) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 128649974612040) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 828755801064947750) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 2214731785) (lf 8043600157037493141532) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 5534653800828964536328) (lf 16174686383) (lf 16174686383)) (lf 14967070879) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 1035922479140929580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 5903624713299868942348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630363545429098570) (lf 126452897726488)) (node (node (lf 1335331) (lf 1080963973643829302) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7010528441314304147476) (lf 13624729795) (lf 13624729795)) (lf 2023651) (lf 1080963975456096310)))) (node (node (node (node (lf 286731) (lf 1035933474257109003) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1080963974181027894) (lf 12148056227) (lf 12148056227)) (node (lf 113263053914246) (lf 936849887629803542) (lf 113263053914246) (lf 113263053914246)) (lf 16577847519)) (node (node (lf 1269899) (lf 1035926877187244056) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 126451891093576) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 909834889216999492) (lf 6107619411) (lf 6107619411)) (lf 3440941)) (node (node (lf 1812127763) (lf 1053928081825792028) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 6051207670890045292552) (lf 12148170915) (lf 12148170915)) (lf 1876069) (lf 3441003)) (node (node (lf 88521223348365) (lf 8412580087702768582708) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 828747003226963980) (lf 12684992669) (lf 12684992669)) (lf 15906676909) (lf 85771236081692))) (node (node (node (lf 1335435) (lf 9328836684) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1035953265466703930) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174317131) (lf 828753601236353050) (lf 58829174317131) (lf 58829174317131)) (lf 3514795)) (node (node (lf 253969) (lf 119852807847960) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 128650914381900) (lf 4228259887) (lf 4228259887)) (lf 1794139) (lf 3522871)) (node (node (lf 99516339626131) (lf 8634112140179386712092) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 7305631303900850290696) (lf 101716973625493) (lf 101716973625493)) (lf 56631493189671) (lf 3375481)) (node (node (lf 4228112407) (lf 98964100186164) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 891813890684928012) (lf 1581121) (lf 1581121)) (lf 16175194319) (lf 98959939239947))) (node (node (node (lf 9463472261) (lf 1026940571136852058) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 105561169952832) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 891813892027105312) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 1080983765390327898) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 3162439)) (node (node (lf 100065692762246) (lf 864785691287486508) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091735) (lf 999900281473581064) (lf 105015777091735) (lf 105015777091735)) (lf 8121016421) (lf 94567060045848)) (node (node (lf 87045020344130017658339344) (lf 1080962874669400116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194305052832) (lf 6051252713483388846100) (lf 869299194305052832) (lf 869299194305052832)) (lf 132507191877809) (lf 100064618414134))) (node (node (node (lf 1237127) (lf 126452897874022) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 125351037157448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 882806693175001126) (lf 14966989007) (lf 14966989007)) (lf 3178785)) (node (node (lf 5436088337) (lf 819740902141902876) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 828739306377019400) (lf 16174686381) (lf 16174686381)) (lf 1712289) (lf 3408215)) (node (node (lf 711654513434574986) (lf 8855419034664868462636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639157) (lf 6493920523659648335884) (lf 12416639157) (lf 12416639157)) (lf 131407546245323) (lf 9329115160)) (node (node (lf 2886000675) (lf 1035927976699068470) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 855785094202769428) (lf 15235375299) (lf 15235375299)) (lf 1859763) (lf 9060286522)))) (node (node (node (node (lf 548899) (lf 9060401224) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 119852807815226) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8191246163922941165590) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16510730462)) (node (node (lf 42334217805837) (lf 4832313368) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 131948912230476) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569923) (lf 936859785516154954) (lf 14698569923) (lf 14698569923)) (lf 3211569)) (node (node (lf 14161191059) (lf 1035913683047907356) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 828744803935240200) (lf 819754100241744018) (lf 819754100241744018)) (lf 130307497681061) (lf 3244399)) (node (node (lf 846764701413228692) (lf 98961818452020) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244511) (lf 6272613637970259607564) (lf 35738356244511) (lf 35738356244511)) (lf 62129856929871) (lf 819749699509993516))) (node (node (node (lf 1597603) (lf 128652189450316) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 126451891093562) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 7305649331493499338784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3211529)) (node (node (lf 385055) (lf 8053686296) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1080983764853276758) (lf 7449468971) (lf 7449468971)) (lf 12765570287405265141786) (lf 3473723)) (node (node (lf 10537312389) (lf 1053928082765594652) (lf 10537312389) (lf 10537312389)) (node (lf 828761849185206420) (lf 7231871349203642138632) (lf 828761849185206420) (lf 828761849185206420)) (lf 127008828350631) (lf 3506553)) (node (node (lf 10805829783) (lf 8634058110177997701172) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 5682272796012252938260) (lf 175926222913568) (lf 175926222913568)) (lf 16040943791) (lf 98965375254580))) (node (node (node (lf 10000375941) (lf 1080983766665396314) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 8855464081656258527296) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 7305793446681575456800) (lf 5436465227) (lf 5436465227)) (lf 3195157)) (node (node (lf 1695903) (lf 810733699665920028) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 8855491123045232099428) (lf 62125695672337) (lf 62125695672337)) (lf 1576312102153994270) (lf 3293511)) (node (node (lf 13745439023113) (lf 1026915279751938092) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 8191237149027105013768) (lf 105015642841255) (lf 105015642841255)) (lf 8121016393) (lf 9328607256)) (node (node (lf 106113677910173) (lf 1080963973643714614) (lf 106113677910173) (lf 106113677910173)) (node (lf 4765294659) (lf 7231844334202947633172) (lf 4765294659) (lf 4765294659)) (lf 1085498367919390896) (lf 100064618528822))) (node (node (node (lf 40133852209157) (lf 131950456012912) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 8053768264) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 999900283486847014) (lf 16040714443) (lf 16040714443)) (lf 3309861)) (node (node (lf 11879456909) (lf 1035913683047759900) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 5682263782215928414216) (lf 12953460881) (lf 12953460881)) (lf 7181475939) (lf 3162463)) (node (node (lf 981871590588432522) (lf 1026915281094344748) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115755) (lf 7305577262904345001996) (lf 34638576115755) (lf 34638576115755)) (lf 131407411765419) (lf 819740903416971292)) (node (node (lf 12013838499) (lf 1026920777310191670) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 6272586621870053474326) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 119856096297018)))) (node (node (node (node (lf 1204357) (lf 125353386082376) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 131948912115770) (lf 15369281669) (lf 15369281669)) (node (lf 5436416071) (lf 828750302701420570) (lf 5436416071) (lf 5436416071)) (lf 135255903944894)) (node (node (lf 86321394720901) (lf 5100863512) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 1080983764853276748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1613973) (lf 8191291226307494019142) (lf 1613973) (lf 1613973)) (lf 3375413)) (node (node (lf 12013756563) (lf 85769960734748) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 7674521149379438624776) (lf 169328347742228) (lf 169328347742228)) (lf 129757741858980) (lf 3342703)) (node (node (lf 1302559) (lf 1053941275965325364) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 7305631306099873546252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13503521126143666798638) (lf 981879286095626284))) (node (node (node (lf 1409359877) (lf 8053686283) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 981890277923422272) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 6494019613846566944800) (lf 129207314768067) (lf 129207314768067)) (lf 3326217)) (node (node (lf 1187979) (lf 1080989262411497496) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1080992560946430038) (lf 11879702699) (lf 11879702699)) (lf 122060489244874) (lf 3350935)) (node (node (lf 30238650343447) (lf 8486313016404165951532) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 7305676339897124077576) (lf 34638307581975) (lf 34638307581975)) (lf 135805189808295) (lf 3416479)) (node (node (lf 12819095707) (lf 8634103146174271488052) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 7010438369321756573716) (lf 106115691389089) (lf 106115691389089)) (lf 1974385) (lf 1035926877187244043))) (node (node (node (lf 13221666949) (lf 1035953265466703883) (lf 13221666949) (lf 13221666949)) (node (lf 101166211170440) (lf 5771984968) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 7453250307880231714852) (lf 5302214727) (lf 5302214727)) (lf 3293463)) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 1053968764695822438) (lf 11879702701) (lf 11879702701)) (lf 14967070879) (lf 3244363)) (node (node (lf 1261021641035644936) (lf 94566053642284) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 8781541966586139164680) (lf 135801968320663) (lf 135801968320663)) (lf 8121098313) (lf 9060401176)) (node (node (lf 10805813393) (lf 100061330079798) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 6272640663966070390804) (lf 13356277955) (lf 13356277955)) (lf 974899) (lf 1035927978913873974))) (node (node (node (lf 9740205143287027277830) (lf 1026906483658555416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 1080983764853276744) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 909828291207708714) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 14026940553) (lf 864776895462899740) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 828743704423596040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15369789635) (lf 3342687)) (node (node (lf 2214830107) (lf 8412535051706494795828) (lf 2214830107) (lf 2214830107)) (node (lf 1414164371814563866) (lf 8781316788803793485836) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1071986469458493610) (lf 85771235721244)) (node (node (lf 15235080355) (lf 981884782378696758) (lf 15235080355) (lf 15235080355)) (node (lf 125357547602052) (lf 7305631311597431685142) (lf 125357547602052) (lf 125357547602052)) (lf 7986798647) (lf 128652189450298))))))
set_option maxRecDepth 524288 in
private def p26445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa0a6c06f029932ae0478caa82e3023c0b8416f811e05ba0bac08f02e9104e0398412882b01cc20a4cd587ce3352651c055199d063e0388ca2814f063c053468585a2358a32bc68504d904b631b873d0cae04b20e7c1cf00f137062848038829f01bc0a74dbf8d4a1a4639186909b0b015c6914d4981d235220a8c06f02a1052e03781b70295342e1578d0a9a670ec40e94d0b81da0ec416c46879a661a1a027c04f01e60202396c04f01e6348a053c08d01ea029a31cc6390e5a19c40e84411804e00d4208441780e6105a35ec5a70c39197e32f86818dfa1af233ec2b900d206ac6c2867d1a1519b633686808cfb19f439686ba8dc71afc37146658e761992670cd0b04ce33826dec10b02aa051268dc1b701b532f668d826e99670244659465180aa32f2117c069045d02f632880bc9b77013c0798d269b73041423680da93f727ec26489ee9b6f04146dac46f01b536ce17280da9b630b9c06d4daf8b8a12126d6c0f9033936ae36786349b5303142464d8d87b63632696cd2d0179369e1598d0a9b47041469746dd8e7a1b72697c091057e036a325c065017a192c39d863500fa001c68742f585ea036a369c0bd1a5e051a327c0bd0c96193c39d872d0c6a1b4c6d184048893024c2244da580e20b0406d4d9f8356021c6cf4da3801201f2222c09308ea11126d0c33f1a31367e087833f1aa5367601e809c9b3703a422f8d8a9b2f115c03283db1b2d36660328d978842101a6cac0e908ca14b46c54d938dca12126aec2b31ab9195632a80bc9b2302f4325873b0c6a01f26c7c06502b2051a6c6c565086d362e211862580ca18926b9c1591ae5362632580bc9a1f343c1174d8782721282393c73f0e4e17926bfc0651afd36161bc839e9b07355c34c4d8181ce01fe032807e9aff010403c4d7d82b2039c1568d189af701943904d7980ca010c214807a9a6b0ec416e4d1980ca197c37e8681045a004c0038d188cbf019431e865f1a6934b669682328d171bf43454d778222347603781c502991b6635f86d88cdb1bf4336464d8c9a02f20b2c379017a34740b24cc9817a121c664864a9ab335bc1db41cf9ab2073a6bac06501be026403d86459aae1912135c08904d51ace39f86b29ae7019407381a3039e051432d86709ae31bac35f86489adf1ccc36246f18e7e1bc2399c7350e65194e32980bc99bf055418d46c1860a0c6a342c68519be0b62358c3b30d821ac26b6c24506c51bb637683189ad707841e74d69860a0c626b3c6a70d921ce46544d6586321a9c36487390c11358e23880da8cf303cc33c4d6180de070c1a7814a9aa30c146a84d1b817a346c3434d5f8e761a126aec0bd1a5a342a6adc72d0cf935663388d578e5a18e26a4c0691a9135560ac81ce9aa7019c05e8d2f0291354618c8cfb06f9353e3a086b09a9b1a1c69982da9a9701446674d49807e01e2321c73d0c85341e68382da815302340544d39811201a40f78d3904da19ec6a3c73d0d0d34b6696867c9a8b07841e94d43811a0164054c0f9015135060348d389a7f024c2224d29817a026c325873b0c8119e6046804f014918a6049846b0889188633c86810c4218a431a86d71a5134f632780bc8c4b02f4325864f0c42189431a86d31a5334a403e4d3b8e5a1b4a69cc1ef045d34de1ed84a7081534d603c8005028934ce39e86969a63024c23580da9a5734ac05e465b8e5a196a697c65b1a5b1cb43274d2b8ca233640a2469d8c521a72694c009080d349e04680a88cb31cec32c4d2580ce010407381590e4301e405e87210c6919ae38d866a99c3338416c4d23811a029a68acd150cf134860d481449a3f1cec33c46678e7a199a367c73b0d9d34763338d1b8e7a19320b9c08f02e5197632e871b0cfd34660a280791a2f196468ac73b0c6934360488d0c99a7024c6694d138c521a02688c1e109e11c3639f870c9a1f1a0405e86290ca53436164827882ef023c0bb4d0b83de08b20bbc11902ed342616c8d07817a1a54390c73b0c9518b6316872099d308746744d05811e05da357c5a90c3118c631886ae99f733ec35841ff83fa07fc2f94cf799ee1ac2681c3051a03182418d86ed8e621a8639f86a08c671bb4319872f0c1133fe0fc80388d8318cc3604cfd876a0d0c354c6c10d471d04354462b8d460ed431586c499f71d0434f4cf986060c6a394c1430685198e39485e48c5f18bc3314cf78e821cba67ac7410dd933ce39a86a285d30bf417480da8a1b00cc01a850c99e30b2413a4cef858e09da149c1f5052609d2676c32b022a04f2663c3e7198d33ae049847307ce1122674c37319cf0e141994ce599ca339c2a685591559339e558854f155533965538aa50aa62a8a671c2db19c319e466fc73b0d2933761c3860c881f01cc2074cdb8daa336638d865c99af0334069803883f307dc0fc85f299ab01cc239840e99a711d42244cd188fa036a667c0fb010301b404046f78e761bda666c10105fd332e24186cf19931cec3724cc7812611cc2204cc5843a149265dc09307c232ea661c46d198301cc1ef8410997f01b42368410997b01b407f8080997711ac2204cb988da103a65bc38f0c1932d61c4860c99670b2c13c4cb183f609d2657c53d194532b62fc8608995704840b84ca98bf61822653c493092a00e2652c307072a0dea651c1fb058e090a650c2d50511) (q (ReplayFast.packedGroup 6 0x39ae10a83329cd3044c0b74e6785960a4a732c5850c19396e1f384169adf162c2ed486d8d4e0c62434c4910941217e17c85d490a30e1410e833a906b0e14306480f861a0cda3dfc38506691e8e27e857a8f0f07841e646f585f20f4a379c21506711ae628084ff00711a4e24884be851739b4737885109ba1a4c37a86b9010e022441a828b1cca1af2145c28b0d261bcc348886d0c1a39c4266878685171a4c37a86b90de61c4434880850112182c72d886d1cd621a42c3858910be1e8c146828b04120b4c16a87bf101e0dcc73483ca8ad717a425f42f5811602242b542e385c60bd2438c7fd09e121262d885af01b61ff4413c48b09e11f862d880da8e8f17e430487139ade0ed2349c713104e212434986170b5e16c430d83930e8e020c3fe84f1091621c406d8e67075639cc3f047fd83be076406d469390e218143f085eb104e1a4c389c787099a20d2349c085011239cc3fe860d0b16163472d885f0f461c4c349828d040e08243df8e7582720ce23fec3891cce203c1ca87fc9ce71ad43998ca8904f21b441388709ce302140448389071e203c3d182d5051539be26488349093021c04584cf09ba2144424848f096d39b64348e6b906a021c04484c910a213743fe8e6b06fe0e041c983070c3618143f04e6b8116022435a86b70e661c442b685dd0c1221c2413c55f104d39a604380891ccb0e4c7324e67810e0224732c37f0ff9398e18283809cc307d413b4e5f8e661c3a72ec46f0916036a72dc08b0112162c2c2885f10d2396627b856c9caf11dc2de4e5580d21b5c69d8d131a7a003c1174e53811a03d406d4e5187be103a727c0f91c9b016c6914e4b87b6108c724c4071b5736ac03e4cab836a077c6554e478376040c6da473d80ce129c39e8cdb029139160c180989c87010c074842900f93906281857a873f0abc1d886530d020e7a71fc043083a101c71ecdab00f538ee16285cf1c7311c42de414b8232052a71bc1bd023205ba655c4bb195538d62e085290b3938ce08f816e839f0ec40d281ce9c6306bc19f81449c5f044c0da818702dd38b61ef8dec9be7161c6f94e2b82de05cc09084be9a9b0a040f58d4c9c53016c693434b829e0d2c65c4dc183860532285c50b1b8114ce29985390be5389e24884c48b9b173417f4e2585d6349a711c2c305fd0d56302861686970d2c1aa83eb87d60fa42f9416581120ad40b24e21871a0cca65ec089056a0de465e4e1f9a2a08ba1e3c3c70c1938762d786169c3734541164e19861a0cca70bc45b0e2938561ef8cb887870f0c3064e13867a0542708c03d084e114403d86450135383e2da86169c1b0ef41d64e0b8036348a704c4fd0a39381e2c28e058b4e15fa6fdcd5b1bf5346e0378d1a80a301440404e0381aa0792700c1c7075937fe16181c71b6d33460e38cd08d0b070c03786849bfb00d42074dfb867a369a6fcc479082d37de156852b0b861672668c2d119a137d623c84149be713f42c04df182fa07426f7c111029937b623c840e9bd70c141bd4de988a2026a6f3c3190d421b0c1d94de5806e0ffa6f1c0090809338e156852b0b86338c1174de1894e05226c9c7151b25377e097820f0071374e6e983ac9bbb0cf41d64ddb869e37660e181509baf355c03e4d499a9200fc0964dd58c4e1a7a029c0530101374e16886169ba30f5c2034dcf81b20eb26e6c2d1054311ec06d429d8542182c14e4d4d855635341364dcb8dca120a6e4c0f51a4d371e6d3865d1a41371616883ac9b8719646904dbd875e0eb26dccd5700f1367e31885e49b3b015c0564d9b8ce607426ccc03f025a01e232bc089050207ac32b43e387ca0f8c2f94d95835a1c526c7c0590536349a6c6c0791a2e34826c4c6a30d3d35f623d841486d3056469040a780ae029a1b0c3610bd60da2670c06919c1195e15586569a1f01a46874d2d80d234b26bac08b1b3534e61568d948c4301ac3104d258346349269bc45b090d34d61578d348e83022c6c6473f8572367a39ec4611a6d1cee0428d748e6b068c6de472b80e636e2392c1a31b1d1c8e0d18d7c8e3f11646cc471d810a367238dc2b31a7101f6032807c80f3019403c407b80ca01ea116c06904590276042809c84db02241364167810e059a0b4c08702d1101e03584068133021404c4435811610d2202c06b0809102e035840a881301ac204423180d208c211ac069046908ce03482328293019c0a4414780ce051a0a2c067028910ce04584328137021404d426f811209ba21bc08b086d198e39a86628d5b1cd435647038e6a1c0a346c73f0d191c5639d8d888db71cec38a46c98e761b6a363c6c90d8d1ae636486b88d4f1b2435346938d921a4a388c7230e21189e3a086268e171d0438546bf8d7e1c7a384c6bf0e111bfe35f86fe8dd71afc37546fd8dfa1c72383c6fd0e0d19de37e86768df71c6c37d46738e3619ca311c73d0c451b3639e86cc8ceb1cf433a45e58e561792313c7250bc9006631380188c47188c00c41cf81ce01940e74da780d2369a690c10f00ce3482677c09119dd33c60488cf099db0174676429381220a4a65cc073197111060498440815b02340564caf80e232ba221c0930885111e0498446848701c4121427d812209f213ac09104e909de048827684f3024413c4cb1812232c213dc09104f5054e0378152814b023405240ab811a) (ReplayFast.packedGroup 6 0x1f9e0d4810f02911f8e03381b10ca51f761f785f28fab12f4663471b856608d216bc08b0aca07bc687822f0e361a0c16b86bf0b391f0e1c785f5833206740898d048bbf11dc2b983ef088517762fb85f90bea2aec3e18ab709ba186c30b83930b2616cc5158abf0922177c2ee84c1097e0584216837d1c96159a3e5c161085a130a3e1c5f909922a5a385c70b0d3d1ef62d487b18c06185a3d6c6050746186a3cdc60b1ad51e5e0dc8e8a8f2713f46f98e670af51e2e27d851c8f070c4409983388e0b21b438242a5811a02442c7822305491dfe10a829c8ef3085419d47739c3e01f23b8c3930d5f180c35747698d6a0df23b0c39b0ec21d963a482f28ec31d243a8c78309921dfa3a6c58517910a8e2c5860c8107020c3a6876505461e5c1cd83730f261d4418387610ee10a8e17582a285e71334265883085470bcc1c3808d01220a8c14e858f040e1dcc3f383730ed21f0a3b9c20706e61dcc30487310d4235a42ac87bc8ee717ec2ac87dc8ecb1d34041808d01221e6c17988030ab20bac3fd875784320a72179c387011a02441798ec88eab0234047819a8e9b020c3a687cb06e61d5c3d883030eaa1de43b0c1291ace0c6a3aac7b106060234047838919521cc4350886706351d361cd874c8ea7118c2d086fd0ca51d361b9827f1d76024c046802d003a0244017808f027a1d4c1e483bf0e9a1d9413387550ec22e342178247044e2e246f98097106d1d86016801d027a02340b183790ec22dcc1418bec8eab099c13f8093011a0074048802f0f5a1d543f181291be62e4411387dd06f208245d14765877e0f24016801d027a023404887650f5a1d540948b6d012e1f523b2c02d003a04f40468091011e1d940b18ba90ec22db414387728ec31d243b081290f711dce3f58be717ba0cfc1238bde8ecb2e2c5fb8c3118660cfc1438c2d048e30a23a6c08d0122023c3bb8773060e1d343b28381171630c435a82870f0333cc6b4476584fe024c00e8091005e099c5c6878b085e37cc113474d8e9a024c04887810286215413383790f1637cc3b24855812602440478c0309d6130c60284b50f051d963b9827f011a0074048802f044e1e141048ba318b91d4e1b980831d76024c04887530eee1dcc3b282670f1637cc3c282090ed3359c6b447658ee61d946b386c08ecb1d3405f801d01221d945fc81430f011d960aa815b01022c4a3a9c02d003a0dcc09e827f1d76024c0468091005e023c5cb826710aa2e445dc8b81170a05543b487531be6089c3b28209170d21561b981630e921ee40b1802d003a04f45cb826704fe024c0468091005e21543b08df30252089c4278209179e05f45b44bb985060a140c18c1d04a230625c8c08d011e2d941418285178e09445e14b8997022e2419f8b90975302340488ba903022f925dbc7310d4235a25c6c08d011e0a141408b8c97472e8c1418c60972f024460d8b9702fa06045e84b97983602340488b6d02f62e5a42ac8550f15219e092819a8fd71fac43383bf177d219e5db8b6302fa2ee23f5cbbb06f22eda394c6010e51020e402808307361e3c0b1885b0e93024c0478e26873b099c2188c8118060cfc634439b8712078475e409589ee099c218856c8107023404780830f1e0e241b987c7073a0e6c3d4809501260234048808f085e08244338df310ea099c5c58287186110be0468091011e2e1c614828318550e761b987c70712081c1288d51072635aa1cdc389011a0244047829d012b0f240cc4083810602540bc808d005a0074048808f06e61dbc09e87c702522d945e18285178902560bc808d005a0074048808f04a20dcc3b7813d0f8e04a45b28bc705062f12041c7eb060e1ea4768839b073a1ea404680911d9a1dbc3d4838702f21d241d78093011a020c016801d0122023c1288215054604f43e38589025221d44208b65179a2f1c04a842f1a113b46046809106fa1ad467982eb053a081c6b483730f8d3b3e3c784cb10b53b36175829c9d97162466e4ec98b1a0a8a763c267070215a4725c7110d6d306e0468091011e2e2c60d81831789381622f8e4a90ab058c42a4bc9812602447024b9b97362f2275dc0c9005a054a5eac5fb1d8d2e6e75d8bd503022e6a610c6b30d552f265e48c209d8f0d0c762c6090c621ce2761c03d00f6191438e4ec18bf60c1c18d8d899b120d0a75fc80d0992202a67ec5fb060e0e5467e4ebd811a023c0cc4e6d870e39b25e4cbc903062e4275dc17b02fa2dca75ccd1702893ade10082030be53ad6054838f1a453ace08786d29d63022c23087149d5f0ae40d98d3c9d5b06fc0b74eab82023aa60dc80da9977130465d4ea782023a960dd80da9d470afc1488ea183ea09d274fc1b905863a761e083ac99170f241df8c8a951b15742ac8a8c9d37154c2ab854f150d3a6627b85129d2f11342258b748e271c4c6544e3d9c7a101274ac4410b053a4e08180f516f536ae22c84211b561022748c5651a993a3e25a84329d1b14f4121459f8aca167a745c0910592036a744c10b021e2d92743c11f1a093a1631186368da7019c3694e8380c200e2740c6070be51a1e15582d90d0e09aa73fc2ab03d60a041364e7d88ce14a42034e7b837a04640a94e5b88e6396a73cc30d071a0cd273bc1bf05920eb2739c29901ee349a738c60b032e13ac2604e6f99e61b12736c2eb07a5))) (q (q (ReplayFast.packedGroup 6 0x15c407082d68ae301b4039806f1636068c0aa81d103060b5a26bc06d00e601bc58d81a3021605540a3865b0ce2030400d80ef15ed026e0c180e101350646036807309de13ac5ad8b5d0e8a21340c884d7168a15742ab855f108a211c425825109f62f7428f44d780da01cc0378b1b0362116c0388b3900c60ab407884d6832313bc311418980da01cc3b38b5b021e01bc58d8b490056006c0c4814302aa050459784eb16ba116c0c8860d0ae2163c1ff86228ae3116c038807300da2ce406880c10e6a15c415682b905762d1464585cd16bd15c62b8807100e601b459c80d100c600a469e8d5b1b4e09d459f457181a201cc03680290112022c59f8b590ae209da39ac0c100e601b400d80e51a4e2bca0c8c07100e601b459c80d1019e03040318029078a07940c8838f15e609d404280e51aba2cfa0c4c7670e6a01c4039806d167201bc58d8b4901a2033c06080290eda1dac30683c503ca0e341c7818906ea09d4593833d1b8e2cfa3b5c07300da1e2c5a9855f17ba1daa39ac10f00da01cc5a48b2f0ece2d6c07787350c1a1d74240876b17ba2c945a9844b16b11cd6036807300de2c6c0d1810b00e22ce406880cf00c62c0c0e886710cb61cd4718833d16a20ee41d64b03819e01cc036802702f205ec60d476780da01cc0378b1b021e13bc59781550eda155c2af8767172e1daa57bc1d102f2060c6918af28f170fcc311467d8a5a0ab40768e550816004400b8b128c4701cc03683f596060fd45a9410f8f1619f4039806d021e064c5a98b2f09de0fd62128b5a832701b420d8b2d09de2c0a087c78b0cfa01cc036810f18322d22087cb370f1619f4584807300da064c5a98b0500e601b42128b5b021e0b5e59e8af2821f01b4039842516b601bc58d81a701a2018c014808501c2012416b860d065a30cc5f88179031a2bdc13a8b27067a2cfc08782b303de08b433d86430c460fd404d42d781a201cc0368029185217442c2858d0b962c945a2827716be2d641568b3f08d214ac16b41938cfa1e2c58481c9166e133c0398071032613c4578852d094e211c42685450abe172c4254b3d81a603045ab848c9607107c60441938cfa1e2c5848b370326183226bc6550dfe135a578c06f00da106c58c419388ca069c036852d08362c0c1968bf1167a064c1c4808905662bc41ba80e115e92cde3c5867d00e601c40368b3908362cda3c5c4290f152fc6013801b02792f3619f8722978318d403c4b07850e02723c5c4230cfa01cc3c58afb8856326a3c5c0730cfa108c0378c1309de315c0ac876d0ec7155c2af855d0ece1dac3b1858b0f152bd619e8d2c8cfb2c245f88bc1084601b4015801b093e0ffc038806f15ea2bec5e684a7160e14b461588470c1a2e2427d867d0c0e147c10e837497d301bc03681a703622c325e0c0731782127c5f9807300da10ac5824be384ce32925e0cbf11612127c039806d1856183427780cf018201bc013801b160a2f045ec81b102b23ad4605816f00da01cc582806f17820564073807117c603440148179071e0e241c681d104ea0dd43388dfb17d12fc60368073093e2bfc2118bf098bb03a415687150da618d400280789867009c00d838b071e04f2618c1ef1a1d30b61598d409857034c0608bdd091930a606080d3091930960d78da0983705bc59346978cea1a5a5abc0c100363ad40548b558b1a1832584cb0900e601b460d8b5509d22d7420d849f16ad2d565848c1b16aa309259ec0d100da009c00d8029065a04f424f838f04ea2cf25aac06d083e106c24f8b54984b306c584807300da2d6c212849f16a530762bb827c983710a45848c1b09d2127c039842b0846326a60dc0730846127c64e4c1988362d1a5fac7310d4233e2584c07300da2c245828bf508562fca605c07317962f640ca8c0b16ed2fd6584807309d22fd2584c4231611302e0be874a961301b4584806d09d2302a607c4bd10a9302e5e68b069813106c5aa4c0589f6147a601c2b91b411526350831e8a8b15242f3854497f330240ac8c4c97ef00442054bed8182382a5cacb95184a06045cf4b95830605ec5ca4be78cb205125f2c07300de2ffc0ab8bd897bf07a45894bdd8056006c2c583fe972f180c5cb4b2581a600ac5ee4af983523aca57bc32d07120dd2575caeb15f22b940be8af695d72f7c575818116492f7e0c1817b15d12f762c2844297a318ac3604bcf80e601b420f8b48979b01cc036841f16092f2600b80071c912f1e039806f00da107c58d4b0180de01b45804bc58b1e33725e1c58f0c1908ae6bf863504561c525dfc3031bcd2ef61eb8e3e9777375418c4b0195fa2c0457f806f00da2ee60aa8b16960301bc57e806d16552bf657e815902b62ef257ecbd302ae2fea33ec06f00da2bd40388afb01a2033c0138029075e0e1c1c483b904ea05bc5808afd15ee0cfc33e4ba9846a19740a44ba382ae303a599c06f00da2c84599815516112e5e03980710b5215225c8c07300de01b46058b4902b2313a5c6c7670eb2100c3af4b8980e601c45c3c4fb0a8d2e1631d86d508421014004807a970315dc2bc854096270ab468746218c4208ba354c6a907692afe08f8115032d2aee0de814c956f07a454bc2bb045d28ae241886d9bae1ba2433c47b082d21561f08440900704340c081668ff7181430c44bb897634123f5c4b502d1) (ReplayFast.packedGroup 6 0x162c2924d23832e37240cd4cfb80aa0972677c4fb1d0132f610f852499770c0c2fd8340996314c45894759807e1d6264fc40f0a89327623a8c828b2b13e42ca85689937157c2aa89c89933157c4ce49cb9396157c4cf4c8d857e09da645c3f10071320e1f08442990330942214c7b8c0e08fc27d854298d30904632c5470a86318623d840e98b304946804c5787de1472377c6a10ddd31161f08446987730ec2ac855f150930ee56b855d152130de16a8209177d30d6126854498670c0c6804c2b8a02084428f48dd934e133446e4c298922018402e84a0984b162c5a84c1b99e62fb260cc4a716f9305e38386d68bff0c0c2ff8626982b0bec2ed4c1385f20f2a605c60706cd302610486ed8dda32a25ffc3031ac92fd617d8db097e701640564bf184122fb618183188fbb0fb43ee4be98bd21302574cae91cb12f96169829e978f0bbc5e3472d8e5a0a9a5eec46b08ee175a5e7c46b08852f261f3847308852f1e10c829e8ddb0c0c3764bb585d62e8e040825c8a9315243044b9f8ab215744d04b8d82862f525c2c5590aba24425b0c5590ab62a4a5afc37106c12d76089813c96b70e543894b59807e20aa403c03f100d2d5e6ac860885c70b8c2eb4b5599f637aa5a9c6030a952d461f783e10a3915262a48730968b39bc1db4b3f81e2364a59ece6319f635a259dc6630e1e15b259ccbf519512cde0da80da8f6b00fc3da4b3384321492598c9130ab22442597c2190a3d2cb601f877a965307ec163827c945703ac5154b278436377a0b2c1ab02c92c960d58cbc964703ac5c24b2180d23aba58fc0eb1b551cf60d8873c960f119c71a4047808e2c1a3c9c60b0f251fae0d687ea951b153c5464b1d81ca37a258dc2c31d552c660728e10962f03bc69b4b1581da34d23a0c45f0e811cee01e873a894b115c252409b808a026a588c1b702992aee08c8aba961f0b3c7464b0d81f23ad2428c37310a11c7606f871c8f47161c3d144bb838212ea149c2c905250a961c582a496170b1c6584b099a7e2c16221849107c21282581caf70ff12bee298862095ef021c0448e6295e7082414647a595e61e842c387a495e7163c2c4886095e30e8c3fd4aed87261fea574ce5f0c112b9e2f78546952f13f42c3851e951f0564601484b81d21882423cd1700f5200e07c80aa8f170a04685476b88ee0b2c2bb85bc8c432f24310471b83de1c6a3b3c55b0aaa157c56a4763915a154c453475f8a9a156c2ac8a8e8e6b2a2474d8a828977048425d467783d20ae4116463189221302311c1c11cd117362838038894b0f642258432894707ec67743f9809a109428883f886ab0d541d643c3823235821a1c38f16a907c60f9824283270abc07885c71991043e2988a96807f00fc21185cd00de01b40c9803f0ebe183433b873515ce01bc03681930b9a00fc3af860d09de13a45908be9161a043c0678027008a03840c1841b163207c413f838f1c8a05bc320849b1616199465d8803096a2c720f8c06d032601bc0388b11007e14b4232862301a203040f88b0f03d22f7c6878b1505760f0c17f85cf164507c6036819300de01c4588803f0a5a1194311806304a22c5433e82ad1626129425180bd1a5a0c240f885e50ce618c40e983b106851d7e6158af08b9b01bc03681930b9a2f1c58f4193807e108c087803f0ebe1d8c0aa81928ec71db43b1875f8ebe00fc087812500e201b43c5876b02ae1d9c4258b29166214b42748847094e2cca425c07100da13bc59d852d09d6211c2538b608ecf00ac00d876707fd211626084488f17043c0aa876b807e00ac00d83ff171a1d9e3018b888ebf107c01f474f89ba13c23a2c4bd02e11cd6043808501120344067806d004e00a433b8ae915da09d41c7816e8cef030400d8eb48c670cf473b4623821e04943118b0100da00fc0378633162e10842778ba28c6701b4311810f02ae049458084ef0c65188e2e6806d0c4618ce5e78b4c8c4701b403785cd162e00fc3af84a709d22d3a2e6c423007d135e33b820a831306c4096c4a7028d00fe0c48073025a00fc21584ef192504b60878189007e13bc09642d7877e0eb2096c12d01a2033c039807105ae055c26b83bf09d610ac63d8c8d193e0ab407481b11bba346226bc2d700e601c42158c7b191a326415680e918490b5e039806f0b99064616a83b6825b04b41e4807309de0644142c42915f5064606880c10056006c5ee82ff0b1e0ffa096c12d079201cc06880cf018201bc01481e509de18341c7827504a210ac60a8c65176a320c0ab82850e9d04b6060801b1a4639cc65b8d26807f0624087807309ae313c0c88c45007e01cc2158b3d18b100fe039806f17fe042c0928be5007e2e7c06f82d704a230dc0968d7e85af01cc0bc8b95004e033c0b74191821e01cc26b8189019e009c311817905ae043c0c484d70322188e039806f17fe042c0928be500e2352461d45cd8856305226bc5cd0c46135c0c4810f00de01cc60a810b02b6039c6cc462389ae043c0678073004e05e40bd85cd02de30d22e6c42b031115c62fc86330951135e26b81a300de01cc0d384e9182d135e0c4810f02b6039c01f84d71b7219c226bc189021e056c07380cf00e6009c0e8817903220b5e0b78b94832305e45f6418980e601b4087806f16922c6c085818903222cbc0aa81a3028e196c33884d716b6)) (q (ReplayFast.packedGroup 6 0x34727d5c23f1f5316cc2818fa89db70d8c1b381c31db605327d4c6030a85188e2628623097d3e9e2d985409bcb00846f24fa58432163c28f4f1b88fa3c6a7cfc58b0ba5360e3058198983f360c6bf4b8f9f3e307c5c741178226045c2604e1986de38627d1c5a51c813e8604882cb1e492c360ca8b0d032d3e7e0c18b8e9f3b14b45ff4f9b8aee09da57dc46715f53e661338a130862285a7cbc0df00f93e562de847d0c35308e165827c97b311b420a46b1994a0e543584bcb9e32186a5c9cb93030205ec5ce4b939726060c6114b9996ee2f640be8bca971f2e640bd8b8e983f060460f4f93808201ea7c8c03d0131233e26488ce8a2b14542f94eef89fa161c7778db69f1f0e240cc4f8d9d6e09d2607c475181d3e2e23a88549f133adc6784d839b060b627c3c03d00f53e162fd85f913bd3e0e06180d709193e062358c829eff05bc7bec01f1ee13dee01a801f1ef3161c1ff4f77860e0df24a6c9410d8225327bac1c102dd3dce0e281508d0f07ac14086868caf2dbc5b4865716d93dc601a83fe9edf0ffc473c037006a0c5c1f148e591ce13244724f6782aa2dc27a8c151029e030c00f80808e1314ac55b86830e1215825ffce55080e25a600880171a1d0a3e229828e90bf162c42f49658b0e3d424b0c4690b45251626e84c0927b25ac4b4896b12c217e47b3893d12a215742ab896512ce162c27d8d37040e2ffc4a28f091e153db622b84849ed701841134f6792d63d9c7b5821d1a6e25a64b4855f12a13d9e7b389669ed725942ae89509ed3087427d83330c16147a7b3c55712a10fbe2f684c1098a0fbc6ae4f6588ea11027b0c3851ec13d8e21f84be9ec30db470c4f5f80c23b9a425c2ad10953d760da816e9b5f03c46d74d9180ca36427adc44b07f136d607f806d038e36d27acc091058e036a7abc45f07b610127aac10d0342059a101c27904ea080c2bd4f53877618326f0c1b11bc12cbe2c484fd165d3d4627e857c9e9f169c2ea4f4d9e7a1b0a7a5c5a70af938fe1698e3e9e9338a40ce4f478b1a33727a2c0e900f93d0e2fc8d029e83058479c4f3f8aee110a79ec6b31e713cee1818f1c9e730c141be4f37860a189a79ac07100de0dbc186860506cd3a160218e8500f93cce253801486830c1c1ca83409e6317cc24e83389e5f01cc038806f0c0e3bf42f7836a9c7b0b2c708ceb704f9042e0aa810a9a570e147084135871a04d2023c0e3008d084e2c7821296230444588422b80d208aa3a9c08b0ea533860338d2a873f06941cf426984d23382085c1a302152c8e213804300f500560ac8b23084233643928015000a38f25a2cb450d810b8617882e101b539ae1c58e6a9e5b180c2dd86189c7738ec30e4f2b8b16371c3574f2987161832793c4e309e13c960818d629e47078c78c4f218b16147a78fc3051e3b04a468047e18b5e1f8278dc2c51d4d3c661d383a501b53c5e1d28619058a1e6a78ac1e3079d3c4e02d805f0329152e2be8b0b0a953c46047809309893c3e1b2824706d53c362f485eb02453c2e303823f18c93c2627f83fb0a391bd61c481e10de93c1e1338dea997b0ff465e4f05846e0c4c1024f038992216a780c53b0be53bfe1c481e103393bf630385469df71ed45ac803f0dda1f3a77cc0ff04c130461fe8c109def124424a8d0484271404109851e8b5b16942d6827c98bf06d46824bb9862a341257fc1b9032904be1c6819d033204bc62f428984ce0a2257ecafd16562ee457f470b8e1615a277ac2810765318e1fd84930941317e0478038974b2e94631828318bd3b9e0498ee69de717a46324eab82da3aaa778c2bf04f13bbe15f82c50af93bb6751857c963b0afc13a404980922c72775c1f504f53ba60df8d049dcf0f8401c4bdd87c22f74220410b8216051a772c2c904f90fb61f684409b830d9c6e083628c5718ac18c4af9894e2be2771c49902da3b846ae84c49dc312fc260844302da335a76fc16b09813b763038c5d0be53b6e1b38ed9823a17ca76bc41f08562d2276ac51f0bde13fc2808339025e00e2644c30f062200e2608c38d07f6304262ec313062a00e262ac06918b9304609c8ed2969f31dc5a78c8918221c8c62a4ed38f060ce418780389da304e419d4ecd862e17ca75ec115022e17ca75ac31506c52c960f78b249d6702840cc4eaf8ffa036c05087c29d5712642604e9b892e110a4ecca3d13b2050c44d4e8d94ce132453e4e819d0213244aa8c0913c13a064a88c0913b939be4cc84c91329399e2a78559138d26de26489b69cc703e47144e5f917a132445b4e4992f608244e44e45959a13245574e3f840e096271ac9cf0ab6268a2b3c4f70acd389e130805304b5387e2a88ae09c230dcc37a4e0b8b2220d26fdcde7066537a6270861c9b43212430b4d5987262f522e6c5050b991c162838d588e071c1474c431f8e0633cc18f8319024a178c6d084a09bcf083c10d803895d310b45744ddf86e60cd26ebc4c9154d37266b884829b8f16a43de85d51bfe174a6dcc42d1cb11bbe18d86ef09552eee1818bba9837082460d4db1860618043314dab82c2065a6d0c3f30a25366627b8568854301cc1504d6b87c60ffa6b3c3eb082d35962c8860c844b180c30c4135826a089419c4d619a46016c0cd4d5d88ea110a6acc2390a8d32360fa8c8c9a93081c6a0c4fb0a4134de2c58c049a6b) (ReplayFast.packedGroup 6 0xacc1174d159a2a01f27c9c10516f6402c06e80fd15ca04145bd810116ce401c5b58089018e03147c98b77201a090c69282b516e60d5c1ae8d669f2704045b380fd15ca05640d1808900ca04145bd80dd084200542538f9316fa18d46ab87151fd60adc8028b72a01b00dc0638416a017115c22c900996f2396c5bb5007811205640d182b31a4a300c22d845d16e62df4802c61516fd400e0ac8fdc9b7b0aac1408dbd183d40062538fdc9fff1b3c75f8caf031e2ddc29384230811332622d8cc89ffb38345b84ffb96e2091c5b44ff98ac609f27fbc3c316d13fd603680fd01b53fce2108ff189d22dea7f7c17902dd3fb60d282af0e293fae04482b51a793a0e05980b908b2115c22d845d16ee2de45be8b7f0126396c78d8b9316dd368e15682b316de368c5b643e387c63a0a7f4cb7106a22d8a7f3c19f034606845b18b651fcb04640a6414b83d20ab422c80f108fa11dc5be8b790116052c5b381a70a5a2c4a0a5c08b08b201ac7818fe50dae34ec6898d3d045a06c40d6833d16c6052c5b24fe587b614b42034857836206b442b8b62890f17142434fe381f63a4c5728f031fc301047ed4fdf808238127eec15316c530666688c1899ef119467b8b7c9fb703ac03e4fd996de3db612b8b709e9b03c42e384869e07108420c8ae519462dd2772c28105b53b261a88b70982f14a45ba8511083639f460b85608dbf0f6c3a086df1a7639f420d842316ea19445724ec3836a2d9a75fc34d16e1391e03486551a1e1b8c00b8436986302246184e1d96da39dc5b24db5802e043a6cdc0f10576108457d4d559f022dd267bc45f08b22de45bd80931b692fae0f381ef1dca2db25ebc5c30a560ab45dd8089001e2db4671822f059209fc34182790d7e158c2ce4bbb855a01a46878d0703ce07bc13f8cf116d91ee629587730f710fbe23980730b8614ac1568e8b16da30b434186bf0b3a158c5e443c384aa2dc20a8cb7b09462ddc66383c302a22dca1e1c1b303562df425e8b6482a32dec2518b7707ce01cc0cf801d07862d940d481ad16c62df425c8e5b029a054400f8edd0a060fba1e1c4bd16fa06c45b183c316e12eae5bd8527055a1dcc3258459173733545bb47738006003c3b94b938a4e06ec23c80730a7a2dac156801d0b76391c06d8b7b01f62b942158b07171f33545bc4b078116115c32544a38a52107c2e280f108b2128c2038d3b160d128e2e280f1083e11642518b078dd2121a251c0170012171415880f1171e0b6c13f8529083e11646ab8d5b00fa08bc5728b6b04922da41408b6d0946158c58386db0dca121a5c7c5290562171422c86950db6168254dcb6f056203c42108afb16d62a6c5c5c24716e12a6e5b784210b8a11640788b69008222e603e863f0dd6121a436c19f02a1215e73d8b6490a7043c5bb484f803a17042e18b7b16de0b0c3954843871e02840ce483989962a6a14fc58d05de0a7a41bcd27032920ce0f882629063039c6aa482f973620bc5c78bd2905f0ec45c78bea902b2fe45a343e987d21282406c0eb10da1fca405c8b9099222c23ffc4e11c391fde06f8ec28fe7112c7b647b98576192a3dbc1a91b35167e15b859e8f3f3f2c2f9478997262f5a028c0ff00a11e164ee84cd11c51dde1088a968ea313dc315c5fb177510be7a683b2876f08fc13042f384ce04be16a86b0803b0edc217801c806332a467b8ca4804b099c049808d0122023c04b8bab171610c40b187fe803b00940468031003a00bc3a482f30c5604bc3a8442f885e1cca3b2c7650ef91dc62648814885f10bc1db8f030aae15743b881250e921ddc26487f71e86210a3bbc7f31e8620ba3b8c08d0062023c0ca87650f121e1427d8d37040e1bb47858776885f3c0c217855f0e671d2440a84c9103510be3a48857099220e21dbc3b70e923c0c21788570abe206a217c3b71e06132441c855f10290ede3a481c91e061d8421782d31d7e0edc3628733106118ae3dc84c90f6d10be06480bf0ec207944058fd9003a00bc2178227071e3b22217c76110163f643a481c90122023414e80930f3e18ac26488330f6e0824217462b9e0620343dc884f0fee153c104830510a61dc4315480b8ec21d24781880b0e6220c641884c9195a20ba418ccad1085202e06480bf03ca162c306838f1f8a3f643a481c91e061a84359880b0992203442185f916ae0b4c27785da90173c0c049808d0122202c3f9893d106220bc3db883704ce17e47d88d6916ae12cc1438baa9fb3032405f876103ca3f5e1c681390ea93c0e42087491e053f562f585ef0a813f4e13386b09d9302340488ec89b1318040a18d888bff123c2ff428588460a125ccc26710092e565ca8b988f3f24f4264879e9fa3126c2f94fcf819603243b083ac95cf17ac573451196d214445ba4ba58f1e1334420442f885e12cc5d24fcd806200741ff408386e2020a7d3c6030a063e9a7e5c037006a0c5a2d6c23f05de163412e804f053a176c2ea80ff0b5a00840404fc987120a8a7e3c3850f053dd62628f75097d3f1604880931be50a7e1c58215053d3f0e07d80529ccf399c4de855313813f060f482309f7f11ac2464fbd89ea17fa7ddc0eb16453ee60fa8f5e9f6f11345154fb58b6217527d9cf1b0ba53ec61828faf84ce0e027d6c5890a0615f2609c37318252f961ca8ca5076609945f24eb59d6a)))) (q (q (ReplayFast.packedGroup 6 0x1e45ba8b69000e330c2938d0f16260acc5b784d19d462db2234c08b01d22dac034819f0c6a18ec6ab86590cca3ac43398b2105660ab45b981b9038606fc60f8b6716c62d9474484b502d21ac40ea43998166051c5be846516ee11845c7414781d22dac0cf81c5038e06ec5b1814716e5064e05d80e916d614b4232823316fa07140e38b63067e2dca0a3ca8f16cd03a60cf814703262d9c0a581b5037606e45728b6516fa2dcc15b808716fe2dc4125824716de2da407482af00820e642158ba88327346c0a3819f02b20adc0738b6316fe2dc40e181bd038a091c1258b7316ca2df45b48b6f055e021c020819307332dec1cc8b77084611946c843998a7a2f620c9c0650856116c0c94147a026051c1a8c0ed01d206265b3814b15c9051e80b819f01aa2dc4127824715ca2da40328ec30f7218f45be869d028e2dcc1578eb116f206245b181b716ce0ec43c58d0b1bee2db413f8b7f03f63e6a0c4cb71049e051c5b982af15ca3b0c31e869d0f722df46ab806506a2091c5b490170cca1964234865f16fe2d9c0da83991d120b640c4828116ee32bc5b64147a02e19641a8819f038606fc0968b631d122ddc234814716fe30645874399833e06dc0da81b91a422d8c5b28e8916e60e641ca8147010e05a42688d3c825b067c0e181bf038e2d8c744812d16f9405e31a8ec31a3537de1588df69d87404c06b80e91c8601fc5ba84231d1739445bb435197162da41a890129a4306dc0da8b631a422d921a8c09115ca010419e80e900f218d432c8c1f16e20d445b18d8d0cbe3b0c5b24c1f8372070c0df8b67183e2d8a70acebf16e52ea622d8d908f7307140e381bb16c6197c5b342b7a02a0ada1f4ce5107d2103a15bc19f056e2dac15d852b0f722d8c0ac8b67036a06e45b28b73010e0cfc69680eb1fcd1ee615d819f036e2d9c0738e150f710ade0328075033e11a415b8ba916c62dcc0de81b716ca2d9c04380e70e2a2dc434a8e8aa02b119c2318b8f16ed3856211842908562ddc5ba8e1516f51e5e253840888d311a40dc8b670f2e056468dc09115c911a60488ae508d2021c5b281b516ce056432f446995ca2dcc15e819f1a3605645b88b670496091c0dd8b6f16d22df407485c3008211a43f18d910dfa108c214842b0b422ddc5ba8b7b0a4e330a68dcae516e60af432f8b67036a06ec5b28b7d08d240540208b69048a346c0748b6ea02b06ec5be8469057a019c0cf872101d2404e8078b6e8f2f02440e38b7d08d206fc5b28087033e035c57280e7056e1e5a32fd00f0cbd307e1b48b648cbf404c5bf8ae516e6067c06a8b6f055e09dc19e865e84ef2b945b983b1055e039c5c58b690082307c13f828116da07ec657818f04ee2ddc29385771c0a2de2809cae501ce2dcc8078b6f0b862c5434c8b8b1aae40466bf8b68a01f092c5b8465f81ce0ec432f83a09d17092c5b783b11bef170c16e4d1b810e067c68d8d7a9753067c06b81b9038606fc0e38b6716c62d945be80e702b2021c3cbcaf917522dda15bc0d7018603540678ae501620adc15e82b116da2dcc5b781fb0f2e070c0df81c716ce2d8c5b28e8916fa05641228b69008201e46c68635067a1964121818916ee14dc7288b750a42144421488a49753021c6bd80431ca22dd21f7c073003a036c74582a9059a0b0c5b68b6b16de07bc5d4822f0d061afc6fb856507de2de2803c2bb08aa168260cc1fb16da07cc5b4802f0052401c29e856118322dda803c03710ce40345bb4f93856e2dfc1558b6f0ac23e4a7d0c423017602c41548071003a0f6c7d08527031e090c0f88b6d00662da4155804116de01f431a86cf080a3f0c5b184a71f2633445be4fc38386054a7d0c0b11c0a346e0208ffa982f0abc15e8b6f16fe04142388da48e1313340e846d58202346a126cb7507ae305a118c24d09462dba0a5c0130123093c5b840138e12004c0a58b76802713ac5be8ca316ea1c245b5801d01f601b4296841b07ae119420386d71a76344c3748c2d16da0b2c0098b63036e346c792847716f62de47b68b6f01e2171c3f9401396d614b46518b7508360f5c2758b7d08ca101c36b8d13185a2db436a8cd90e12004c19f8b7116e6095412b81b916d202445b740138462004c6f0469783de0acc5ba8b690a2201341408ee50d2e082a384cca316fe3e845ba8b6b1f861c242128fe789de2dea7d0c5c31fb11c265b485110e1137362148c83882e0f7c5ba414b999e008c63040918596024407d806d1f422dec0a580da97530074296852b16ee37345bf4b3f86f205a211ac1af00ce0cfc59f8d3d1aa6356c0098234967f00340078ba88fcf08d432e87e6963f171459f470796c60d6c5b94561811214f45bb806b01ba031c06180c5017e158457280ff01f63fd45bd8b6716de11642e382ab05023f9c683456183d6081c29e8b770a4e03740638041084601f470286350c6e2de46af85610cea2dbc1408e7f0416158c64185108ac304145bd856108b211745bb853d16fd15860808b67020a2dec06e80c30082149c044856116ee2c7c38382b5056e2dcc5bf85350a76401c5b1900d894e402e30a8b7ca00f0d6c0a98ed982363b62383c0651a4a1c545b181a1034a2d945b9835b1cf515860828b7b018e01042158fdb0a4e081c31a863d1a3e1c1c8038b6b0a7a2dfc21585c10ac23944288500783d6) (q (ReplayFast.packedGroup 6 0xcc0098b7f0a22037407580db16f611b4237846b16ee2df45bc8531096a14dc38c86e112c21d04312c56304fa2db229bc0eb16f611bc5be846b16f212d405986fb09a914465bf853702322d9404380b1035606ec5b580690ac2194c37e862516fa14ac05889610ac61442312c561006a37e45bb8f7303762dac298811916ca021c05881ab15e915862338463201114de30185368a2304645b281ab03762dac03480b10066144229bc52716fe04645b281ab03762dac034811d023602c401985f30a06144613e8b6d03de0de4288826f0aca2de46188535806a11542214511810e02c408486891a8e19ac326816908ce118c2578b7719d62de20ddcec903750bee233823115ca108429486248377047408d8033048606ec5bb82f18a6e14fc2f941bb823a046c019824305662dfc293811916ca02c420081bb01222b9428882f1035a2df423a846f16f22dec17d8a9a8a23119c01980eb16f611ac2378b7916fa0f6c25a8423080e1b7c3688b6d0dba0d7e7fc843685e30acc0488ae516fe119c29380871b1506ee08e811b0066090c1598b7f004e00b400980db03762b9411880ff16f506ee01680270026036c06e811d023600cc12182b316fe119c293811916ca021c0588d8b005a009c00980db035a06845be8b671d263a9c54d40b1855206ec1788b7f006602c41af85b304850fe65bd8e9301fe2d9c5728159084601fa1afc0b1201e2dbc1578e1485f72ddc12182450a4e30d45b48fdf15c90bc617880b0837702c40dd8b7f05e30ac4809414986be05220ddc0b10552042401982f108e211ec23e847716f62ddc5be8b7905f6090c19e841f03762d8c2538de106bf336c7ab41bb806602c415482fb048604741af835b16e638f40dd42fb8b720bc605882a9004e00b4019801301b609f45b682ab16de0bc42b08ffa85e30bec2de42b38a6a3c02058cb6b055a2dbc009802d055214447fa8ae505722dcc0138b1b16ce036c2348b7b05662db415d8b7f017602c401a803304fa33c417883ad062a18541fc85b316fa04744338b631e662dda288cb6b05762dfc1598b6d055200cc2da827c88d30aec5bf801308e2368a1fcc6110aea17ca1eac6170bce15ea1ccc1b310da0d3c5b9434b834e332215ac52b057608bc34186bf200d00be01980131fba149c017823916d500be15a80eb03ce00bc014801305760d2c044808b16da2de415f81f508e62da47fa80db15ca04045b3822f02b2347c31a8d7e86970aec22e80eb03ce343a15ac02f005206c40d181af16fa2d9c5b98479163508d615d84a70a621f9a105c45d08ce118c5bd8b7716f2024c39541c596ce068c19e80dd017e2dbc009807502b2041c5b8834d16e6305c1d883a10d76355c123901083770ad45b641b7835e019c0758635001a1c5415c82af20262daa0cfc5270a7a1c7c5bb4193808205fe1228b6881d30ab40a58b6701da11ec0d1806901d2149c20b8e5b1bea0f541ef8b7916fa2dd47588e970d960fe2074c2ad01da07a4117867b1a261b340748b7d08b61f8c096c08b171d03a623d8cd51c5a103c5bc8b7507aa3d6a026c2c51ac5005604482811a0d004e0748013009a10ac5bd4013809a2dec009845716f200545cd4013802603a6572801516ee035c061840f00460202009c01316ce01345bd80eb01d22dac0968087000600345b281bd037e2d8c5b98159108e38c2096c01316ce01345bd80eb025a03a45b5819f0c960ae45b981c3037e11a45b18b6500fe18ec0bf87b683131bac2414013809a2dec075812d01d22dac0cf8013036a06e45728b6516e6021c15c864a81d703ac0778188825b149c00a8b7701ae105200ac04d16f600545b181b716ce03bc22c81bd16ca021c0cf80e916d601a40e18b73057207145be812d15ca108405e86fb01ae135425784b516f2364442a804316e904b60748b6b00d201345bd801516c606dc5b380ef08b206f45b28087033e070c5b982b91a7a356c0c9833d1ea100560268b7b08b203a45b58069033e04b45b380ef002a129c5be81c703822dcc5b28e8905720cfc0438d3d19c2356c0ac8ae5032703a45b580c300a60d2a00ac04d16f604b45b380ef08b203a45b58069033e06ec5b981bf16ca021c10580151a7a34ec20f8408802b03a45b582ad16de01345bd812d16ce116407780150325082e074852d16d506ee0268b7b025a2d9c22c80ef01d22dac15c852d046904b60268b7b08b203a45b58013036a06ec0dc8ae516ca2df45b980eb094e1cfa026c04d16de04b40c9cf6d15c901367c1812d15ca052c5b380ed01d22dac1568069033e030c2df83c316d201340f486510102144469a80231042229410586990d2a356c38a822f0326149c65f8b7684172d9c07680e916d60ab458a82dd16e607340df8195121501362df812d15ca194428880e916d62da40f4812d15ca052c5b380ed055a030c5ba8697009a106c5b68b77010200840118cbf0a4e08bc33d8d5b0cea1a641058b1504fe33c45b9434b8cee2da2096c12d056f039c0a3c4ef16cd04b61cc80e916d6067c0a38b770a5a108c5ff82b916e611a40968d1700fd051e0748b6b0732067c66a8b790116051c15b8b7f08d22dcc32f8b6318c200d41a58b708cbf0ae419f8d2d0a4e35f2234c1b903862d9c0ac8b62828f33545bc808b01d22dac0a38b7d0732067c2348d791afe) (ReplayFast.packedGroup 6 0xade7a28007045909f61f78b7e84df1dcc69642498cba1c6a0b2d00f16d505463348d5b03de040e19f822c815f00d40a88b7f049219d4081815116fe0b3c5b580af05962db40f780b10a5a08ba057c10302a22dfc1678b6b00d204645b282d116e60b2c5b6837903de0b145b78351015e036404380b1021200d433d8d5b1a8e199c69e826f02d2117c2b181648493040c0a88b7f059e2dac1658b6d03de0b145b7835105a22dcc06c811916ca047408d80b10a4e14cc5bb86770cda08ba0a8c10302a22dbc15f82c116da2dac124867b04fa149c616427d849219ec081815116de0b045b582bf16da07bc429810301b21042124c11916ca040c0a88b6f05862dcc15f8b6d06f20b045b581ef015e03640588109006a351c333826f02d2158c2b28165895e11245bc415182ca2ddc0a88b6b0206036401a823d082d05960a88b6b04922b94032811916ca040c1668b73058e2db41a880af018a021c05881090026119c32981650d3a05e413e83af076207945b3427d86a237da124c11916ca040c0a88b6b059a2dcc1638b6d06f22dcc0a58b6707620d44343824916d106ee1a8853117be3fda0a8c03502a211742338b7b19722dda0a8c351015e04645b280870162040c06c80350026103c5bb85311c2634b2057c10301b2031408c8b650162009c01680af017206b40d081ab16fa2d9c5b98cd102960b345bf8ae516d605445bb8ff315f5054600983ee8207009c0168013056e036c13e8b7f06be2de42038b6702061b545b78151005a009c00982b701b6101c5b38e9304fa2dfc36a8b6f0b8a117406e851116e606ec5b5811916ca021c16e8bba880f0d7c5bc827d16fe06ec20385611f5214d2203c11916ca068416e827d16fe00b40138013056e036c06e81bb16d601a404380b10066101a16ec2dd16ee0d7c1eccb790a4e396a16ec27d16fe00b40138013056e036c06e851116e606ec5b5811916ca02c4298846707b22d9c0d082dc86bf09f45bf802d004e004c15b80db01ba06ec5b5806902322d9404380b10066118c1af8b770a620f645b381a1080f194c61886fd16da3fe42d143d981ba052c7498f0315f62b921afc27d16fe118c00982b70a222dcc0dd8b6b023a046c0588035082e149c30185f30a06213c2d087171ab62fac11742dd810e34b419e8dd884fb00b40138013056e036c06e851116e606ec5b5806902322d94043811d023602c401a80330c2218542f98b7d035a0d7c5bc84611d6212d432986550d2a344c37183d904fa2db46188da70a4e0cf42de83ad0b7e0ebc17482dd16dd0f662b185030d2d0d7e2b98844856f06ec5b582b706be2db40f7845502322d9404380b107b22ddc23c847b16fa2dfc0d6852b1a1d0f661ec8b7b03762dac15b835f16da1154034811916ca021c0588109080e2dfc23e847716fa2de40d684b507b602f432a866b0dc6059c2668432880f07bc22a811916ca02c400f810f0a621a0c61886d9035a101c5be83db08ea2de21ecc2b706be2db422a80c70a222dcc0dd8b6b02322d94058802d08da1a142378b7716fe2df429881ad18610ade0dd8119023a03ac29b8b7b08de11ac26383d9056e2b921eccb6501d62dec2358b7908de2df425a846d16fe052c0ca854502962d9c5b580eb16f611b45bb85311246072c45d435f8a222dcc1af8b71069e21b21afc45503762dac034811916ca021c058801f0ca634f432a8d131a761b8c1af8b7f07b211cc2358b7716f614c46da8407818e1c7c0408ae487b304645b28087016211540dd8b6b00d21954371835f006609f45bc8b7f08aa021c05880690caa1b8c69e8d3b0ca61bf42b187a307b212d45be847908de2ddc5bd853107b61674203848108690f6622a8035003e10dc1ec83ff16e90d7e22a803308f611f423b8b7716fa2de425a83db06bd14460dd8b6b00d204645b280870162042401981ab0a2214dc325866b0aea115423d847d08ee19545bb8b7d16f21b8c25a87eb07b60de431284368aeb192c33585110a6e04645b281ab03762dac043811d023602c4019865f0a4e14cc5bb867716da09f42ba85630aee2df45bc8465096a391a33bc1ab0162042401a81ef06f230c4616816908be19ec2578b791a8e11242b1826e8aeb09f42ba86648cbf192c33585110a6e04645b281ab03762dac08e811b021200d4019865f0d1219dc5bc867f04fa334c5b684af167d19de01a85110d1214dc08c8b65035606ec5b5811b023a197c325866b021200cc33b827d16da0de425981688cef01a42b1860f0be615d433b46898a2214dc08c8b65010e02c40d581bb16d601a401a811b023a197c32a86e30c9619ac084803316fa1a245bc84b50fd60de45b6827d0ac61a5e21b83db0ce91a265b288450cff01a42b185770cef2c945b6465f8cbe2df4232867590ce2dda32fc86716ee197c22f8b788cbf19d42d38d5c8c97144429b811916ca06ac0dd8b6b00d2021c08e811b016202f4325845908ae2ddc5bc85331cb5192e01a811b023a144408c8b650356021c05881bb16d601a429b80bd005a009c009845501b6197c5be869b0cfe00cc5bd8e931b6e2d9c5b783b105ba16fc3258b7708be2de433a8527185a30745b646758b7a15cc332c60f0be5197e2328b770c9714cc4334537804e00b400980dd01d6036c2388b7a8a2304645b281ab03762dac0588027005a))) (q (q (ReplayFast.packedGroup 6 0x19c67086551af60cf436c80090486149c38f425783763fc45be4249804e00b400980dd01d6036c2378b7a837705445b284cf0492095c19e803303762dac16682430242047c15987b084af06ec5b58249059a02bc5b181b105ba2ddc253815116ca048408f80b1021200cc6f086610db2095c6a98089011600445b68b790816149c59482430af20d742f9425785ba2ddc29b82be849306ec5b582dd16ee009c016801304ae092406e80eb06a22dec5b7804d05820afe5bf8529062909265b9824905ba2ddc08480af16c6095c6f086610db2196c0dd8b6b0362129c0a88b65023e019c05880331aa63fac0088b6d08160b1c29382430c0a0d92124c25705ba2ddc08480af16c6378433086d903762dac0d884a70162092c1248b6f080a0d440088d5284af06ec5b580af16c606c416e8b77094e02c419e900f16de2dc41a8824f048e09245728b69008201f431f835f1b221b642938bf68493093c2118ae4837706ec5b782dd16ee095c5bf8531049202bc5b18013073e0c5419e856084930b745bb80af16c6042415f82c316da2dcc19f82491bc10e7e16e8b7704ae2dfc29880af16c606c425380b102d1095e0dd8b6f015e2d8c0d882dd16ee129c058810900260b1429b83791aa6095c19e833f16ce3a745b94379806602240458b6d183a2de212bc1bb16de0b1429b80af16c606c416e8b77094e02c408486d302b23d9c12b8ae4837702bc5b181b105ba2ddc25381bb15ca052c33e8b6685f714c40b441bb86a202bc5b181b105ba2ddc25380b1006605a42988b7f037602240458b6d16f208d61658c1c837702bc5b180b103622dc416e8b77094e042400986d31aa6056419e833f080e2d9a0b4ce5512d2102a0a8c15103762dfc17d8b6b015e2d8c0d4808705ba2ddc0588109004e00b400982c50a6e05a406d8ff5020204145728b6716f6056422c8af919c2131c5be416983762dfc0578b630352021c16e8b7700ce02c422a847708fa11c432a8b7916fa2dec36c816882a306ec5bf80af16c606a404382dd16ee019c0588b6f06a208d432a86d902a211dc23e847116f22df45bd816987b6129c20f840482a32dbc1a880af16c606a4058808700ce08d432a86ff05f62dac0b48b71067e2dcc19e815103762dfc30a8b7d05ba2ddc0578b63094e06ec5bf81a9006a004c26c84af096a2de4224856f075a0ee43064235815e2d8c17d8b6b02d20cfc5b981bb16fe0b742d18b7682d32dbc0a882fb16d60b745bb80af16c6009c016801302d22dcc11a845508b233dc06d8e9315ca1c8c5b3423596de05a45b9835103762dfc0578b630352021c16e8b77016204248068d5282d305441a882fb16d602bc5b181a9010e0b745bb8067016205a4329873f0d02129c5be84eb07420ec45b3416985ba2ddc0578b63004e00b4009845508b2036c5bd80ff1d262b945e68b6682a30d440dd8b7f05f62dac0578b6303520b745bb80b1021200d406c82d105962dcc5b6833f06f205441cf816908be12bc5bc85b7089106ee17d8b6b015e2d8c0d482dd16ee02c42988467037608d45b783510a6a0cfc2888b72846b06ec16e8b7705f62dac0578b63057e0b0c5b68b7303de0cfc11a853516fa0fe60758ff083770b745bb82fb16d614c40578b6300260fe40dd8351062a2dbc2b0c33f1ffa2dca0ddc2dd16ee119c17d8b6b0a6202bc5b181a9010e019c05886530caa344c36c85350ac22dbc0dd810f15ca005c003840b02861c822b0c0af16c60bec5b58b7105ba2ddc23381a90162021c03386531a2614c41288ab716d114d616e8b7708ce02bc5b181a90162021c17d8b6b0a6234b21fcc2dd16ee119c17d8b6b0a6202bc5b181a9010e02c419e8d2d062b0b745bb80af16c60424013802d0026037407580db16f611bc2358b7d0e7a2de217dc2dd16ee02bc5b18109004e00b4019801305f60c5406e80eb06a22dec5b782c11b4a01346db824308d62dfc5be833d16f214a439e431585f60fe40578b630352021c16e8b7701620c545bf8b71049e2b942948d8a862b021c0578b63035202c4033816105f60fe405e8cd90ca61a0478682dd16ee042401982cf04860cf418a8de116fa18542758b7306ca2d9c1d0824b07622dba1fcc2dd16ee02bc5b18027005a00cc009845508ce119422c8b7f16fa2dec1678f251b6e090c06d80ff038a2b9217dc161015e0b7429a82fb16f605842b082cd0aee02bc5b181a9010e0b745bb80670162009c016801308e2036c1fc86350e2a168e232900a85f705842b082cd0aee149c0578b630352021c16e8b7700ce02c422c82fb0caa2dfc36c841f0b3b1e5c805457785ba02bc29b8534873f0b745bb80af16c6021c0d481090162354c2538b7d00ce0de41cf857589d62d9a2b0c16105ba2ddc0578b63004e00b40098535059e14dc2b0845508b2036c5bd8e9307f2041407f8b670c6a2dbc572865906d2056419e82768ac302bc16e81610a6a0b3c29b8527015e2d8c0d4808705ba2ddc0588b71049e362c57245359e1a3f542a085ed0245144616182c916de2db41a88c30812302445b54407880e2dca263c33f086f18545b944178b8a4012208c043101a1f545bc4407877e37121afc0b1031e2db40448d9085bb00d42098dfd08f22df40578b6308aa06c42368b7b01d602c42398b790116019c32986fd08f62dfc29385c10b41) (ReplayFast.packedGroup 6 0x14f423c847316fe2df45bc823f0472054c0a5827683df149c22a806915ca10ac00b84a316fe11dc5bc8d971a761ba47a641bb85563b920b2c399029706c45b14017802e2dba075c4211fb500be8018b66802f059400b801d002614ac2968b7f16ee0b14150401780d22b94017806f00e201cc5b181bb16d62ddc21180eb02961f7c19f8b7316e209445b481e9008201f431a86cf1a3e005c1178b7f017616720a5c02f00d22b940398b77084601c45b581bb067a052c5b4825116e103ae0348ae5005e01cc5bb842300e22dac03781bb15ce03ac19e860706ce09445b4814b9f82010468a40eb96e200bc07580d100263832075c06915ca01c45b5807316ee01bc0dd8b630012004c5b98f2f057206bc1af8c0308b2400c0a38b7a805f052c5bf801d00d22b940098269005e2dac2a282bb03de34bc06d8b6d04620b0c0448c2d16e6356c07581c516c606bc19f901504dd03ae0348ae508522dd4716901516422df2017c26902962dfc00e806915ca004c6d2802f16ee09145b481bb056900be22a82c1003a0024009872b081a2dec075803b19ae090401740eb80d22b94160801d00261cac5bd842b0b8203ac45c426984d2059215ac06915ca108c02084550012004c702807d16f218d423a86cf16fa10243cb8fe9200109a60a58b7f00d22b9400982bb03de34bc5b68231185a347c31a826916ee119c1af426980d22b946e6806915ca01f40218c8283df0aec00e806915ca004c06c845504d20d7c5bb872b16f6170415a81ef16da3a8c0f48b6886bf108c310426980d208c20a5c01d00d22b94009804d058a2dec06d80eb08f611dc5bb8b791b2e1b5c6898e0500822da41228b6b185a1342096c3df07ce2dd45bc84250fe502461588d3c80d33f641e1826916fe0074036806916f603fc009812d08da036c5b480910b860aa41a8814b16ce14ac0f4822f19c6356c140869916da2c541648b7284d30074036806916f603fc009812d08da036c1a882d302962d9c00482cf05960b445b58b6d16e60ec41e18b690cae1a1c134824d867a0cfc7ee412d80d22dec07f801d02962d9c036801316ee04b41268b7f08e2036c16782cb05a22dac5b68b73185a356c34c878b1fed09365bb806916f6170c1e18651049904b607f801d00da004c296852916d62dfc1678d6280d30244004801300d203a60a68b6280d30ab41a8814b16ce068c0348b7708b2107c7ce406982962d9c0d182ad00d2171c1a8812d06be194c34e8b1516e62dc45eb825516fe03a45b4435f88ae2e3a1aec4590832374200acb7f08fa2df403580eb08aa07cc0fd8b6916da0aac1ae85c700290d7615f885685bb2dbc2e3835108f611cc5bf8b7905ba07cc0fd8b691d222db216ec47316f211e45be847b16fe0d440048243057e346c13bc42b04ed0afe0d881b30e0d09de032808b0562115458f8d911d2e00ec1ef8cd6821f38b42158b751cb6010c5bc900f16de171c40640179a3e1b3c08780171cf9095e23f82ad06a2149c5838bab16f1093e27e852284933ab45b2423183762b920e2c009002605320ddc0e716ce03ac7f34169802601c47ac8b6d0c6a1b6c00e80db1b4a0b3c5b78b7f0b86118c2cf4109834e3ac2026c105009902ce5b38ae502b2042421b80b3017201c40a8cc0316d5042600e801302120b146db410996ce2b945b780af08aa004c06d810916d618540e28ae5015e056413b4109979a10da057c2cf05a22dac5e68b72801300d416e8b7702a22d94004845508ca117c0578b7c816314b40b440af857e2de2004c1bb16fa0fe40578b6303762df41af800916d60b745bb810916e602c416182c905a22dbc5b68b7f011207bc65840b181620de41188b7e816300245b58249067a04245b982dd16ee14b40048b6b02a22d940578b6300ce02c40198c311a1e2db40f48cf11cee2da4751827f075e34245b7424982122dcc0dd8b7d04924012084c2dd16ee02bc5b1800916d60cfc084824916fe0de429680b1001234b45b5424980122dac16e8b77016214c4696823185ba2ddc0048b6b0a62164c0dd8b7d02a22d9401a808901160a2c5b68b7908ea12f4224857916a504260048b6b03762df40a88b6505ba2ddc01a80d9021202240458b6d16f20b2c25e844916fe15e42988b53051504260048b6b015e2d8c03380b11a7a356c0848b7f0596369c5b6410985ba2ddc05885310465002600482c716da022405882c116de0d440578b6300ce0b345b981af0e2a19bc32986811a7a196c084823116ce0ec412486d30e4a3d9c1278ae4849306bc0ea8143074108c60dd812189d62df2004c1bb16fa05445b28121023e02bc5b180b1021200cc124800904622dfc159837904860cf46a981af086d08c612b823115ca0b745bb900f1535002612b81bb16fa02bc5b1800906ba2dfc1188ae502b215d21aec0af16c600240a0825708fe06ec5be824902a22d94090811f05ba2ddc03380b1004e00b4019801305660de423e82430e2a036c31a86150c0a3c3c1b28b690496093c7f181068013095c0dd8b7d049205445b28121023e02bc5b180b1021200cc0048ae502962d9c0d1823116fe0acc1bc8243067a3382118c2dd04622dda004c2dd16ee02bc5b1825703762df412480b1021200cc1ae800906bf068c2ba435d83762df40a88b65006a022c5bc831588ea0afe25e84408013)) (q (ReplayFast.packedGroup 6 0x2c603b8b6f038a2d8c00a80dd018e01a457280650e2a34f43908c550c6a356c003807f045e100c293841516ed02be0e28b63002a03740348ae50112021c05a8b6d16ca18cc68c4077802207145b1801501ba01a4572810116ce068c68c8b71067a0ef40178089010e3872017c1c516c600540808b67034604145bd80dd018e01a457280650e2a1c8431a804300fe2dd42108e8a802307145b1801501ba01a45728b73035e00445b7810116ce05640a890130023005406e806915ca01940e28b6316e606bc0088d3d1ab6196c38a866f0c6a02bc063802f16ea02c45b5833f180634b415b81410a4e01dc0758cc116ed02c605781c516c62dcc0d7806915ca019400a80dd00221c5431a802f16ea02c401d804116d2040e0f98015018a030405f806915ca0024121852700723b9c1ef8b791aea2dda058c0af038a2d8c5b981af00d22b94032801501ba004438a86350012004c390900316ce052c749402f80d22b94021802e802302bc5b981c516c6005406080090112022c001800f16da2de40088b6903ea3d7c5ba802f0c6a347c0818b8b16d500be00a80dd00d22b94004801302a601e4749802e80230b4c034820704ba00545b980af01622d9c749806915ca02245b68011000603740c785270b8e10ac03e86350d9e1b6c0cf85a116fd02c60348ae5010e2d9400181c516c6002400981591fde073a057c1c516c62dcc0d7801501ba03040348ae500120cf40578b6b01620224045800d16da2de40fd814716ea3d7c5b481211d262d9c0ac8148824300540068003067a07145b180c700d211fc8078107029618d432c8e5116ee3784090414b80d22b9400a80dd085601f20a4c1451a2e35fa0a3c0b1001a000c19e81c516c606bc00a80dd00d22b940a38b6f020a04045bd8b67084e056475c807a828f02c40438b6501122db4006833d038a2d8c00a806915ca002400981471d262d9c1d88fef1ae5051e00a80dd028e18f434e85c705b609fc585414780d2054c57240b1867a07145b181af002a03740348ae500ca1c5469e86350cde196c0a080b102a62dd20a0c1c516c606bc00a806915ca00240098b7b1d2604145b38b6f06d20ec45b28fef106102c60e28b63035e01a4572801501ba030405f800916e20d241a980b116d201042158d90816307cc1f140af838a2d8c5b981af002a03740348ae518060cf40e28b6316e606bc00a80dd018e01a4572815916ce3a4c0808b6f015e2dd47288b770842052c001800f1c363d12057c04302a6109c6c88635001e347c1164017802a0374058401582822ddc00a801708f205245be401782822ddc00a81c516c606bc5b980af002606a45b2808f00e606c45be8cd104f900560a38b7b015e05045bb8017002a2dac156806915ca0d440b28b750086109c6c8877301160f620b2c14116ee0f7c0a08b77081e051c5bd80af02822ddc00b801516d60d4423d847316fe2de42e2808b0826149c0b28bbb16e5054e02184271fb5051e057814116ee01cc00b801516d60ab40348ae506a20194009846d028e007406d82cb16da02240a98d3d1862355c2938e4319862dd20a9c14702822ddc039846d0026007406d82d102a505a60d18b6682cb02bc00b801516d60ab41a88009002609346964147828e2de45bf814116ee11b40578017002a2dac156806915ca0d4403280130b8614ac1f7875302a72dcc0d981a516fa13b45b3414782822e6a057c1c516c605045bb8073002e01a45728013202a2dfc0a98b7d08b611845bd8b791a6202bc0a34153a02a2dfc0e28b63017205045bb801706a201a47168b7502a62dec0598b931af9054e0348ae5017205045bb8017002a2dac22b842716f2095c72d41418012004c0a080b9029a054a09fc33d0012004c09f8fdc828301a4572801706a200545b582ad0a5a0d7a074c00900260504074415382a62dec00b801516d60ab40348ae506a22d8c0b4852703762dfc1af846502c906ee00b801516d62d8c0a98b7b055a0d4423382fb094e13a45be416996c6005c00a8b6b055a01a4572835100ca05a45bf853108ce0bec1458d0f1a5a1c540038143178105a65b1815316f6005c00a8b6b00d22b9429684230516212c69c816596fa13b40594153802e00545b582ad00d22b941a8842108b214b4310414b80ca1c5469e8d910c9e18d46ad800700fe050c1164015802e0b4c0348ae5002a0b3c5bf815316f6052c54d8b76829700541678b7f002e054c5bd82cd16e60b1c5b682a906a201a4572842b02ca08f45b48e5b02950596044806500820a040f5807d0c6a18f46af869d1cfe09ac0dd82d9072e165c38a4153802a0b1c5b682cf16fe005c1a8806915ca170c5c58b691a9a06ec2b185650d322de46ab8f811c862dd20a5c1f3002e01a45728015058e2db41678b7f01b2032c038800916f215940b48e4316ea018401c83df07ca2ddc2c184230a5208f4545401580e2004c00a8b7b1a622de40a9814b16ed054e00a8b7b00e2004c2368152829700545bd80710026052c5be846f02a7007406d414b802a2dec038801700d22b94009801d01b611c45bf8529056235d40a4c16516e10056038801705a601a45728013003a10ac06d814b05ba2ddc2518b7f002a11f423b824316fa2de419e82bf1fd2129c0a48f57000a1b6431f80ea829701a4572801706a2002400981ef16ee) (ReplayFast.packedGroup 6 0x155c4e242318b1626fc11687bd0a9e2712117c143170508b64d584dd136d08ae27184e105d218543f081e307a1088e2d98e410b06162458542218c0a3702105cc23053907ee7d985da83e730e46008159166907be1668242816b0e8c05a41eb82fe186a0f4c587049d073e22c8484838b36643c0870e83773bdc0ca41b7847e14ec15981ff062d06ce17b83d2835f04dc24f8c8a8353068c0e8419f89ea17f42f241938c0613842dc861682ff0f341e58f1b0c3105a61f5840e82cb0b347004153818a380a0a8c6030c35052e6e9861a829311ac220414788c23a3a02bc19900ae065a0a2c5691c960dea09fc38b04463b4a004c0090ece04fc2ae855715a504fe3b3813f15b5050626f8ede827f143c3b38e1e825b1ae429041218b4e1862087c4931e15041e1738fb48207148429285ef0c160ce2075c1cd02522d12059c0b30bf217dc55a85fb13ea31ec559855d14d903a61c7819681770acc1b340b98716085470c40b5870a0c347b0836d1ada0f2a059c5f90bee02cc2ee85a9156902ce2af85f914d902c601a8023027902be04984751d4902461c4878680ff163424640799b7e0c6203bc38d1ce901a62f58dde8083088409d83388077073416a8c471892159461f402f8b1e0864602401785a23aa200ac0ed0121004e1c483ce801f06fc57f400d81de385a004c735151a1d7c54a400780b63b9a002c005001e2dac0038b73055e404a003c00f16d6403c004833d001e2dac0e28b6300d22b940068b6702b2001405d801501ba2dbc08382b10556001c5bf8b6d16ee063c7d085270a762de45de8b811aa900260078b6b038a2d8c0348ae5001a2d9c0ac8005002a0374004801716de0aac157800716da2dcc5bb81fb084601fc00986351b862d9200bc00f16d600140e28b63002a005c5b68f9302fd005e00b8b73001e2dac0e28b6300d22b940068b6702b2005406e800903f6004c5b281931b19005e00a810516f6003c5b581c516c601a4572800d16ce056400280bb016e03740c980790c6a06dc5f340139d5a210c678400f96e2001400a80c108d22dec0e28b6300d22b940068b6702b202ec05b80dd001e2da40208d7f0c7619cc21587091455003e00282ad04a22dba006c005002a04045b782af16e60aac5b682b116fe0ab45b580bb038a2d8c0348ae5000e2ddc0068635201a3ffa006c01502022dbc0038b77000a0ab45b58fe31ff5001e00282af16e60aac5b682b116fe0ab45b58ebf195d001600a80c1000a001c7418e92800f0014034800f002a041c0038b79001a2e6a003c1c516c601a42318461000d003e00280b9038a2d8c00a80dd018a01a45728013020a04041058b7b16ce2dfc22d800f02b22df45b5861518062dca008c53d1af9003e0068b7700d22b9422d845d16fa2dfc29e810e801b07145b1801500d21164233846516f63a4c003cb7f01662df2002c00716d600440e28b63002a03140348ae5002600140ac8b7116ce0d3416b4005838a2d8c0028169000a07145b181b116fa00440038b6b001a00bc0078357002e2ddc00a8e9300d22b9454d9004802f005474981c516c606c45be81a916ca01a4572810f19560bc2007c015000a07145b181a916ca00440038b6b001a00bc5b780dd018a01a457280090026003c5b68dbd1ff5003e75681dd1ced0016008800716d600340178b6f038a2d8c00a80dd00d22b94032872100760014021804119c22dd45b4833d020500360e28b63002a0374062806915ca00240098089010e02d4001800d16da2d9403c81fb1d5a18d46788b290cb216240a288431ea63772003c011038a2d8c0348ae50012001c5b480170c7619cc5b8800f075e0efc5b381a3106234940bc80870491003e0348ae50026001c5b481e9002a03740628011002e18d468f822d067a003c03b8b6f1b7a2db411781c516c602bc73b822b03522d92007c1c516c6001c5b481e9002e18d468f822d16e2004400a80dd00d22b940328159027e2d9c38a83bf001d005e0038b6900d22b9402081c516c6005406e807900fa05645b3842b1d25001e0e28b63002a03040348ae5001202c40ac8b671d26048431a815316ea001c3418d5b1a261b6400b808901162db47dc8b78802f01a45728015038a2d8c0ac8b671d26054c5ba80dd00ca34f43f180e916fa38b45bb84211bc603aa003c015038a2d8c0348ae5016205645b38e93024218d40a98b7500c2001c372810116de004406e822f045a149c09f8143002e2ddc5eb85c7025a219c5bf400780d22b940a98b75002a030405f800903ce001c01c80eb07be2dda090c01100d22b940e28b6301622dc40ac8b67077e005406e80651a3e003c38a813f045a369c0f38b6d19e20a4c14b860c801f0224043800f16da2d94319822c816300440e28b63002a03740a083af016218ec0a3867316ce068c0ea40b1802a03740348ae500f2048400180b0828f0efc5b8414180ee2dbc00881c516c600540348ae5015e02c40d881a316fa2d9c74981210c6a347c0a08b771b3640120a0c015038a2d8c0d18b671d2606c45be81a916ca004406380c1017e01a457280090282051c5ba84170821051e03083df0072079c11785271981050600a81c516c6068c5b38e9303622df40348ae5084e38b45ba4121802a07145b181a316ce3a4c0d88b7d01ba01a45728b2300fe2dd47818e2d16ed))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc187812119e20b5a2a5c7bd0c2e18144f2453d8172278a29bce87032d14c61ca8bbe8a1733542a54455860e13dc13383810d6a198c3008a3c83bb0dcc1c282eb042a07721f6ca190ab2287a1ebc00507ad02d630280b487af07843e180c301ae138c5e543d593ce15644f443d3948e156452442e3800a1ffc72e82e284070b24101815d1f1101b6703806d05ad0f1e03183090ba50cfe18385fb0cc50c2e00285850b4e174c031874d07aa15ec6ff85e702410c2600286050ff637fc30b4223899229e20bfc0050c0a05fa0eec45f04c6352c1e941cb800a064c66e81e103ba015c6c18f191ce60f3a0afcfa71f52331c111415d8bd20fb425c8e0e827b13342658a6081a7001423f8f630071034626e85ed0bce12fc2b980708183221c10488a4814b235c104890a80e70014285407189ba185a037c0051bf501b62848f6480c716147a7403f8c06054430b83930b260dec2f18568805716cc3d8402998be0672013c1051b49006e76c814c800b0cfc002838901820784306801b005204e422a833a80370cfc1b987b5007e0dc43e7830316b217ec0368005071218340f0801b1a020494739819c800b0cfc03680050036009c031813d0eb22c041e084eb05f2034c068802b078e054430d861d0bd216f47bc84a0800b14f4002833f06e214c401f80630f9e00fc3bd8f3b0f69001600d802700c604f4060806d067e0bac052876d0f4e1e343e2812902ba0012031c06d067e0be4039807106e6018c42887bf15ce01bc43b856110c901be036833f06e60e14031833b00e201cc3df8ae70aed018e79a801b067e0dcc060806d05d6029403780630eda1e9c3c6884d0fd2050c5c1815d812e20f2031c5310c121cbc39b86a30c5e14dc29e803f024a0cfc1b9838502ba018c3bd415d807e07240ae8143102d018e19f803f024a018c5c883cd093e0e4c3a188170aea1ca40a183d706160c240ae815f03963a122bbc21d067e0be42f285c50aee17962a7855910d5171619f82f9043a218a036c5c5067e01c4036825d04c2081c1b88efa8b8b0cfc038806d06e609822e1c3891a89168e06783388b3f04e42d145658b1215f229dc14306061bba0b3c441095e059a19fc33f007e201c3ac802906de1f3c4158565165a073429d4565807e00a4415859f104a0e342e182a30ac9170e01f859f104a00fc41585531051168e03b80cf8be21282014c59f007e20943ac87b50b460494094877b007e20ac2fb86090e621a84015801b00521fbc6b48207019e170c40984c91032124454b8ee08b8700fc2b240cf819e009c27584dd1a0a03a406780c1004e006c26e8d05106d16fe2c78cb68b4700fc2cf8825105617dc30487310d421ed436087ee8b3f167c5ac45a1842a01da2cfc03f172e180c4148b890ab2207a2cec5890c19165e1ca8ef5194915de2a9885c8ac315642a6886e8a7b1d74266874a8a6f1dd426687d0867f201c038806f00da00fc5ac856107e614dc29e8579165a1d640e681f317f615dc3e7833f0e2514f63da853716b214f4092803f102e3d0c3f745378ac20fcc5ac803f100e033c06081c903ca15dc3e785790a6e1ed22bcc139071a12842f883348acb153c40f4561900e15942b081c916b215de037807106c20e4c01f8747102d15d6037806d102915962b08759039200fc3e78b59100e205c0a18cfd0fdd1586037806d0a7a127c5a38bf90eb114f6037806d15fa1d6229dcb5b0fdd14de2fd86090e621a84038806d06060c6471f8b568a6b163479441dd83ba3aca298c5f90bf61f5a288cf1903d51366164836889a300d40138429164e38620bdc17b030205f45ed417b800a05ec5d044c798762b645b08ae2897b023c59b44b9897211d41f644a388ba0ac42e285a0813b115c22684831ae20272243cca7094111fe24c8497007111e65078a5d072a28e2239c39511f511b622e848688d3030c06284dd06aa1872230ca3d14923d0c4c6445f87161de222acd8f0339112623b8f3e886f021c6ca410988ae03bc0848dca8857298c266890a86db02241558d3c82ff1eb41d1836d02fd10a61b78e78884f0dcc37a44218be2124c24a8de700ed105e0588b088827181426e861a882305844a2440b8992249a204c60b05de086454b85d5071e182c10c8b331ade084c10544078b663902202cdf312ca100e23b844087f308641778d350baa084c54b8d6f0417393c10543ef8372052a1f5c20718090f961f28901099223fa1f2c4cb099a292a1ecc92d0ab624e21e1c3951eed0ef65cf8e34874306fc0a5415597de312c0aa8c06873f3df425043999efa3dd21cbc5df097d0de60df8e3286d317ac2f88e1086cf2e14495436582363f0a1afc5ef0bd6150c1ab861886a7047c0ba43519f1a160a070c1a101c1088e2818222869311943cb42fb88ba36ba15dc03305750ae62f682b8856f0adc35742f188563f82020c38b00810b7606f8f8685b700f47cb42d982f63d5216bc5851e950b1e2c38e08837b16147d14177837a05da15fc38d1da90aee00f8ee28573125c77942b7972e371a15ac58f178d0aa641982608543017467f40e181c237c214bc2831f210a060fa8cf084fb016c1f083fe84ef04dc09885cc84df1ef40b286ae84d70e5412b4269860e2e3212bc3070e51093e0928daa849b0dc40484249847e2d7a116c9cd13962734116899f0f7a) (q (ReplayFast.packedGroup 6 0x11342258bac87af323c2288bb085c32ecc64b844f19210a6e1558c6680d301a430d429987463f3c34a427d89c616f430e419b9dd23414051c4e30c3500a6014819a80d31a4c77440198032028c189806884b734147c740e983c20e2477f84a11cc638a4688874f018a030c063847a80d301a41c4860d0b2203a409881370536127412d84e3073601cc1c4860d1e2e07847c685f305323f2c74383a304f90a6e26e80710ade1a4a14cc39b00e6078412d84e109c63a54743861504fb3e3c739879a84b70784688861b01523ba47c74069871218342c8813900d203a61cd83890c1a3c5c12d84e109ba03a212dc6170bca16d42ba41cb89c203a6271847a814700641c4860d01d20c4c05140e987360e8c3d6879b09c2138c17040a384fa0e243068589073607840518137093a03a41eb84dd0e9e01c434984710bbe062e3cf844281d30e6c0f083890316028414d829903960f3c34a8bb509c2096a051c1e10712183477f80e901460a641e783a71dee3dbc250427d873607841c4860d02723bfc074884305360a647e3859f079e09f434a8ee909c21a4a30fca6d0992297a2b3ca6b09922a02111c22314c50c7e18f86c48a8f0ea4796453b8c0214ea214c39507860fb6610825686bf1aa412b431b93a2252c604898484ef28645428a871482278c1798956844308844d1425b83fe090c0f782cf0c3d003e0a5800f0c3507b611c8c64836f097c0db825a8377097c12d8055036f03f404041af87da2882093c1390851006600c8127035e138426e84e3037604940988137003a0d7c00483bd0c063cb413b86190cfa164c2d984c7036e151c0b4830106361a943888d990ace3e640f641b7847219740db45378a8e31941eecfcb02d10d7e0d786150c2606ec1ee8009047e09dc2a141ed9296257c7a18952837700741af81bb0c0a06bc27080091e5a08fc331810f094238b42a38ae70a0a0dac55d8536821f17b408741bb86260d7c00e81bb1e5a00220ddc35f0c32049c0d7837503da138c270866301b6002436b85ed092a124c0dd8c65013e08e401c46d78942239c71687051ed61b4c0db801f07fd1b4e12d8ff504bd14de78983fe83db138c26e81ec86bf06bc27086130c2a0f74004823f0a8a0d7c0b443dd8a6e06bc2718165075a03141ee41ed871e07b477b84eb032d14de0d786150c2613840938375069a0d1c254c1690a8a002223dc75503da198c77b8196844308244af41af832206bc11043138c060022110c01d0626181430b83a9075608841c781270da61b3c33180db01fe013407c81bb094237947b58263069a1b3c33180db01fe013407c81bb094237947b5825c8627049c00c83751bb212a40dc800f009e2bf445685591155088636b81af8e6614dc09881270952181430b83a9093a1b6436f82210bde0c4c370847708f606ba370c6cf01b603fc02682608dbf06dc00446d98c0a12741a385f304ee002236bc1270a6e12a41d487550aea1b4e0c980088aeb1b3c3318dad01b5085e027829904b9083610682171ad60012254c375095114de06484d781aa1792254c3ad018a0b341eec2c31c4d049e09c838d1fae049c0c884dd09c610840f6c4a109d606740cb805b1ee234120c8c1510011049e093812b827213742718429071a3f5c09c83ad018a04ac21084a109d63d22095c38d0272085419c84eb0a6d049e09c8429071a18347eb81390842128409587b1024e16441c6860d1fae3dec6f28cf10256185c2f585e700ee1b2c2c1412b8c220b442f2814a824f08542c483390bd6185c0a582d101ae16f200cca1915122a1c52088a50da6266c1828a6f0bf2208440e8cad0e621cbc39c8d010d421acc67a86c7024a049c0958d690aea0e4c1ca89e30c0a186c26784dd14f2123c39384a9095607b41ee8cdf0032064426b45759e720ed42ba83b28da729bc50c88a502722a24656872f0d461b5c1ca86d28daf095c369c42913c50bf627182e91e2a1a1a174c2fd05d1173e2e7861c85d30ba43438de88d770bdc35d448781ee02aa002c005090d12f600284bc8a230014288447f800a11fa150c00505411086002842084ef001413b422b800a08aa0f5c00503d507ee00281fa8da300145fa41af800a06ba09fc005027d04b6002812c815f001405746cf800a21c22e6c0050b991b360028d30800f001400343e3800a0f8a365c0051ebd0136002804c802f001400b46bf800a3b7235cc0050d711aee0028db28d3700145e54699800a3caa34bc0051ddd0b8600282e08d2b001478c4689800a3c8a343c0050fc10afe00282be8d0b00146444683800a3042340c0051da519fe0028c5c8cfb00147574677800a379a33ac0051a5d19b60028ea68cd3001458d4667800a394a331c0050ff9198600288488cbf00146ff42e9800a0ba206dc00501b500e600280388cbb001465346598b1a0ada32bc585056d195626e89451d36130a329c803015603dc2eb45d1800a0e2426e87491a2218342e8848b09123c643cd46258b4e18921bec4dd00e2186c2c983930ace1f2c1be464f8ad601c2325c0050c0a186c1d58da08c670e34732462f8b4e1374312c07101a21af42f4860505ae39dc4a24621839a04a45e845fd9c56130a2f2c00501ae3e0c43845c58d663d040cb4577800a180c0c98bca8aeb058416a81c901d2255a2b9c4dd0f7a153c50d45618bd6) (ReplayFast.packedGroup 6 0x242c53785f9060a3c74452412b94de17e450c80e913360c1404680190ba20d0c1c48a6314f2255c452860d1cca123c542826708622cec27c8a830c0616a43de8f1715e2133c0e589e3024a14ea074c08d003210ac060c535070a17440f0813901d2065c2f484950335023604680c1115902e609e80b8818304ac0468019112e0304440834310f6133444f40c1910e1d6c4528019018235a42a7869f114e353c35782b7072616146f58267115104ae09580190a6a023445085f9114a220444b84cb0406228c45484dd0d26099c574412b811a006429a889b10f6225c44081af025618cc398889511521acc5f141af811a32b4450408d811a1334535808d099a00640d78535017506be0468203099a06bc52f8cad0e621c34266813d1426254453384dd04ce36e43494203803218bc09e41af811a05e421541918b4e174a05dca13132a12ac52f408d835e023448988fd120e32b439786a30e621a8446b890b003223c46b4826b040e029447188cb0b5a14f2046c0bb067a080c00c8343011a257c4d1819114ee2fc41818d88811b02ec2fd833d040600641a18ca906361cc439786b30d4633d40468223129e30244c6422384d632944a9826714e50236183833d0032169c2c2862f011a179c2be8265194a0e0451e89d9064228fa05dc20300320d0c39980bb0c0a192c04684dd0446257c11089a314422a4c5408d6904ce1a9459e871109663962111c0190686088c00c873306c2192c26e8e8d04ce0df43988cad0c3d0df6359870d1b3239642c987fb072637ac1bf84b313310d8600c89850fe22854104864b0bf2153c2a484dd1436049415b85470c16072a111c93b0f3a254c4ad894b0c9617e465684f7060a13743978627091e255205dc97d1286274405d8209176d080e4118202835f06bc48988fd120e32b4398872f0d661c34351822311c609ac4784223803214d430288cb12160064478808d121e099c6cc8e590b261fec0388393121212cc1bf41af803214d409c838d1fae18cc101812b0842088c2508d6102c20d844af8a21035e29da1b0cca90e621acc1b0830707860e044a7826714890d8650984c90ae6285a111c22313d104ae7eb838d0272192c26e812b03960d7e2d887fa84473f5c21089dd099227842a7814109ba19842a54203803229045448a6f195a088c39784dd0d462864325826b13c506be2148307148a13dc22a82671d8e123c1c08593147e1ad426e86ad0c3a0e4c12b408d8b4e161431781210c2e01b6101806c8033006404680a789762442046c019014e02340d78b31099a29ac2fd84cd132a3cec44f41af814e15640d7408d814e023400c835f0f5a13742b3435f82fe25f447189e91f0a27441828f1d112905fe1af84cb070a0d843d6817f06ef137440d436186be13344ee435f870a1df40bf88e2835f20b40468385035e0dcc18981ea835f20b4046838502fe27a453b88ad0032244c1c98a21035e0fb47bb41af82c2058c2548a80821f101c301850a81d73e5430c40bb93d232b44ef40b99212132448240a7803210aa046c08d014e167c00c84b107a602ec3028019096200240d78547047e043c7d48e11098e02e454a8a75115632b40e687310e72132c62086b30e1a1b1c53f83b506ee0df205cc559115a0734620826712be02e41de80eb02520b4c2e38bd3076e014462942ed80360d8205dc0bb003212c40d783d5060e0e541768559115a29dc0e6835e8b3f006459884b08a7b153c48644b194322a245438a41121629bc4528cad0bf20734258873916ae1b1c16a83b512ae0e5429e408d811a167c1e98a408b3f181400c81af06de12c41de83051662167c45686210726186c26584dd1501167e2ac85dd1e3a22aa258ca89121629bc452899b095717e478f44a989222512190c48f096212aa176ca9514ea2e34455408d8626023213bc8f1099a284a046c08d06ea00643b28277093a0cb409d8133064a17cc30680730b2109de00c80a708f6137404682ed0c320c842b38276864316cc00442ed80321d941ba80a708f63dcc27184dd02e60bb4270861502ca167c19084a885db0c8c10d820f0cba001409183e2811b0dd400c8765014e0e2c10a859f064a0c4c04642df85be0bb406d42c99f0613c2046c13b093a0e2c10a87831e521624798847b0b9a138427182c90c323e5416285e51c2216f414e808d0b99179606282cf17450b261d680c505920b0c6c2829c8b3f029c00c83390bd611ec26e842b0acf159c5c2855909771334534447b89e23e0c0a54191944229241ca89e8814f006405384eb02a633340c8800902a206e40f283ad01f60eda106c61d03720d520c8c01902a608340c8431f94d61334489420d803206e41d6800900561644306836f072102ee2668a3a814f13ac0c8801902a613ac18f81b9041a0d540f283ad093a029c5888611018e040425d8e110b7a0a7467680ba863f00640a984eb063e186c0a8861d0c0a0dd479485890b7a118606380d703c90c7e00c847b093a029c09284eb02a607241c981b906aa079430881010976384414e8207065e06bc230842b076a0c7c1de44bb8056002223dc4eb041a186c2f5860506ea0e2c379434d86ae0962106c1b90032079406283ad020203ec05f834d0c0a098c130835704190d361d68605068e0d34106825c889712ec03443d780e6160a170c2e107ae))) (q (q (ReplayFast.packedGroup 6 0x35ba034c6270a2a01a418e83a30b8a080c214853b0422007410f865d0c0a090428b851b0be600141808c58863b028c03485150c4e181430d80eb0c321374062823b058a0dac7138371040610a426e821f09d6090421c8d271b050906108801d043e19743028f090c1a12cc33f839102621464250406984061454108801d043e10a430284fb047e31ec785824109562e1c2dd85b9006a001466a80b10cc60c7430a84f100d2350c6c1431d8406181411f861b09ba133c5c384010c4e10a418e85710abe187c29e89988ae326cc4dc853d891e15c218ec01d04061454108821f0cba12ac30280050c3613740928cef0602081c313831d0d4e1ce43048cad0bba157c30f45158c4e080c1da835b1a1a14f428a85011e0914561018633076a0d6c1d48605003a19742f284390ca6318c250867f0a29194e00e849f026204b221cc0b90abe155c21c89308c67080c1da84290b8a14ec30283fd0a4217b41cb84a1024a04dc05c8d030abe18aa29ec203076a189c214835b07460e4c2e2853b003a30ac28f8525082e183465e865d0bde0d3c1c881310246058430487310e721acc3638f390a7a0ecc31585530abe0b544ac462b946a155c50f453d8a7a2842313c5ad0405090627d801d1e12147463282410955146628c8fd08c47155c2a9895c8bcb1374038847f1cae12fa1b5cabb17720daa1cbc5ed09ba0e5c038435b8c0a186c30c80eb058a08ec2f2801f00c234741ad46218ec622aa2fbc72d04b90ad620482b48b8b17742fc85f70abe29c22d6c0a30c0a00742cfc35f0ffe159e2b380da8ae7290c2a98a4680b3016402e819c861300742e983090ba90d6e29085ef0c0a0dac11d80ea869f0d3c1ad81ba8acf1b442a5c48b1add14f62a9855f14850d7e1d4835e89570fec2554429843a10a229dc50b0aa63262285c9a10aae271a258c21d0961141626688b289ff05847d844d1899a2aaa263c21d1c3110a6214860b1c3112ee2648a648967087c108803889630074290810309fe140417e43b589f6181c00e8d4107fa0fec63483b4895713ec1fe83b489531184278413f85fa04fa22ac4df09e110e626584cd153910b64ca84cd11ad082e1098525152e082a214cc2b003a0dbc186821d0a3e0cdc27f82fc882f0074292851f07570ff435c433f91be13344d440a38c0a0eac051420384060cfc00e80190aba155c20b89290c96137456184c91545105e00c855d067e155c20b44219252105e2668aa2882324342668a6487db29542ab8a40878f00742c285a7078d0fa600f8d2687ab18c423a83b887a7015c6938f8e877b21a47bf86308773124431143b7892217ca1dac65d0d7d0e061d480da86ff182c2ea437d892e12642218f5d09850dde32f85d285fb04ec17e4361904e036a030c06119f50cfe101823f0c0e16a43de83218a8615142828dec86371324564420384060c662ae801885731eb423e8af08407088c15c820304ee24aa15cc223040624ac18c82b90f590c661118ab9117e181c101892b14ae32b40e687390d8e0ed41c9861b0573137415c42fd826600e215cc4cb158909de2668ce48463078c1b882f707a108ae49084c91229080e004819304462ae42fc823f040627041158ac5091e32b45188d030e620c14092872709e60fa477e422b8c0e137430d82b9072628c465689450e62058479e42238abe0062110c4db097e344421c843d179d080e303838d061a0074268836f047e37020e5c1e3036505fe53384cd121d04f646584cd12a104ae1c28c12821f0c1c0a187291d821aac09285c481d33f5c21040c183c2004a052c4171ab9025675b827a811b3df4002406d8b4e161403681208033025418f809514420064046882d025627a41838a770c023d1c54485d1071203045408e65134608842478a931ad213dc6ea409581d2023400c8095027a05fc052810f0f5a0ddc095410f8032043c0e58203060e088c115830704120c642a7869f1a9e08c430185a90d5e01c41c98f0714f908c65458a7b1f6208be2488410845708b4115899884473d1c0de822f0446265a117c2090a9e08bc53d41bd8b0a169c30185030a1606f2117c49109ba251435e816107263542111ce650b0a169c7a38999092213744a286bd1c6e194c4ca88870772025c117420393c213743de854f13c9072e00c89090a9e13743de890c821f3d1c10140a5803202340528771025502960748095027a05fc00c808d1e8e072c111810f0996235c48380a5121e123c3a8410f827a0064074809502fe02347a381cb0446132c00c85850b4e235c48380a5091e18ac2a784f3021e2432111c4cb11c5072e26588ca82ff00640468f47070a39940e5820302fe0c1c1188223099a297a111c3071e8e080c13b826704460c1c451854f14f61abc1c9872918420dea13bc3851cca13345334231921e2424115c2670447124426e89450d26058421683811c963962101c95509ba1ef42a7895883973d1c05a8f85035e072c10184cb120d080e183848f09962414487843109ee099c59d41cb8992277209ec09504ed04ae3d68af106e208aa04ac019011a3d1c07485d10712030465a8e65025604f47408094835f13244a84095932e24ec4ca8999046225f4247809509ee0cfc387413d942a252c50b8985143a274424782090ea104ae1c4839b07461eb417e8af081d303a44cd8a190256) (ReplayFast.packedGroup 6 0x87479081ed0171029e018803f0822153c2154031807e003c053801d006202ec087c58b043a0afc79085ef026902ee007803f014e00c42ab855d00d22804213816a814f01a41c5858d053e0854177818f054e013c12e40318aae1574007803f00d20074210858b1e1232f43428ce9014e1334475892f11a2240c01888f6814f2aa411e89ee801f00fc11c800f003205b42fd80bb0b1e0864053838f0c121cc439c86b30d8e07745f28cdd0ae502ee01f800f0a7608e40b685fb0032029c09e85530c462a4453484c914fe124405d810f14e904f601f8239001e0064053853b02da17ec545895914ca132453d8491017629c4087ccad18661cc409286b31ce205847d881dc817700747848c2b197a0aec01c40a7801e08e4052c03f03fa029c266855314c9003e11c803f001e26742a7899b014a08440ff40a5807e003c11c899d0a9e266c034897d045a24ec0528fc9130a00c44c640a5801e08e4216400f84720294007838f0409003e05282390176162c7848cbd021e3f24007410f80d200744ee8c2b099200e415d89e0814b02940ff80bb84720062052c23904d20acc2c5810f060604f40bf80b909f2183405d84cd014a23c41c8816110be164c76340bb8472241405d889e821f08e408742b384d2153c11c842a84d308e401f8410847300fc034855d0aae08e4116853b130226f413482a31f9210244c8893f00622622134c557067d08e62ab855f0aba00fc11c8ad304d22aac159858f04323c2420b82bb06350ace2af8557007e25e456e806914120acc52c80310c550ace2af8557007e01a45048add12f217ec0f0838907d618aa134c55f0aae08e4125c03f04831344498423984720d0c11c82410b163c2465e8fc90b16155c01f8069003a30ac01c82bb001e27ea120c2390aae157401f8069140205ac2ab855d00d20904500423d92ce29340188a24847300fc11c823d0aae00fc12589170dda081c2648f2103da248a125c03f0bf63cec282423d8aae01a447584cd13dd08e601f822f8aba155c2104211871e26742a782a313350816151801883ff16341fc41fd921a154c48841ed8bce0e5a0eec62b0aa6286a0b6c06913ca154c4f3400f8b16041c034801d16721bb409282071a6a3c842f387ff0cc60c2427184f11cc6003a0b5c5570aba00fc4b98ad1145e00c41f6403f807e00bc0b5403f807e00640ee816d043a07b20b6c16d007e00640fe84911cde126c6a486ec83fb00fc034801909f6064c301853702da07742f981ff1f960c5c75e82bb023e12847378d610c1608420f6c01d0d0635020b6c1dd007e01a400c84fb13ba13244f08603032619541db853702da07f418b41dd807e006427d80b90c06064c1bc416b807e0062087c0690f0900fe01f802f007e05ac2af855d00d228140878a5719521cbc35188bf157209ac518410f80d228142ee838705d622fc0ee89c11e7624ac0f080c107262ae40878a3083d707ac48c84c9124907ae26684cb153d024626e836a807f01a4048855f02d6157412581eb007e13ec2ee801d0c121cc43508205069e0494631822f0dda081c30181931a823014632840f07fa182c11e82390a8207b43318039157e0aca117c22d04d22502102c5dd0c121cc43598a0d1292260c4f889d709923ec411789fc83d713ec00e821d096230141fe83fb0c161a0434282fd0472081465981eb04f10d3e59c894d045a09a64c98031131507b600e85e903da1972125cad7140a25d4518803114ad02460b58367071235941a7816b06ce157c1c48d6500d20fd427d85dd0c06064c29b822901220e4c125898b112209a44d9424b9d8a32ea048c1e10122092c00943f58abe05ac1b3838903c201a42ee8a0d1292260c4eb83eb9a0618240928731032e1acc27f436786ce0d3c01f437989ba19541db836b86f2186a01fc16b0abe01a41f5836b0bf6182439886b30e1a0fd449a891911f213244698267007e24921fac5fb099a3cec45a43eb93e21334476436b935a1334470436786ce00741c283730367180c0c981b286cf05ac2af855d00d228141b389c10bf63cec45f435b8d0612c21a7c01d09622144674832187f60c3c17e4285850a0fd218eced7169a108c649420b809e098a0b5c20b02d50c2600e85668603236426488da856f133426589ea82d7007434c816a84df27b426489f882d705ac034821f8c0616a43de826f064102962488631098a136c052416b82d6007417c8d2b06e6076c0f1820301b616ac24485d882d715740b5821f134e174426489b4843f087c0b5824185f217ec304872f0d4603041c98cbb04521bb46198207024a09746dd8efe843f05ac2ae8069128e0be40608393043e17e44fb421f92fe280c30487310d663c1c4ea416b8aba05ac46e82f90482182c10f42418bf630cc09286090e5e1a8c37682070606090448a891d10fe1324394814312420e4c1a28869079e08a4651825c848317ec79d84cd1161087e00e82b682d7157403488e9099a27b20a5c19b02d613740a5421187d61bb20f5c0d9193d06ce0f585110d1206ca01fc4dd007d00c613380308417007432c4203818a08f47134069803a080c302806909fa161c1638f0907fa19fc2f98c2b0cb901a6302820300d2163c01782191f4a149420b85ed0bde082c051835b072e16fc0b9834f093e048a105c2190b1e0c241a182ef0416)) (q (ReplayFast.packedGroup 6 0x281c56c839d12ed00ee06580cd0f1e1dbc40887a910ea21e42de803a82e705cc0da81c1059110ee0a5894488130fec0f443d584ea33c42db861885fb376c1ea427382e606fc0e0861a84b3380430b407780ee0e2c2ce800e80ef01dc1ef800e848b06fc30e40e98c1e3d942bd40d388823e2c12240d181461a1a03bc00f00ee169c2c280d10ba6083c069806d0bce0b5c67884e90d79034603b800f0e9a16142d380d10ac20cdc710813b026610240398b0b0af603a411ec5850b4e1d3409d813300e615ec2048011047a189421e82fd09ce09cc36880db0bae03fc12c43a98c0a0ea411d836280ef01a403b426984d200142f9850d07e108de30280730be63b6c11b865c82cb180c2d985030a8616cc301802b02ca18621dec5850b4e00443178e65065a01b42f485e709420b5c2bd8de5163a2f72068c00f01a2034c0a4c5850b4e01b42f382d70af603a62c285a700c6174c58e80370291034e3a680110c4a139c27286d100c503461b780778022003c068838d027203a47eb8de51efa35840a585eb00ee086c1e784dd01a50346007806108760772030c4dd01a2124411584c1069e0184142ce691c5e3e0c3a7406190d20ef46f283ff01aa0a141218060887715640f5406d8b4e01b430b4307860e0e545ea443984ce231a216c01f011910ae0a080da884f375c5634411926e1334557437386e623221ccc2b3073110366be8bd90ba5100646a84cb12e10dfe778837e87eb087479085ef066d0fc61f183368103014c129848b0bb5015602a8651182a02021f7cdf517b212a420a429f87fa0a7a1f6c49f066d033e067833687bf087454b42b3988a32741598b0887af24e42668ab087970f2c51343cf879e00a2172cb2b05ca31321e7cd2701863412170c25f036e0b841fa43cb949e27cc4b58be3155d07a610e81e8852f0b1417f425f84c60a5c12f438597321ea211cc749045608e21a8c35108590dce507814315810d462af855d117d0cee0078e5e863b0c742788445079d0c765ec83ee85cb107462742e1818a090a115c03504550a1606a80c305fd09162da861c847b10fc1dc422b887e3dd2101c2e10397246c2658aa083672ab42668932833b24cc2658aca82d724e42658ace816b08541254093893e0a12037c92d09962b1a008c011070a0dcc0f085c3027215e40ce823d1ce632d2008c3730021013e34a816a807f13bc1424011870a00440e583f480230e140278e65070a00440d98011043a3f341c28011041e00fc11e804f07da0f7c05a8fa7079500fe10e804f00220b9417b8761070a083c11e83ed07be00d400c8ea3063a3e0c1eb40118456013c1c282c7007e3d84673833b04c6097c3b085f1061e006409d82e505ee0fb4121801119aa10ec2468284807f0e14107803f00de02d41e5406f807e0984107821b009e08ac1c282030ec201bc1f6801119aa10ec21f842b050a02e2008c50307e214fc0088350807f013c01f8385041e086c04983ed08760b1c66a82f7091a04ae1428018807f0bdc1728245041e086c115804f070a1d8403783ed0a120fc401f8b1d025500fe28483f1070a109c20680db03b600fc278422b842a08aa0d9c49f067504ae66a8410809f0e14027812b19ce0cec3b0883503660c842008590836704ac67388350bde013c13182f90a421642095c43905f202d43b082610256083c1c281b303dd10e6027821d1c1510b6464855b11810fb634283ec8857072c2464429885214ac2968c94885331c42948c7887af123423886cd019a0f5a213c48d1f061cac2388544882335f42c142cb859609d2204c57d0afe024c039440185f2098a1fccc87190a10745a14291852232321e5c26103de0f2a1fac053010204ec19d43ef8c520fc21f6c2fd06690fae6ec83d59ee6186a1e7cdf507e10e5e24a844a86f30de426688ce86f32334265896286030de4266830086f3288c26588f286d7028c30284dd00e217f423b84430caa0da601a816e86cf18140384365840e0a321adc2cf0c310d662f58c2309b21862180c4c911e9082e18084cd04150d3e301833f812217ca160c4dd0f610ade44584c9111104de09b81310d710a962f4861a852f0b041214213856e2392074c0e91b0d04fe10c82a50b1e3c24109852507fa04fa0ffc74903fd03c6078846c81bf037c14b41d381de074a048c5eb01210c6e0df8172862f0d641b243098bf63cea076c0ed1fd900360d3800c83a7069c0e942bf9f8a1a5a105c4cb1349013e1b9845f02760bac0278b290415013e735821504b2013c040877f018a0da215dc3b90886035c73483d4812317c404889448567035c1de420b842a082c3bf42a78b9a3cc214fc3fb0d0909a62f88495092619dc19b424b871a3b4211ec21b00be0cea11cc2fd0cee0cea116c3ef0c3501be1b983850be21254249806e84570bac131421183c23bfc0898f8e840b0c1c7d741ff89ba064c3d885bb0d9d05fe01a8442821f043c0bf41dd8456133441c41c789ba1a4a0bfc9310a9e24aa0b5ce3b079d04f655284cd125504d623784710c2d043e2a98559084102ee32f8616814b0bbc2c6838b053e063c10a85f6807f071c1e6403183b61152007c03f0062003c00480a5014f087400e835a814b00c4052803f0062003c004821d003a0d6c2af80310aae092a018c0a70062003c00e810f0031029e0078031014e) (ReplayFast.packedGroup 6 0x7841c483d281d7029443440cf83c2084412d40cd86e2179c2f783a3075203aa065cf8302dd02d62f48396815b064c2d98603080e01c442a40a785d23c9c27185ce814b02c415d4097952e003a04ac3d504f5024e45e8431116d0236238846f0c3901de2db85b501b501be24881ed069d01061d3816e805b0b1c007402581aa035c1d3827c800b01040028607061a009411f83631816070c7b48edb1b8237bc283802d085901060128041042a092c03740738b663eb4015822504e23802037c077004a01047358091007501060088005043e0594037838d00821832037c0770022001410f806e80c3367c1354025804a0e34002836f0c0600440398311064a0182039c0250b420094008800506de087c1c6860d02ca01060538590804b0dbc020830f0646004403b8005043e0094037809102be0d640c98311029e0c942f88603094206d403980191f9a138c16f829d1c9a03141d684270ab60f641a88a5d08f20dcc0e68bfc804b00140208091064601dc01783df1a82009414f4041800a0dbc03b8011043e010410a806e808300141b7801100ee01bc1c586030f0601045d282a680df064c301816500de137432a83a102a101be1f281eb04260de418082f3082101860da814b032d0086711861c800b001401080b5000a049c00280210022018410d8139071a0cd469185eb062202b40cd4061800a008412540538b4e0964090403f88ee185a014c5810af616dc750400580c2001401f830d0c0a00a415d87dd077100fe014800500c2004426e802109220aec09d8631006e0a14734809301aa18341218331036d00a6010800500c2024419b821d0205009643a878f100a1ea4420802510b500160088077000a00a40108061011a14d472f840107ca367400c81cb00de025c2308d3f093e13bc1014005805200840308005061a203c302820f043600741344005802201dc046853500420f9472f803f17e600142f5835307d606d457e825300a6031406183ad02aa20bc23988ee800b00fc10d820f005201dc0108061011a14d472f8011066a182c0408095094200142f481b51d762bf204ac021066a182c040820f00ee397c0088f7d1f9a0fc40a78afd188a0fcc775820707ca397c0a984ef03e2174c30880cd014a1c043518d4f02e613341e5403f804200fa046c029001100fe19b80cf0bd60c3c01f4029843a008409f802907ea127c69a4029843a008401484c7101e182c24f8cc4805301840108077002200a4099813b1d9e1ae404685f10bd60c8434281b50639023603b8ecf027604cc35c821d0666182c24f852280530874010807700220cdc63180cf0be217ac223829f012a06d4014406180c20c44186830f0bd617c4010808d04720c9c19480cf007f00fc0dd408d811a0184195832902760084186830f05c10236030830f0bd6008422f856107aa0024204840480e706d423d4061811a00847358011092208ac3a480cb023a04cc09d8677046e01cc03082d7031e08f208ec0cb011a1244434822b00420cdc10d83fe8197008410e83ed03d1023603b803b839613342054029817e032c17f803a8043008409c8021071a023410a833906220c3c2f5836f00221834056803f042e00a2046c08d00420e341b78011023a02b419c411d8042023426e8eab071a1d54107821b08fe12fc3658868815b137475585f10bd610ea052c5131d3213d456f408d80420e343aa80a5041e087410d8d23011a0f3a052c021071a0dbc00883390bd60c440cd81b5032d008601080a5001204fc01040a586de029201fc24303de0d6a010c03f065a02b4008802109221834732809389ba04744a284f11cd2172c1224021802201dc1b78123007e02b419681490676072c200806f07ca008430680930032025e1fb80970aa224ca04bc1cd012e127c5ce40939a96118400c84150126172c21f411d89ba11841be8655097e01560bf8f5c807f048c056803f077a040c19d403f82460dbc01f814f023a0e7a01fc01100ee0dbc09180ad077a040c1f2802100aa083c10d8019007e007400283ef1efa05d4096403f86de048c00880ad077a040c03b83e500aa095400c8eeb0646091c128820f08c22c2420a803f1f9a3df41f184ef0bb218440b54055824602b41de836f004201dc00880550672168c2f5835307de00640da812d833a07345ca841f08462bac328817b184d0156010860b020e0064206812d00aa067649985511259015600c81cd00aa12842f48273172a106c3c4405580aa3df40ba8b9508462baa096c01904f211840968b090bd212842778fcd1bca176c334824302d703342a88a3715be2b2c5058aad073a25ea091c0ad02460cb4151412386de08740568f210bce0bf4091412d845a138c27681e5017e07ea091cf210bce17bc2f6858b03da09cc0918416815b02b4196816b1aca01dc056813b02660cbc0ce874902590676767812d893e04b20b5c0ad065e2a5c1b7801100c202b41978a9700ee05ac037854d033905ce477891f04d623ea081c86909ba0aca056c103001100865f984870cf202ac056825d018a0084121410386de087454b810302e617ac222829e82e7087408183fd07f62a5c1b783390c1630ac28f85ed0bce0bf40f68173024600e4222c0cb1f9e03aa21fc15309d60832164c491128a38bc3a742b385661a4a0dac4eb045903365538ac71466)))) (q (q (ReplayFast.packedGroup 6 0x120a04dc075039208f406181c4801b01ac11c8c7508b608f406e8c79013631ac08080fd18722cd40068c7307b6113424181090dd21b9c0da86dd0449003663c809b18d603f459a8101187201ac11e823918ea030c00681eb162e1ba40e2cd57038907ae04d8c6b020230e40d380fd166a08e463a845b047a0374063859903d631bc0da86f909aa12bc42a41b5847a030c69d8d5706920b740da8c00801b30e4042823918ea08f4061800d0c6a08aa04dc08500d608e463a845b047a037415880f10dca1c5421b81b1185e2aec600407b81ee03cc130400398ee000c03d8c7307ce026c5d380f70475026e63b800300f631cc1f3809b166a03f411dcc6b05620aac11d8c78813702dc11c8c7508b608f406e823f18d6040461c809b17c2056c0c1863905b908fe11e80670dd202766ab82da813708e463a845b047a0374063807d0c7e1bac11f407d80ea08f4061809d05b901ee11c8c7508b608f4061807b0dd21b9c6ab86dd0c8601f463580f7020203f45d38c39166a113404d82dd17c202766f781f280fb08e463a82af055631b403e8ba7048602746374243894a012425784b502f20c6c617409d818e394203ecc67047231d40798b3505e2316c14a828080f708f411c8c7501ba120c2268ba701ee3d346354003847231d463b845b047a00045d380f301ee03d46358f4d166a019461c823918ea116c11e80dd0dca000c21b81f3157630ba001c0650dd21b946ab800d000601ea033c23d04723d3463a4001847231d463b845b047a037406380850002300403381b10e2a090a000c23918ea31dc22d823d01ba031c06280bf000230e407d86d5166a31ac01e807d0c7e1bac7a6400b966a00f411c8c7508b608f47db4001810a08e463a8c7708b608f406282450d920034032800100162cd407e8c6b19aa31cc226809d086a09fc14382830ac6316c7308c66848b08f411c8c7501ba031c121c6e5047f120c228823e847b08e463a80c7047a109411fce5118dd08f611c8c75083e31c211dc44918cd044e0bc817d185e044c3a24239820a3be211bc61518d908c60f9815b1aee2f82115cb351872071616e81f3036b056c6f78be08367127c5f0419b81362f820b3ccb306fd048610a86ec820f0a243c0868e819b00d47be88690881014e51b8053036603342df800880b7162465b4053800a272402d8a5b12f6048456a8e491ad21a9435086910c5a1b0c0298ae105aa14c41d98a0b07261fec2c985c9051e2ab2029c0051392048456a8e491ad21a7c6a7897b00a6041c56f826703360712083c3c700a700144e4812115aa39246b4869f1a9e25ec02d8a5b141632945f1826515be0b5c2c285e7020e014a090c00500b6059c57082a3072221cc55684c915961374248862f0d263b7c32581211b9e32020b3c97b000a272402d8a5b05aa2ab42648acb09ba12442608161085e016c52d8393072a104c50540cd8b1a32dc0d9405b80b62f140048f4700b706cc115897b019a282c02d8ad51836016c0b383891cca00220b3c6b512f6059c56f405b92f606dc56f805b0d6a059e0b38a3680b7033450588c5060621cc67986ad17da33e410381251dfe2af43948393196a0304739801f00b606d4290422f86e239b2066c873019907164bd8267139239240e2422b800a27220b3c30504ce3ec41bd8161072607841c480c1033203dc02b8e24821b0604086808700d6119c15880bd0cd6059a0bac3cf02e905ee0bd89c2844b166c21a42238b821212110c01d0199087654a80690032003c54b820713ce17ec30487310d422fb410e421f96aa1b0210ec0051341086e133870b0d81085e10c8096805f00bc0de4215840e025a107c0970031064e0c980a30a8e036a101c34706e907ee75185d483e317cc0fc811f0d9506465e78f8118ad05262c581210d7a169c23a82c70ba6175442a84e7057d048661284431aba11dc30e40bb8b4e1d342c2830b00c60644082846b029207c416b85e7017604820f8c67509ce18920f7c3dd081d07ae2288ccb06b9073e071836c81cf10640e74043808601ec7dd80e7187907a62758f5d098107363ee8bce83971f7422041c3975e2bbc20e8bac83830e1443a4123824614720a2c305028906ee30280a30b3d06de2c38cb4836b0eac091418f831e22120cecd4f0337164c5768dea831f10e444c417f8fba111a0bdc9cf0a9a2722068c60500d9033657883a30572028c11880d1019a036a0afc6a10d66057a0b9c64505b502be2f48220807f02bc01f416b89ca16e43d8415f8d82093c79c41558382135a08ec103023a34120a5c50f063104f66f28f6a826700140a5809703ba04f40a580970266269c48a89ed061222c209ec60502a504ce2668097027a052c00781dd026618bc08740778146181403b86170ff613841c0413f8c0a028c2d3874d027d054e24881ed067d04fe1af813f0c2d052e04b8318819b0e8c30287ad02962bc41b885b704760334176414b86e208fc75a8248827b052c04b83190446025c09e414f800a082a0a5c09705f2003c2c285d50b4a08bc00c413f8b1a0b8a047c08f06c103be077834a82770da45e741398b7a3e5423b847d0ad504de5f48616826701bc0ee412d8b660892075c39b044210aa052c491014a0e6407541279f961f72072c6171c7213c204ec0e50139048e2f68137094104761f480ce8207) (q (ReplayFast.packedGroup 6 0x16c4021801d0cc5010e2a581e509c606e430d85e71e4100f654b8e650f2613f42c58a970292183414982d6807316140fd8964806f185c08e80238bd203aa00dc01b0296270200dc00f0a16161c05682c6802b01c415b400d806e008c113400b9cce05ea003c6630007137403882d10c35000600d8c3901f600545d3800718ee000c05b8001001631c40068c728007037411c8c75047a001c63b845b002a2e9c00d8c3901f62cd40808c6b008a00e4637800309a6010c600831718da0abc01e4045813a1be200dc015174e08e463a800718ee116c001823d01ba069c00d8c6d062e300401c8c6f0086134c37c865b021606ca021c00718ee031c2538e5118e100e62288dc90091006e0038c77034e08e463a81c900060374061801b03a2074c1d88c6b01fa07cc08d814c8037001c63b81a7047231d422d866f0dee135200ac23918ea001c63b845b000608f407980f701ea2cd46358c3900ca005418b8c6d0762074c084866e802b03d461c80f301ba30040f981a90ce2355c0734007800608f411c80dd007230e4023800718de011459a801b008618ec33981d1000e31bc11e82390072011400d8b35008618fc375863b0ce6000c61c804718ea037400a8ba701ee31ac07881d518f20ec411b4015800e31bc11e82390072011400d8b35008618d4364805f1872000c63a80c302fa00546178c73023e05c425784a4808b017c01c8c390006030c0798ba7008a05f47198c2e80bf001c6378039187208f411c8c7502f2017c07e80f318d62e9c22880490c921bac17d8c790c2a31b41e883b11475017e0bc800718de000c01c8c39008e08f411c80dd166a006c31c8042808b001c6378003007230e4023823d047231d406e80fd01e631ac5d384510092191c32486730dd60bec63c86151a6631b2003c003007230e4023823d047231d406e8007166a03f40798c6b174e02147168c7100d6116402f849f17c2011407780990c82042438a80bd18d9017e0c181b2808f06940d18c6d062e300200ac18300f5001e01c8c39008e30040d1807500360194001823918ea03747168c7108b201f407b8c6b01c2355c1b68c6704020054045808718e630bc08f8006802b01d401c8c391c5a31c403e80f718d601940238c01034608e463a8459003603846ab801500ea00e461c8e2d18e201f407b8c6b047231d422c801b00ca03b431a80e6808f000c08d8d1c803700e400185ef0bd6030c00d81f28073000c2f785eb018603ec59a806718de00e400d809b180100e60338c6f017e031c062866d18d6030c3338ba701f62cd400185eb0be208f411c8c7505ba18d46af8047089a31cc1f083151aba30bc2b180ef0e7606045f0811500be00e4150820118b639fc6334047847a0b7431b8643000603143fb804704fe0432033c0c3018a031c3338ba701f62cd405f866d18d6000c033827f050e04361418c5b18ce07dc13a4067847231d4228806681df000c2f585f1018a09fc1418f8d18cd039e59a80e1847a360205ec2b101dd026e0ab81b2807b2cd401e8085047a03746c8407b82262f82001c003047231d406e807b18e201ac22c8119174e026c07e8c6b017a31bc22880e118da171c07386e91a760d7430a842881c303ec61c80fd18d6021411e823918ea037415781a50b8e364a05ec09b01f630e407e8c6b02322e9c042823918ea01ec638845900d6000c06e80c701c2113463983e11f160c542578c2f093e06845f082d9021a19ac63c80bd036a0a6a070c09b01fa31ac08c8ba7047231d403d8c7108b208f406e80e118b6011c32486eb0b8e1212070c09b01fa31ac11e823918ea006428d85c70bb6087204dc119174e01ec6388b35013608e463a8459047a037416d81890c7d026e08c8b35174e08f404e8003023202fc06380c500f631c403e8c390cda31ac3748119174e08e463a8003089a31cc25c823d01e231e42ef866480fb2e9c59a823918ea116411e80dd0392026c03e86710dd2051c637848301c211346178c0f18e5051e0c28b188233000c11e80f301ea2cd461c807d1b0208e463a800300f603d461c80f718d618d431e86db0d3a046458a8c6d0c2a31e421484a2823303dc63582390b8e31d2084c393076203b41e88808802b005463680ef8c2a31e203ecc3904622cd203dc07d00f62e9a03ec0c7000638b4637823d047231d406e845101de31ac08080fd166a01f408c8c790212183c6b3411988ba088a084cc6f047231d42288003047a037429984b918e6115c241407d98721ba43738d570c8601f40cd40ef800608e463a80c7047a0b4c2e38df502d2087429c85d880cf08f40b9871c800731dc0018c7100f62e9c0338c3901f600340058c72801b03ec59a803d001a08e463a845b047a28ac0808c6b01f62cd4042806b047231d422d823d01ba031c0618451036a31bc63383e10556110c2b180ef1a8e1a2c32687e3035a30047f28c2e81df0a0c155806b04da39fc0f38c5b0d9602740e781ad036230bc08c8c0080cf0214035823918ea116c11e80dd034e019c0778d3d01362cd407e85c718d5019e006823918ea116c11e8109166a03f463582ab18ce019c37486e71a761b7432181c518e60f6c2268f57028e10cc2538c2f095e05dc60041c5847231d40da804718b607d411a41b588a211241f08c6e821308e463a845b047a037404d86e908a6) (ReplayFast.packedGroup 6 0x400184dd005607fc00385f10045001e0e3800303fe137401586030399000626e86930006137401581510c0600040ff8007039a2f241ab8ae6800f000c00081ff09ba00ac301800c8003000c00084fb0c0602441db400180021244003400d800e17c40e64007800613740a8860300220e844a2400189ba000c01582c10b761d24164836b02f200640f6819301f203fc277800701ba0cf400281510c06149c00884af09221a4c24f83b70092384466a820306ae0b9400083f903862d3c1568085034e08cc696867b08ca190c5a480df18f9001e08081050e9d000e0028021000e1d3c00b800d00221d2426e802701461814209804d000607b406d80ff092218c43498869076e07c4101834c804f00440028021001a001c3a7874909ba0dd401382cf006221a402686511065009e003874f001a13740138031818618c43498869037e3e0435e8fbe804f001400883750042001c3a780170e9201340138ef901b5009e010800d000e1d3c26e80030b6e17a4011c4bf1f021282010c0070e9e005c008874909ba0d9c038861d000a17a425f89451cb606fc1ba80230852014c00786251b52137430e8367002201c42f489451cee179c0028375097e396c3a480070e9e005c0df80230852014c007857d0c161594010800d0da615d409e80448047009c16686cd01fe0aa2010c4dd06ce004430e80710bd2251473b84bf000e1d3c00b800d12ca2c1200bc4dd08d611c4327400d89ba001c3a78117001a004400b8625019618c200bc00d000e1d3c010807108e2005c32a40218e9e13742f484bf000a02c45e74017800e137430d800300e206fc04785bc801b001c3a780510022137400b85e90c0a12fc4a2814108d6063430680210886008c234800d003a1232011c0070e9e13742f484bf08d605043a486110cc236a409c400d800a004426e861d08d20d5416182cd00fe003412e4021800a004426e86250ade167430e846906aa388c166837504c1005e003874f09ba000c0388471092212fc4a28141031a023c072856f0c19001e3a484dd002e00840ef8187128a130c2f48003007e001a010c4dd002e045c0088021045a17a40f4402189ba005c0518e690c61005e3a480170c0a008400381528043005c02e8366802f004400b862f09ba00840dc802300e217a425f83ad01b22c22011c021037200446e240218022005c317874909ba186c30e85e90b5e16c425f89450cc6015200bc0090022137400e80230202008474f861d058a16fc230801680430a5c010402389ba1a4c26e80230c3a004403885e9128a39dc4b28b0501b20832011c01d0e9211dc3b580230cc616f42b7801701ea0014008860d0eae0e4200bc74909ba12f400b82a51289008e23b85b7161100463a484dd006a00440f081db0d12078c2fe80db0c3618742db85e900aa2512008c035006213743a78023002201c409b861d0bd20e9c25f816f1cd200cc0218cf112ca0332008c0230e9e00d426e80370186004401580430ca900463a780370046122c0088041009e017c032855f0481019602f81fd02da0c244ce405f8aa6155c10e404f80a60f5c2aa831e8083188402080530aaa2322020c55f0aae230a01bc0230e9e00d426e87490d3617a44a2803701aa16dc0214037806a1d243a780db006e00747c1403789ba00d414c800500461d3c24686bd0149008e3a784dd006e030430d861d058a041401140378ba20e243a78035006213743a48393074e0a641d2857501f207b4008819902c2127c01b82c10c1a01046b28521040e003c029804f1aa2273c64d89a2809f28842aa8a388083161c0044037838e00d426e801103da1eb43088cb5076e15bc02740358062137406c80c701ae00d43a7846b08e200dc2fe403582d6035c06380d909ba1eb40f085fd08ee00fc30e85e903d20efc1e0801f199e0aa2018c4dd070e2f0c02f8035008212fc018843d000a0292018c0350e920e1c2ce8030806b0e1c5e185d10626137424884bf1a221eb401a801103da3b2c0c5404f9f96110a01ac0af026900c626e805f008212fc1c38443006a05bc7ae80c3006215dc02740418bd21264020861a80bf13744a284c3026e125c23b8ecb0885017627284770d25011e1038132808b1244260886918522d7200ac893002a01144484015803a223400a8047111d0056301805d0b66005202ec00f1125011e2a78892808b157c4434043827638aa00ec01d0922010c25f84db09be3c4436884e91add010e2c58b51008600f46ae8bcf09e1007602f8065000a011c0228043007a162c0c8801d00ea0a8c1c4838f0c96059c035806718fe063c5a58c5100f6056424f8c0d0a4a1474088805d0d71019e151838f0b16019c03d849f024501ee57e8e7b161a06547898d430a4901d6032803a80d706ec1ba40678126231a032c03d001d017e022804309e1012630d83170be5011e02280430b16020469a865109e101162c584e90bb6174c23e84e3003a1b42021c58b09de00742e984eb0086076433040438b1613bc2ed8043054600f414882b505f200141c8404389de011402183c9000a3e7c01e810106ea0b9c02382ef1e42179c27984eb012e16bc2c986630c361f1c43a880503820e4c0a2404781460792022cd370b16147c69a8501194616b412f40438086011469a8d6f0ca2098a022c3c50545010e2c585d50b5e))) (q (q (ReplayFast.packedGroup 6 0x6c01289651d463a8458580c51c4d00962c384fd05960004018401b8eee001a00bc02d000d005610b80068027025c003c14b0012001c4ed8005131e0c0c007801714a222740a1855714aa35640964007800e00041374007800a001c4d88015006a261a003c5fb0012001c007805b0c121cbc351800100160c0c00d888312da123c3948013072604b44b9401b8012003c37685fb0c121ce436387310d661cbc000800b0b2e006c5148021091e004c517401b8002202a00cc555002d002e0058019003a003c3a6801b004a195c561402580321574021401b8032155c021400b8032003c00c80050036002c56289b9004a25bc0348044804b016c01240219f56059200dc0190036002c03489fc8017002c00c401b80320014021855f003204844dc401980360064563802500860d0c2ad8ace8037005c5508019158e0fdc00289bb12e2082451683050e06156c2a88acd159e06f402940198032163c65b8024803300a45668005137625c4516801d159e006c529802113fe010c42d8077018e00643028049025900a600289bb12e228b400e8acf0036294c01089ff05aa010c0838207076a006200dc01d159e216c01281b7003600a47c180f9023900a64b88a2d159a099c6dd802503c22a840218481000a26ec793811d018a03dc13c80c11682310c1c9821f02b60032010c2d5072a3f4c2988c37040e00845634025804a21f426688af004b005c01d8025029e04a405980470a91009601289270aba157c0078921005e2492012c9270aae248a010c097152e2b32005c55f002d001e0078133004a162400585a70e9a001c03185e71dd9002e09980050042081c293800a804b0084293803304ee043a010c33d001e05940a58420803315542af805280171bb40054017802e003c00c803d0b0e005c10e802104fe00b402f8001015a12ec01f4021802e025c0008043043206ba00bca6b09920004540401399ea1a8c18185ff02860d1429784ac80231a7c5f640098026085c00880130002001404b82210012161c27e802902ba049c0fc80950809002611087610026025c008800100420e240f08059001207e400b4021802600041108097040e001410586ed0425005e0028cb50cba146c28b84a11d7a3b32008c011002e004c04b801d0c0600041c481b70c1a016401285f5015239cc68886130181004600980050042004c0008011080a003a008c013012e00047508eeb03ea0b2c1d285870021005e009803903c2004c0028017004302c463140178026025c000860d077600b400b8793001d0046008861c80270134009805b001d004e02681e10736004c1d3802b09c6029c0104013809e01340008013023a033c07c8d110c26031c6dd809f000a07bc7b7812a802707841cd80c10026138401b404f809a0e8c126404d8002052c0ee40138712004c1e680830d75012e5f68d6913a5001e2ea861906ee185a001c007000501262d987a31f520d5c0e540438086087400e8018808b30244fe4043807e2a0410b8018808301e4650403f808200fc5408955147e285c16a8043040e14c403489e08087083c5404041950202e400c83890072183201fc005133100de30e804d09e1008668881e100260414046848c803707847c78155019d00260f083890bd217c40bf8009016a015a004c49503c20e2424e8175032d001e0048006801b000472f4009806e01a401b801b001200fc361804100420ecc1c980431002169c357800d0516153c3fc4043806e006c02083af0aa6059414540218082006c01b82d300c6200416a85590f322cbc3fc4009807e1aac02080370036022402185fb06821ac411482d3001200140318fa90f82154c1454009811200dc00d8043194a1ad4010803f0bf61ac416986ab068208a402080631f520022021c0050f562bdc35b86910112021c59e8207006e021404b87db0266156457987e506861e5201fc005007e1ebc04386b300360f0c01f80430f5500fe3598af7006e1a840248bed00d21f2200dc01b006e182401b8069006e17ec00087d909921f4a01cc587001d006e01c8731008a006c00286b3007e052c01b401b8e62006c400858b19ba00dc04b87990d1a021404483648037001439886b315ee007400d40458072010c3988045009600dc0a5804f1d962182027c037042e0112025c70d011602242b6859505ea17842f1828b0b261bc435980870116022430187b10c32133c1c984b7070600043fa4045806e052c39886b3010e011402587db0f4208143fc404b806e025c10380050d66012c3c88af70f31012e346808501120a32022c037029601143d087a50f2a025c39886a1040e20d45f68790808b012c002804480971cc43468089010a0a34024c2070d662bdc01b814b012e1fe2022c03702961cc4346808501121eec1b28097006d010e0348036807f2c0c3dd4039807e1cc43598005007101060078036807f00dc65480690f9900e63d98af70fd900de01b800110b100de264883e806b050c18340338176003a018c57d08061602015c1d70025009e12b815f0d55008e0028374804333cc10a8bec8037006c4e7401781a6111a008c5e701d1003601c8a96800f082427b830504ce35a459e87030d4a1a7c02586910e22353c57982890ad215b46f580e30302113c15e8463035634a2001c2670d82086c0ce869e8003000403780028003) (ReplayFast.packedGroup 4 0x81c00b8031002a0ed400840138012004a001c0050005004e0108011803200da005c0130045001e0038024801300441b8800b000a0034007802503c20e2406083930011004600585c30049002e01a82f705d60be401d80ab1ce6004400f800a80770bdc17c802500220844005c00b003a003a004c4c9001100d665a80248053132449e4027802600a200ec4af1a0900460038102801703240aa4003802600ba000c035003a0054008801b09ee004c000800b000a009c017893d005a008c0018023091e082427b80310c023cdc34f804a806b0d0c012c0010069004600e801500223d1c09f8073006e13d402d800500260004005802f005a00ac0128031091e008c1818db102c60e543b4401180260004005801d002a0014017802d01a224f42478031041201b430180371f7a004201cc60100c1005e0178209127900260048016802b002400a400d8012003201bc00900a500d6004803a806700244204031801227ca017c009135d00b60048a9880570024527402980122ac2013c00910750096004891a80470024513401b80120004722400980d20022003cbc505d603041c981e1045e00141c48007001a000400584c9002f2a6451389f3004e26ba00ac001084d004e00084c90015003e000800a801300240118015000e003c009801707f6)) (q (ReplayFast.packedGroup 2 0xc00380030026006c0078009002a132427b800f000a002c019802f00560c14012838f0c1a00b4006848f007200c40518011024a04c4360801d0d4e067c01b819303be02846c140118022064c3af401183be210a004c5bf0049000e0098009001e00a4001801b0016099c182800f000a13240158041025e) (ReplayFast.packedGroup 0 0xc00080268007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26445 : (runProg 6 (evenMask 217) (s26445,get4 s26445 0) p26445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4411 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),Z5494,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z7217 u28 28),Z1765,Z1765⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4772 u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1077,(R (R Z5685 u100 100) u124 124),Z1077,Z1077⟩,⟨Z2042,Z7654,Z2042,Z2042⟩,Z3505⟩,⟨⟨(R u71 Z368 71),Z4983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z6739,Z1235,Z1235⟩,(R u121 Z2542 121),Z3775⟩,⟨⟨Z657,Z5322,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z6901,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2770 u125 125),(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4491 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R (R (R Z5530 u93 93) u100 100) u124 124),Z907,Z907⟩,⟨Z1825,Z7298,Z1825,Z1825⟩,Z3318⟩,⟨⟨Z287,(R (R (R Z4840 u76 76) u100 100) u107 107),Z287,Z287⟩,⟨Z1125,(R (R Z5730 u102 102) u124 124),Z1125,Z1125⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3564⟩,⟨⟨(R u65 Z431 65),Z5030,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,Z6761,Z1315,Z1315⟩,(R (R Z2610 u116 116) u122 122),Z3829⟩,⟨⟨(R u7 Z707 7),(R Z5360 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),Z6941,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2850 u63 63),Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4548 u102 102) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5592 u100 100),Z958,Z958⟩,⟨(R Z1919 u102 102),(R Z7424 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R (R Z4892 u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5814 u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u110 110) u125 125),Z3614⟩,⟨⟨Z500,Z5205,Z500,Z500⟩,⟨(R Z1363 u28 28),Z6824,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2660 u116 116),Z3881⟩,⟨⟨(R u71 Z746 71),Z5405,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z7046,Z1640,Z1640⟩,(R u52 Z2884 52),Z4303⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4679,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5655 u100 100) u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z7513,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430⟩,⟨⟨(R u7 Z336 7),Z4949,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R Z5866 u124 124),Z1210,Z1210⟩,(R u127 (R u112 Z2435 112) 127),Z3666⟩,⟨⟨Z599,(R (R Z5259 u102 102) u107 107),Z599,Z599⟩,⟨Z1388,Z6875,Z1388,Z1388⟩,(R u52 (R Z2689 u20 20) 52),(R Z4020 u76 76)⟩,⟨⟨(R u112 Z800 112),(R Z5446 u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1692 65),(R Z7097 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2945 57),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4423 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5500,Z882,Z882⟩,⟨Z1790,(R Z7249 u28 28),Z1790,Z1790⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4788 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5696 u100 100) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 Z2064 112),(R Z7694 u28 28),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3522⟩,⟨⟨Z387,(R Z4994 u100 100),Z387,Z387⟩,⟨(R u57 Z1250 57),Z6745,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2550 121),Z3800⟩,⟨⟨Z681,(R Z5335 u93 93),Z681,Z681⟩,⟨(R u126 Z1542 126),Z6919,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2807 126),Z4104⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4502 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5553 u93 93) u107 107),Z917,Z917⟩,⟨(R u52 Z1834 52),Z7308,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3326⟩,⟨⟨(R Z296 u102 102),(R (R Z4845 u76 76) u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1129,(R Z5743 u102 102),Z1129,Z1129⟩,(R Z2210 u44 44),Z3572⟩,⟨⟨Z452,Z5042,Z452,Z452⟩,⟨Z1320,Z6780,Z1320,Z1320⟩,(R u52 Z2619 52),Z3837⟩,⟨⟨(R u7 Z716 7),(R Z5368 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),Z6971,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2856 127),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4603 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5596 u100 100) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1923,Z7443,Z1923,Z1923⟩,Z3380⟩,⟨⟨(R u71 Z324 71),(R (R Z4901 u76 76) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5829,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 (R u46 Z2356 46) 62),Z3620⟩,⟨⟨Z519,Z5219,Z519,Z519⟩,⟨Z1369,(R Z6841 u28 28),Z1369,Z1369⟩,(R Z2664 u116 116),(R Z3966 u124 124)⟩,⟨⟨Z758,(R Z5410 u124 124),Z758,Z758⟩,⟨Z1649,Z7059,Z1649,Z1649⟩,(R (R Z2902 u54 54) u64 64),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4695,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z5660 u100 100) u102 102),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z7572,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445⟩,⟨⟨(R u7 Z340 7),Z4960,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z6715,Z1217,Z1217⟩,(R u112 (R u108 Z2485 108) 112),Z3691⟩,⟨⟨Z625,(R Z5265 u102 102),Z625,Z625⟩,⟨Z1392,Z6887,Z1392,Z1392⟩,(R (R Z2741 u54 54) u61 61),(R Z4036 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5452 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z7111,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2956 121),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4464 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),(R Z5518 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R Z7254 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4796 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5702 u100 100),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7743 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3531⟩,⟨⟨(R u65 Z415 65),(R Z4999 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z6751,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u52 Z2576 52),Z3806⟩,⟨⟨Z692,Z5347,Z692,Z692⟩,⟨(R Z1547 u93 93),Z6923,(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R Z2821 u102 102),Z4191⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4524 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5574 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,Z7332,Z1879,Z1879⟩,Z3339⟩,⟨⟨(R u7 Z305 7),(R (R Z4853 u76 76) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R (R Z5750 u102 102) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u46 Z2299 46),Z3589⟩,⟨⟨(R u106 Z473 106),Z5048,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1331,Z6788,Z1331,Z1331⟩,Z2632,Z3859⟩,⟨⟨(R u7 Z723 7),(R Z5384 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z6995 u28 28),Z1614,Z1614⟩,(R u127 Z2860 127),(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4631,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z5619 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z7447 u28 28),Z1937,Z1937⟩,Z3386⟩,⟨⟨(R u71 Z328 71),Z4932,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5853,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2412,Z3644⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5247 u100 100) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1375,Z6849,Z1375,Z1375⟩,(R u52 Z2669 52),(R Z3984 u76 76)⟩,⟨⟨(R Z780 u48 48),(R (R Z5419 u93 93) u100 100),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1657 u128 128),Z7070,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2920,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4703 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R (R Z5675 u100 100) u107 107),Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z7590 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3471⟩,⟨⟨(R u7 Z344 7),(R (R Z4967 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z6723,Z1222,Z1222⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3735⟩,⟨⟨Z647,(R Z5290 u124 124),Z647,Z647⟩,⟨(R u84 Z1425 84),(R Z6891 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2755,Z4056⟩,⟨⟨(R u1 Z827 1),(R Z5461 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R Z7130 u28 28),Z1706,Z1706⟩,(R u121 Z2963 121),(R (R Z4376 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4482 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z5526 u93 93) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z7293,Z1819,Z1819⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z268,(R (R (R Z4824 u76 76) u93 93) u124 124),Z268,Z268⟩,⟨Z1118,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z7777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547⟩,⟨⟨(R u65 Z424 65),(R Z5009 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6756,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2596,Z3822⟩,⟨⟨(R Z702 u110 110),(R Z5355 u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1558,(R Z6936 u28 28),Z1558,Z1558⟩,Z2832,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4544 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R (R Z5584 u93 93) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1908,(R Z7413 u28 28),Z1908,Z1908⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R Z4877 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5804 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2332,Z3596⟩,⟨⟨(R u106 Z485 106),(R Z5054 u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1339 u122 122),Z6811,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2656,Z3864⟩,⟨⟨(R u71 Z739 71),Z5394,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,Z7038,Z1633,Z1633⟩,(R u127 Z2868 127),Z4284⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4643 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5644,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),Z7469,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422⟩,⟨⟨(R u71 Z332 71),(R Z4941 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5858 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2427 u63 63),Z3651⟩,⟨⟨Z551,(R Z5253 u100 100),Z551,Z551⟩,⟨Z1379,Z6863,Z1379,Z1379⟩,(R u52 Z2677 52),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u112 Z788 112),(R Z5431 u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1666 1),Z7075,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2929 u116 116) u128 128),Z4339⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4724 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1073 u93 93),(R Z5681 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2021 71),(R Z7596 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3498⟩,⟨⟨(R u71 Z364 71),(R Z4976 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),Z6733,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2518 57),Z3753⟩,⟨⟨Z652,Z5304,Z652,Z652⟩,⟨Z1461,Z6895,Z1461,Z1461⟩,Z2764,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5482,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z7190,Z1735,Z1735⟩,(R u57 Z3021 57),(R Z4399 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4412 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5495,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z7232,Z1773,Z1773⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z194,(R Z4778 u76 76),Z194,Z194⟩,⟨Z1079,(R Z5693 u100 100),Z1079,Z1079⟩,⟨(R Z2052 u48 48),Z7668,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3506⟩,⟨⟨(R u71 Z369 71),Z4986,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z6740,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2544 121),Z3778⟩,⟨⟨Z663,Z5324,Z663,Z663⟩,⟨(R Z1473 u61 61),(R Z6907 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2771 u125 125),Z4092⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4492 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R (R Z5534 u93 93) u102 102),Z908,Z908⟩,⟨(R u52 Z1828 52),Z7299,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3319⟩,⟨⟨Z290,(R (R Z4841 u76 76) u100 100),Z290,Z290⟩,⟨Z1126,(R Z5738 u102 102),Z1126,Z1126⟩,Z2200,Z3566⟩,⟨⟨Z436,Z5031,Z436,Z436⟩,⟨Z1316,Z6763,Z1316,Z1316⟩,(R Z2611 u122 122),Z3830⟩,⟨⟨(R u7 Z710 7),(R (R Z5361 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),Z6950,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2851 u63 63),Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4592 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5593 u100 100),Z969,Z969⟩,⟨(R Z1920 u102 102),Z7429,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R Z4895 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5823,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2345 u110 110) u125 125),Z3615⟩,⟨⟨Z503,(R Z5210 u100 100),Z503,Z503⟩,⟨(R Z1364 u28 28),(R Z6829 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2661 u116 116),(R Z3927 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5406 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,Z7054,Z1643,Z1643⟩,(R u52 Z2885 52),Z4304⟩⟩,⟨⟨⟨Z88,Z4682,Z88,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5657 u100 100) u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z7516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3437⟩,⟨⟨(R u7 Z337 7),(R Z4954 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z5869 u124 124),Z1212,Z1212⟩,(R u127 (R u112 Z2437 112) 127),Z3670⟩,⟨⟨Z609,(R Z5260 u102 102),Z609,Z609⟩,⟨Z1389,Z6884,Z1389,Z1389⟩,Z2719,(R Z4026 u76 76)⟩,⟨⟨(R u112 Z804 112),(R Z5448 u100 100),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1694 65),Z7100,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2946 57),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4428 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R Z5501 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,(R Z7250 u28 28),Z1791,Z1791⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4791 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5698 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 Z2076 112),Z7698,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R Z4996 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),Z6748,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2551 121),Z3801⟩,⟨⟨Z683,(R Z5337 u93 93),Z683,Z683⟩,⟨(R u126 Z1544 126),Z6920,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2809 126),Z4108⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4506 u100 100) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R Z5556 u93 93) u107 107),Z935,Z935⟩,⟨(R u52 Z1837 52),Z7309,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3333⟩,⟨⟨(R Z297 u102 102),(R (R Z4846 u76 76) u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5744 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2212 u44 44),Z3574⟩,⟨⟨Z454,Z5044,Z454,Z454⟩,⟨Z1322,(R Z6783 u28 28),Z1322,Z1322⟩,(R u52 Z2620 52),Z3841⟩,⟨⟨(R u7 Z719 7),(R Z5369 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),Z6976,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2857,Z4255⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4610 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),(R Z5600 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,(R Z7444 u28 28),Z1925,Z1925⟩,Z3382⟩,⟨⟨(R u71 Z325 71),(R Z4925 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5830 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 (R u46 Z2358 46) 62),Z3632⟩,⟨⟨(R Z540 u76 76),(R (R Z5223 u93 93) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R Z6842 u28 28),Z1370,Z1370⟩,Z2665,(R Z3974 u76 76)⟩,⟨⟨Z769,Z5412,Z769,Z769⟩,⟨(R Z1654 u128 128),Z7061,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2907,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4698,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z7578 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3446⟩,⟨⟨(R u7 Z341 7),Z4961,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z6716,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 (R u108 Z2487 108) 112),Z3696⟩,⟨⟨Z629,(R (R Z5266 u102 102) u124 124),Z629,Z629⟩,⟨Z1393,Z6888,Z1393,Z1393⟩,(R (R Z2743 u54 54) u61 61),(R Z4038 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5456 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),(R Z7118 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2957 121),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4470 u100 100) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5521 u93 93) u100 100) u102 102),Z897,Z897⟩,⟨(R (R Z1815 u100 100) u107 107),Z7265,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4797 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R (R Z5703 u100 100) u124 124),Z1107,Z1107⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7749 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R (R Z5000 u100 100) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z6752,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2585 u54 54) u58 58),Z3809⟩,⟨⟨Z695,Z5349,Z695,Z695⟩,⟨Z1553,Z6924,Z1553,Z1553⟩,Z2825,Z4192⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4532 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5575 u93 93) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z7334,Z1893,Z1893⟩,Z3341⟩,⟨⟨(R u7 Z306 7),(R (R Z4854 u76 76) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5790 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u46 Z2304 46),Z3591⟩,⟨⟨(R u106 Z476 106),(R Z5049 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1336 u122 122),Z6790,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2651,Z3860⟩,⟨⟨(R u7 Z725 7),(R Z5387 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6996 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u127 Z2862 127),Z4263⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5630 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1939 46),(R Z7448 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3388⟩,⟨⟨(R u71 Z329 71),Z4934,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,Z5854,Z1182,Z1182⟩,(R Z2423 u48 48),Z3645⟩,⟨⟨(R Z545 u107 107),(R (R Z5249 u100 100) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1376,Z6856,Z1376,Z1376⟩,(R u52 Z2671 52),(R Z3988 u76 76)⟩,⟨⟨(R Z782 u48 48),(R (R Z5420 u93 93) u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1658 u128 128),(R Z7072 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R Z2925 u116 116) u128 128),(R Z4327 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R (R Z5676 u100 100) u107 107),Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R Z7591 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3472⟩,⟨⟨(R u71 Z361 71),(R (R Z4968 u93 93) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z6724,Z1223,Z1223⟩,Z2507,Z3738⟩,⟨⟨(R Z649 u93 93),Z5298,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1431 84),Z6892,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2757,Z4060⟩,⟨⟨(R u65 Z840 65),(R (R Z5462 u102 102) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z7153,Z1712,Z1712⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4380 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4484 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5527 u93 93) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1821 52),Z7295,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z269,(R (R Z4826 u76 76) u100 100),Z269,Z269⟩,⟨Z1121,(R Z5726 u102 102),Z1121,Z1121⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7798,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3548⟩,⟨⟨(R u65 Z427 65),(R (R Z5010 u102 102) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6757,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2605,Z3823⟩,⟨⟨(R Z703 u110 110),(R Z5357 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1564,Z6937,Z1564,Z1564⟩,Z2838,(R Z4200 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4545 u102 102) u124 124),Z35,Z35⟩,⟨(R u84 Z948 84),(R (R Z5587 u100 100) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,Z7416,Z1909,Z1909⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R Z4878 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5808 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2334,Z3609⟩,⟨⟨(R u106 Z486 106),(R Z5196 u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1340 u122 122),Z6813,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2657,Z3866⟩,⟨⟨(R u71 Z740 71),(R Z5395 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,Z7041,Z1635,Z1635⟩,(R u127 Z2869 127),Z4291⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4644 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5645 u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7491 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425⟩,⟨⟨(R u71 Z333 71),Z4944,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z5860 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u112 Z2429 112),Z3661⟩,⟨⟨Z557,(R Z5254 u100 100),Z557,Z557⟩,⟨Z1384,Z6864,Z1384,Z1384⟩,(R u52 Z2678 52),(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u112 Z794 112),Z5437,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u1 Z1672 1),Z7077,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2930 u116 116) u128 128),Z4347⟩⟩,⟨⟨⟨Z163,(R (R Z4739 u76 76) u100 100),Z163,Z163⟩,⟨(R Z1074 u93 93),(R Z5682 u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2022 71),Z7613,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3500⟩,⟨⟨(R u71 Z365 71),(R (R Z4977 u93 93) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),Z6735,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2535 121),Z3754⟩,⟨⟨Z653,(R Z5305 u124 124),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),Z6896,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2766 u125 125),(R Z4074 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5483,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),(R Z7192 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z3022 57),(R Z4400 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4416 u93 93) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5496,Z859,Z859⟩,⟨Z1787,Z7235,Z1787,Z1787⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4782 u76 76) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5694 u100 100),Z1082,Z1082⟩,⟨Z2053,(R Z7689 u28 28),Z2053,Z2053⟩,Z3517⟩,⟨⟨(R u71 Z370 71),(R (R Z4991 u100 100) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z6741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨(R u46 Z667 46),(R (R Z5328 u93 93) u100 100),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1539 126),Z6917,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2800 126),Z4100⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4494 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,(R (R Z5537 u93 93) u102 102),Z910,Z910⟩,⟨(R u52 Z1830 52),Z7300,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z3322⟩,⟨⟨Z294,(R (R Z4843 u76 76) u100 100),Z294,Z294⟩,⟨Z1127,(R Z5740 u102 102),Z1127,Z1127⟩,Z2206,Z3568⟩,⟨⟨Z440,Z5033,Z440,Z440⟩,⟨Z1317,Z6764,Z1317,Z1317⟩,(R (R Z2612 u116 116) u122 122),Z3833⟩,⟨⟨(R u7 Z713 7),(R Z5365 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z6953,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2852,Z4239⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4598 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5594 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1921 u102 102),Z7437,(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R Z4896 u76 76) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5825,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u110 110) u125 125),Z3616⟩,⟨⟨Z514,(R Z5211 u102 102),Z514,Z514⟩,⟨(R Z1365 u28 28),Z6832,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2662 u116 116),(R Z3939 u107 107)⟩,⟨⟨(R u71 Z749 71),Z5408,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1644,Z7056,Z1644,Z1644⟩,Z2888,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4686 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5658 u100 100) u102 102),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z7547,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441⟩,⟨⟨(R u7 Z338 7),(R Z4955 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z6713,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u127 Z2441 127),Z3689⟩,⟨⟨Z620,(R Z5262 u102 102),Z620,Z620⟩,⟨Z1390,Z6885,Z1390,Z1390⟩,Z2735,(R Z4028 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5449 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1695 65),Z7107,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4440,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),Z5503,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1803,(R Z7251 u28 28),Z1803,Z1803⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4793 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5699 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7713,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3528⟩,⟨⟨(R u1 Z392 1),(R Z4997 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z6749,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2556,Z3803⟩,⟨⟨Z684,(R Z5340 u100 100),Z684,Z684⟩,⟨(R u126 Z1545 126),Z6921,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2813 126),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4508 u100 100) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z5564 u93 93) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z7320,Z1871,Z1871⟩,Z3335⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5745 u102 102) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2213 u44 44),Z3575⟩,⟨⟨(R Z462 u42 42),(R Z5045 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1326,Z6785,Z1326,Z1326⟩,(R u52 Z2623 52),Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5370 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u93 93),(R Z6993 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2858,Z4256⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4614 u107 107) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5603 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,(R Z7445 u28 28),Z1928,Z1928⟩,Z3384⟩,⟨⟨(R u71 Z326 71),(R Z4926 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5833 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 (R u46 Z2368 46) 62),Z3633⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5232 u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1372,(R Z6843 u28 28),Z1372,Z1372⟩,(R u52 Z2667 52),(R Z3976 u76 76)⟩,⟨⟨Z770,(R Z5413 u124 124),Z770,Z770⟩,⟨(R Z1655 u128 128),Z7062,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2908,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4699,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R Z5672 u100 100) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z7588 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3447⟩,⟨⟨(R u7 Z342 7),Z4963,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z6719,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u112 Z2489 112),Z3716⟩,⟨⟨Z632,(R Z5279 u107 107),Z632,Z632⟩,⟨Z1421,Z6889,Z1421,Z1421⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u1 Z821 1),(R Z5458 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1703 65),Z7119,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2961 121),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4472 u100 100) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7273,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u127 Z3257 127)⟩,⟨⟨Z262,(R (R Z4801 u76 76) u100 100),Z262,Z262⟩,⟨Z1108,(R (R Z5705 u100 100) u124 124),Z1108,Z1108⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7753 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),(R Z5006 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z6753,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2592,Z3818⟩,⟨⟨(R Z700 u110 110),(R (R Z5352 u100 100) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1554,Z6925,Z1554,Z1554⟩,Z2826,Z4195⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4535 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5578 u93 93),Z943,Z943⟩,⟨Z1894,Z7378,Z1894,Z1894⟩,Z3351⟩,⟨⟨(R u7 Z308 7),(R (R Z4856 u76 76) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5791 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2310,Z3593⟩,⟨⟨Z483,Z5051,Z483,Z483⟩,⟨(R Z1337 u122 122),(R Z6808 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2652,Z3861⟩,⟨⟨(R u71 Z733 71),Z5391,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7017,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u127 Z2865 127),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4636,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5638,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z7450 u28 28),Z1977,Z1977⟩,Z3390⟩,⟨⟨(R u71 Z330 71),(R Z4935 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5855 u124 124),Z1197,Z1197⟩,(R (R Z2425 u48 48) u63 63),Z3647⟩,⟨⟨Z547,(R Z5250 u100 100),Z547,Z547⟩,⟨Z1377,Z6858,Z1377,Z1377⟩,(R u52 Z2672 52),(R Z3992 u76 76)⟩,⟨⟨(R Z783 u48 48),(R Z5425 u93 93),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1659,Z7073,Z1659,Z1659⟩,(R (R Z2926 u116 116) u128 128),(R Z4328 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4716 u124 124),Z141,Z141⟩,⟨(R Z1070 u93 93),(R (R Z5677 u100 100) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),(R Z7592 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3489⟩,⟨⟨(R u71 Z362 71),(R Z4971 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z6731,Z1224,Z1224⟩,(R u57 Z2509 57),Z3741⟩,⟨⟨(R Z650 u93 93),Z5300,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6893,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2758,Z4062⟩,⟨⟨(R u65 Z843 65),(R Z5473 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1713,Z7155,Z1713,Z1713⟩,Z3018,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4489 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R (R Z5528 u93 93) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z7296,Z1822,Z1822⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z270,(R Z4832 u76 76),Z270,Z270⟩,⟨Z1123,(R Z5727 u102 102),Z1123,Z1123⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7800,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),(R Z5023 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6758,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2607 u116 116) u122 122),Z3824⟩,⟨⟨(R Z704 u110 110),(R Z5358 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1565,Z6938,Z1565,Z1565⟩,Z2848,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4546 u102 102) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R Z5589 u100 100) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,Z7418,Z1911,Z1911⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R (R Z4881 u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5809 u107 107) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2336,Z3611⟩,⟨⟨(R Z487 u76 76),(R Z5197 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1341,Z6821,Z1341,Z1341⟩,Z2658,Z3868⟩,⟨⟨(R u71 Z742 71),Z5403,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R Z7043 u28 28),Z1637,Z1637⟩,Z2874,Z4292⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5650 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7503,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨(R Z1207 u20 20),Z5863,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u127 (R u112 Z2430 112) 127),Z3663⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5255 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1385,Z6866,Z1385,Z1385⟩,(R u52 Z2680 52),(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z798,(R (R Z5443 u100 100) u102 102),Z798,Z798⟩,⟨(R u1 Z1675 1),Z7083,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2939 57),Z4348⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4743 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1075 u93 93),(R Z5683 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),(R Z7645 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3501⟩,⟨⟨(R u71 Z366 71),(R Z4979 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z6736,Z1228,Z1228⟩,(R u121 Z2538 121),Z3756⟩,⟨⟨Z654,(R Z5315 u100 100),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),Z6898,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2767 u125 125),(R Z4076 u100 100)⟩,⟨⟨(R u65 Z851 65),Z5485,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1758 106),Z7193,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z3032 57),(R Z4403 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4422 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5497 u124 124),Z864,Z864⟩,⟨Z1788,(R Z7248 u28 28),Z1788,Z1788⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4787 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5695 u100 100),Z1088,Z1088⟩,⟨(R Z2055 u48 48),(R Z7690 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3519⟩,⟨⟨Z386,(R (R Z4993 u100 100) u107 107),Z386,Z386⟩,⟨(R u57 Z1248 57),Z6743,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2548 121),Z3799⟩,⟨⟨Z679,(R Z5334 u93 93),Z679,Z679⟩,⟨(R u126 Z1541 126),Z6918,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2803 126),Z4103⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4495 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R (R (R Z5540 u93 93) u102 102) u124 124),Z915,Z915⟩,⟨Z1831,Z7302,Z1831,Z1831⟩,Z3325⟩,⟨⟨(R Z295 u102 102),(R (R Z4844 u76 76) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1128,(R (R Z5741 u102 102) u124 124),Z1128,Z1128⟩,Z2207,Z3570⟩,⟨⟨Z443,(R Z5034 u124 124),Z443,Z443⟩,⟨Z1319,Z6772,Z1319,Z1319⟩,Z2613,Z3835⟩,⟨⟨(R u7 Z714 7),(R Z5367 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),(R Z6961 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u127 Z2853 127),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),(R Z5595 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1922 u102 102),Z7438,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R (R Z4899 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5826 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2347 u125 125),Z3619⟩,⟨⟨Z515,Z5216,Z515,Z515⟩,⟨Z1368,(R Z6840 u28 28),Z1368,Z1368⟩,(R Z2663 u116 116),Z3955⟩,⟨⟨(R u71 Z751 71),Z5409,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,Z7057,Z1646,Z1646⟩,(R u52 Z2897 52),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R Z5659 u100 100) u102 102),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z7568 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨(R u7 Z339 7),Z4958,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z6714,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u127 Z2443 127),Z3690⟩,⟨⟨Z621,(R Z5263 u102 102),Z621,Z621⟩,⟨Z1391,Z6886,Z1391,Z1391⟩,(R (R Z2740 u54 54) u61 61),(R Z4030 u76 76)⟩,⟨⟨Z811,(R Z5451 u100 100),Z811,Z811⟩,⟨(R u65 Z1698 65),Z7109,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2955 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z5506 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7252 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4794 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5700 u100 100) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z7742 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3530⟩,⟨⟨(R u1 Z398 1),(R Z4998 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z6750,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2560,Z3805⟩,⟨⟨Z689,Z5346,Z689,Z689⟩,⟨(R u126 Z1546 126),(R Z6922 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2816 126),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4520 u102 102) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5572 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1874,(R Z7322 u28 28),Z1874,Z1874⟩,Z3337⟩,⟨⟨(R u7 Z304 7),(R (R Z4851 u76 76) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2295,Z3579⟩,⟨⟨Z472,Z5047,Z472,Z472⟩,⟨Z1328,Z6786,Z1328,Z1328⟩,Z2629,Z3858⟩,⟨⟨(R u7 Z722 7),(R (R Z5371 u102 102) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z6994 u28 28),Z1606,Z1606⟩,(R u127 Z2859 127),(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4628,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R Z5606 u102 102) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,(R Z7446 u28 28),Z1931,Z1931⟩,Z3385⟩,⟨⟨(R u71 Z327 71),Z4929,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5835 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z3642⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5235 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1373,(R Z6845 u28 28),Z1373,Z1373⟩,(R u52 Z2668 52),(R Z3982 u76 76)⟩,⟨⟨Z779,(R Z5415 u124 124),Z779,Z779⟩,⟨(R Z1656 u128 128),Z7068,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2914,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4702 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5674 u100 100) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z7589 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3469⟩,⟨⟨(R u7 Z343 7),(R Z4964 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),(R Z6721 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u112 (R u108 Z2498 108) 112),Z3718⟩,⟨⟨(R Z646 u93 93),Z5289,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1422 84),Z6890,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2748,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z5459 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z7128 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2962 121),(R (R Z4374 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4478 u100 100) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z5524 u93 93) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z7275,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z267,(R (R (R Z4814 u76 76) u93 93) u100 100),Z267,Z267⟩,⟨Z1109,(R (R Z5722 u102 102) u107 107),Z1109,Z1109⟩,⟨(R u121 Z2126 121),(R Z7754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546⟩,⟨⟨(R u65 Z422 65),(R Z5007 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),(R Z6754 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2593,Z3821⟩,⟨⟨(R Z701 u110 110),(R (R Z5354 u100 100) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1556,Z6934,Z1556,Z1556⟩,Z2828,Z4196⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4540 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5579 u93 93) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z7404,Z1897,Z1897⟩,Z3352⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5793 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2321 u61 61),Z3594⟩,⟨⟨(R u106 Z484 106),(R Z5052 u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1338 u122 122),Z6810,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2655,Z3863⟩,⟨⟨(R u71 Z736 71),Z5393,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7037,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u127 Z2866 127),(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4640,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z5640,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z7461,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3413⟩,⟨⟨(R u71 Z331 71),(R Z4940 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,Z5857,Z1198,Z1198⟩,(R (R Z2426 u48 48) u63 63),Z3649⟩,⟨⟨Z548,(R Z5252 u100 100),Z548,Z548⟩,⟨Z1378,Z6860,Z1378,Z1378⟩,(R u52 Z2674 52),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z787,(R Z5428 u93 93),Z787,Z787⟩,⟨(R u1 Z1663 1),Z7074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2928 u128 128),(R Z4334 u107 107)⟩⟩,⟨⟨⟨Z156,(R Z4722 u124 124),Z156,Z156⟩,⟨Z1072,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z7594 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3495⟩,⟨⟨(R u71 Z363 71),(R Z4974 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z6732,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2512 57),Z3750⟩,⟨⟨(R Z651 u93 93),(R Z5301 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1458,Z6894,Z1458,Z1458⟩,Z2761,Z4064⟩,⟨⟨(R u65 Z845 65),(R Z5475 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z7176,Z1724,Z1724⟩,(R u57 Z3020 57),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4490 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R (R Z5529 u93 93) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1824 52),(R Z7297 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z284,(R (R (R Z4838 u76 76) u100 100) u102 102),Z284,Z284⟩,⟨Z1124,(R Z5729 u102 102),Z1124,Z1124⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7824,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),(R (R Z5027 u107 107) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6759,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2608 u116 116) u122 122),Z3825⟩,⟨⟨Z705,(R Z5359 u100 100),Z705,Z705⟩,⟨Z1574,Z6939,Z1574,Z1574⟩,(R Z2849 u63 63),Z4224⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4547 u102 102) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z5590 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,Z7423,Z1914,Z1914⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R Z4891 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5811 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2342 u110 110) u125 125),Z3613⟩,⟨⟨Z499,Z5203,Z499,Z499⟩,⟨Z1358,Z6822,Z1358,Z1358⟩,Z2659,Z3875⟩,⟨⟨(R u71 Z745 71),Z5404,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z7044,Z1638,Z1638⟩,Z2878,Z4295⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z7506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),(R Z5864 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u112 Z2431 112),Z3665⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5256 u100 100) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1387,Z6868,Z1387,Z1387⟩,(R u52 Z2683 52),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u112 Z799 112),(R (R Z5445 u100 100) u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1689 65),Z7095,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2941 57),Z4350⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4745 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,(R Z5684 u100 100),Z1076,Z1076⟩,⟨Z2030,(R Z7646 u28 28),Z2030,Z2030⟩,Z3503⟩,⟨⟨(R u71 Z367 71),(R Z4980 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R Z6738 u28 28),Z1232,Z1232⟩,(R u121 Z2541 121),Z3757⟩,⟨⟨(R u46 Z656 46),Z5321,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6900,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2769 u125 125),(R Z4080 u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z5486 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7195,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z3033 57),(R Z4408 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26445 ok26445)
