import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s34686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 51129237069837) (lf 6715389547731715719196) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 116556286443604) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 7969849220534656024624) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 11476967587) (lf 85769960947740) (lf 11476967587) (lf 11476967587)) (node (lf 963883583311200390) (lf 1103469879702585366) (lf 963883583311200390) (lf 963883583311200390)) (lf 6913024067)) (node (node (lf 9731940489) (lf 1008905281637974068) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 918833287546896436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 1103512763877933126) (lf 6376005711) (lf 6376005711)) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 6862891440528599253016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 1008906380142968886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406084) (lf 7010510422517748121612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449))) (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 990879889489035404) (lf 810733701544968220) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516157) (lf 123152819322976) (lf 516157) (lf 516157)) (lf 6510338135)) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056227) (lf 819749698234925100) (lf 12148056227) (lf 12148056227)) (node (lf 1777873) (lf 1103492970118201376) (lf 1777873) (lf 1777873)) (lf 13208364209366475784230)) (node (node (lf 10134659219) (lf 954863185889493046) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 1008905279423381556) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 5903624711100845686792) (lf 16040714439) (lf 16040714439)) (lf 958565)) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 954865383100809274) (lf 3691307031) (lf 3691307031)) (node (lf 119311441649815) (lf 7969849205141493235732) (lf 119311441649815) (lf 119311441649815)) (lf 3227927))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 10671579287) (lf 837755299309240348) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (lf 53332689952801)) (node (node (lf 385035) (lf 83572212662296) (lf 385035) (lf 385035)) (node (lf 12282355879) (lf 954857687056285740) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 1103492970520854566) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458690218)) (node (node (lf 46732801187861) (lf 963886877550231636) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 7896044233139708969014) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 8781505937789120135176) (lf 15101206673) (lf 15101206673)) (lf 8121147481)) (node (node (lf 5972893705) (lf 819738703118647320) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 8265105227498765598796) (lf 450585) (lf 450585)) (node (lf 66526426882133) (lf 7674755344256643710998) (lf 66526426882133) (lf 66526426882133)) (lf 3309861))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 123705863954585) (lf 963856088875843612) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 1103512759717183496) (lf 117111747289283) (lf 117111747289283)) (lf 123709890896033)) (node (node (lf 1695879) (lf 85770967498780) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 8633895980591412068404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493409292) (lf 1103489673596534846) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16040935630)) (node (node (lf 117108525670533) (lf 117655797940235) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 8265096208204882935862) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (lf 2105568)) (node (node (lf 10404098780955983101962) (lf 963853889986805784) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911276699) (lf 8265105231896812109908) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509721) (lf 8191327234213792120864) (lf 123709622509721) (lf 123709622509721)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 85837127663781805736230924) (lf 7895981168451274506268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1008923970986836054) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 7969885257028256448574) (lf 6241755165) (lf 6241755165))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 14564335815) (lf 1103500666028621846) (lf 14564335815) (lf 14564335815)) (lf 128658095751330)) (node (node (lf 10805715081) (lf 98965107032116) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 954862083760619572) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103500669920936016) (lf 7449731147) (lf 7449731147)) (lf 2007267)) (node (node (lf 100615582834835) (lf 702645111464624152) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074901) (lf 100063612010550) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834291348) (lf 7674701295563557027852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 4228128799) (lf 810733702887145500) (lf 4228128799) (lf 4228128799)) (node (lf 499761) (lf 1053965466160939104) (lf 499761) (lf 499761)) (lf 15101321431)) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 837764095402262572) (lf 12148056197) (lf 12148056197)) (node (lf 972891882010476680) (lf 1103475378200330276) (lf 972891882010476680) (lf 972891882010476680)) (lf 1630363545429098570)) (node (node (lf 10403111059) (lf 100064618643510) (lf 10403111059) (lf 10403111059)) (node (lf 1062944631225090188) (lf 98962892423220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 7010438362724686807048) (lf 62128917192783) (lf 62128917192783)) (lf 2007221)) (node (node (lf 2214797335) (lf 8633886957998994522136) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 1008908577824047162) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 7010483406417541988374) (lf 135804653068487) (lf 135804653068487)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 14966579351) (lf 8265060165114212745244) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103469878763061256) (lf 15235342531) (lf 15235342531)) (lf 12986944728738600517664)) (node (node (lf 647215) (lf 83572212760600) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 1053936877919043628) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1103478677137915946) (lf 1679437) (lf 1679437)) (lf 15906726093)) (node (node (lf 99516071190675) (lf 116557293060180) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 8633913996089433210934) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 7674755336560062316552) (lf 5704933443) (lf 5704933443)) (lf 2105589)) (node (node (lf 88520954929289) (lf 837753101628162072) (lf 88520954929289) (lf 88520954929289)) (node (lf 991285) (lf 1008918473428697164) (lf 991285) (lf 991285)) (node (lf 66526426882073) (lf 7010510430214329516058) (lf 66526426882073) (lf 66526426882073)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 123705863905425) (lf 963856090218020892) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 1103469879031496716) (lf 117111747289221) (lf 117111747289221)) (lf 9445746397716005191888)) (node (node (lf 7600842271574581133446) (lf 810742500255236140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 8264979113515059462196) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 1103503967247908926) (lf 112713566560397) (lf 112713566560397)) (lf 16040706222)) (node (node (lf 7822122132367603810436) (lf 9329049700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 954863184077553718) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 7969660049559096819724) (lf 51133264076821) (lf 51133264076821)) (lf 3227907)) (node (node (lf 102814874558611) (lf 1008889886260592664) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 963886876006727764) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564368537) (lf 7969849213937586257956) (lf 14564368537) (lf 14564368537)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 121506572230805) (lf 774704905331245084) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911309487) (lf 1008923972329013334) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810589) (lf 7969930293024530235454) (lf 1810589) (lf 1810589))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 8338730055520019054755) (lf 8633886968994110799916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253833) (lf 1103490770692259866) (lf 14564253833) (lf 14564253833)) (lf 13134604253569890156580)) (node (node (lf 14027071633) (lf 1053941275965161483) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 954862085102796852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1103512765488545886) (lf 14027448523) (lf 14027448523)) (lf 2023635)) (node (node (lf 118209782161559) (lf 7822194189957278826520) (lf 118209782161559) (lf 118209782161559)) (node (lf 134152566751396) (lf 1053942375879884854) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232775720983) (lf 7010438369321756573716) (lf 52232775720983) (lf 52232775720983)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 6375596059) (lf 7896026204447548293148) (lf 6375596059) (lf 6375596059)) (node (lf 1441185969645944864) (lf 8053899364) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 123710025162911)) (node (node (lf 6346382602072256233604) (lf 810731504870522904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 7822338316140471222316) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094859710474) (lf 1103490771363348516) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 131407546245291)) (node (node (lf 14161240211) (lf 100064618741814) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 1053941275965571124) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 7010456377123196321800) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147479)) (node (node (lf 5972893719) (lf 7527091320773662916632) (lf 5972893719) (lf 5972893719)) (node (lf 855784546461073558) (lf 1053944575440011322) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 7969741119849947774998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 6509830175) (lf 918820093944234012) (lf 6509830175) (lf 6509830175)) (node (lf 1613893) (lf 1103478674856214536) (lf 1613893) (lf 1613893)) (lf 123710025179345)) (node (node (lf 1302673) (lf 83572212826136) (lf 1302673) (lf 1302673)) (node (lf 1450149) (lf 1053936878858616876) (lf 1450149) (lf 1450149)) (node (lf 51132458688581) (lf 1103486374122078256) (lf 51132458688581) (lf 51132458688581)) (lf 1957999)) (node (node (lf 117110136283283) (lf 116557293158484) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 7896125297933001785398) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 5534689831825006821388) (lf 1745107) (lf 1745107)) (lf 2007261)) (node (node (lf 720660063086346376) (lf 7896161310237346398232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576115755) (lf 112157031956556) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 7969741125347505913888) (lf 66526963769369) (lf 66526963769369)) (lf 3195179))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1008894837821505680) (lf 85768752889884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027664488512300269574) (lf 1103489670241091596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9445746397715736690848)) (node (node (lf 3288473613) (lf 819754097288069172) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 837768494254080052) (lf 102816082649251) (lf 102816082649251)) (node (lf 8117504253868195217548) (lf 1103492972534120516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 202317723713584)) (node (node (lf 7822230220957885309060) (lf 9329115236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 963870382661222454) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 7231799293808627335180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211)) (node (node (lf 12550660251) (lf 83569729634328) (lf 12550660251) (lf 12550660251)) (node (lf 4094124077) (lf 8634085149367948017748) (lf 4094124077) (lf 4094124077)) (node (lf 14966939803) (lf 7969849215037097885734) (lf 14966939803) (lf 14966939803)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 720662262378037388) (lf 7527082315773431414812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844192414) (lf 117655798071382) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832804045) (lf 8781623061066245931070) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932933) (lf 3441021) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528894275589) (lf 7896026213243641315372) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027366537) (lf 1103478676466827296) (lf 14027366537) (lf 14027366537)) (lf 61029808136231)) (node (node (lf 1543675923) (lf 98964099989515) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 8634040095779488186420) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 6715425574329711493144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 918836586618650682) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 7010483405318030360596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 10805829787) (lf 819740901605031964) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 128650377511014) (lf 5033746499) (lf 5033746499)) (lf 1843297)) (node (node (lf 253969) (lf 954846692946640920) (lf 253969) (lf 253969)) (node (lf 10847144912193109417990) (lf 7896161321232462676012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980291) (lf 1103503965503078436) (lf 13758980291) (lf 13758980291)) (lf 131407411962027)) (node (node (lf 29139004497941) (lf 102263642062906) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 1053941276905127988) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 7969714090555602108424) (lf 15101206735) (lf 15101206735)) (lf 974903)) (node (node (lf 5972893717) (lf 819738701776470040) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974220062870) (lf 954875277900152908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 7969849206241004863510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211553))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 6509830161) (lf 954848889755303964) (lf 6509830161) (lf 6509830161)) (node (lf 11953868503918561476612) (lf 1103492968507588616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025113761)) (node (node (lf 1433739) (lf 954848891969896476) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1103496269726875696) (lf 51132727140365) (lf 51132727140365)) (lf 7584211047)) (node (node (lf 99516071190661) (lf 116557561659476) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 8633995060882726027318) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 6124985642184786214924) (lf 14430134467) (lf 14430134467)) (lf 210014640652382)) (node (node (lf 972865490711134344) (lf 954846691403137048) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584834534455804051482) (lf 1053954470105104460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509781) (lf 7969849211738563002400) (lf 123709622509781) (lf 123709622509781)) (lf 3440941))) (node (node (node (lf 1188963496839159814) (lf 3391859) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 2617548835) (lf 1053928081826037788) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1103503963892465676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7181475939)) (node (node (lf 5435957257) (lf 918833289358835764) (lf 5435957257) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 8265060178308352278580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898083468) (lf 1103492972668338246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958563)) (node (node (lf 47832447000599) (lf 9060679792) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1008906378800791606) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 6493974566855176880140) (lf 119311307530389) (lf 119311307530389)) (lf 3178761)) (node (node (lf 18143888236565) (lf 83570937610264) (lf 18143888236565) (lf 18143888236565)) (node (lf 499741) (lf 116555749556308) (lf 499741) (lf 499741)) (node (lf 120960373571738) (lf 7969786166841337839658) (lf 120960373571738) (lf 120960373571738)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 18143888187405) (lf 6862963500321660567580) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 1053958868554301524) (lf 4228341815) (lf 4228341815)) (node (lf 6510321693) (lf 7969885249331675054128) (lf 6510321693) (lf 6510321693))) (node (node (lf 1253513) (lf 3408249) (lf 1253513) (lf 1253513)) (node (lf 12013838499) (lf 6715425585324827770924) (lf 12013838499) (lf 12013838499)) (node (lf 14027382981) (lf 1103472078725873686) (lf 14027382981) (lf 14027382981)) (lf 6913024035)) (node (node (lf 10805715085) (lf 1008905281906409524) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 918833288083767348) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103496271471706186) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 84023517546404981246148614) (lf 7526974227183351070744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 100062404050998) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 7969759128750899150860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 810733701679185948) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 123153356193888) (lf 516145) (lf 516145)) (lf 6510338079)) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517413499043) (lf 7527109346167288709164) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335753) (lf 1103496268653133856) (lf 14564335753) (lf 14564335753)) (lf 13208400238163494748198)) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 8634085131775761973300) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 7969660047360073564168) (lf 16040845519) (lf 16040845519)) (lf 958549)) (node (node (lf 18143619768341) (lf 8264952076524132401176) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 954865383637680186) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 8781505944386189901844) (lf 122609976631495) (lf 122609976631495)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 12819095707) (lf 837755299443458076) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1103463281693196296) (lf 15235326147) (lf 15235326147)) (lf 53332555800657)) (node (node (lf 385031) (lf 83571944243224) (lf 385031) (lf 385031)) (node (lf 819750800901554310) (lf 8265105209906579554348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772278987) (lf 1103500667102363686) (lf 15772278987) (lf 15772278987)) (lf 1071986469458493610)) (node (node (lf 46732801122309) (lf 963886877818667092) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 8264979114614571089974) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 7453367386077380771848) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1693419988264583256)) (node (node (lf 88520954929301) (lf 7822257240352062128152) (lf 88520954929301) (lf 88520954929301)) (node (lf 991287) (lf 963882477154910284) (lf 991287) (lf 991287)) (node (lf 48934106603545) (lf 8781623039076013375510) (lf 48934106603545) (lf 48934106603545)) (lf 3162407))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 88521223381137) (lf 963856089010061340) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295867589) (lf 666609718516678668) (lf 14295867589) (lf 14295867589)) (lf 141302345441489)) (node (node (lf 1433759) (lf 85770967580700) (lf 1433759) (lf 1433759)) (node (lf 90068884532267569981440010) (lf 819754095744565300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1103490773108179006) (lf 114912724082885) (lf 114912724082885)) (lf 16040935598)) (node (node (lf 117110136348821) (lf 117657073287254) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409680) (lf 954863183272247350) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 7305577262904345001996) (lf 48933972369477) (lf 48933972369477)) (lf 3162371)) (node (node (lf 10404224882845061103626) (lf 963853890657894424) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 963886875201421396) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 8781623044573571514400) (lf 14564384921) (lf 14564384921)) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 88521223397525) (lf 774704904525938716) (lf 88521223397525) (lf 88521223397525)) (node (lf 516143) (lf 1008923971121053782) (lf 516143) (lf 516143)) (node (lf 1843421) (lf 8781541996272953114686) (lf 1843421) (lf 1843421))) (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 1712327) (lf 1103503964563554326) (lf 1712327) (lf 1712327)) (lf 55531981545509)) (node (node (lf 11879456905) (lf 98965375467572) (lf 11879456905) (lf 11879456905)) (node (lf 33538124898341) (lf 954862083894837300) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 1103512764549021776) (lf 6375989319) (lf 6375989319)) (lf 2007251)) (node (node (lf 118207768879251) (lf 702645112806801432) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 1053942375477198902) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 7969849200743446724620) (lf 1761367) (lf 1761367)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 6375612447) (lf 6863008536317934354460) (lf 6375612447) (lf 6375612447)) (node (lf 499745) (lf 123153356292192) (lf 499745) (lf 499745)) (lf 15101321423)) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517413499013) (lf 837764095536480300) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (lf 1630363545429098538)) (node (node (lf 12013723795) (lf 100064887078966) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693858444) (lf 1053941275965554740) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 7231799291609604079624) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 48930482233367) (lf 810731503327019032) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 102261427306554) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 7969714098252183502870) (lf 122609976533143) (lf 122609976533143)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 14966841503) (lf 918820092602056732) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (lf 12986944728738600452128)) (node (node (lf 81605370723245044590002182) (lf 83570936971271) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 94566053871660) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 1103490771766001706) (lf 44535388921925) (lf 44535388921925)) (lf 15906726061)) (node (node (lf 117108257235091) (lf 116557561495636) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 837769593765707830) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 7969903241739952013320) (lf 5839151171) (lf 5839151171)) (lf 2105581)) (node (node (lf 119307817394327) (lf 7822338305145354944536) (lf 119307817394327) (lf 119307817394327)) (node (lf 991257) (lf 1008918473562914892) (lf 991257) (lf 991257)) (node (lf 66526963769429) (lf 7969849208440028119066) (lf 66526963769429) (lf 66526963769429)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 725166411895472272) (lf 1008892085149630492) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 954875284410613892) (lf 1103478675124649996) (lf 954875284410613892) (lf 954875284410613892)) (lf 8302034753247350751392)) (node (node (lf 1187857) (lf 819749699241558060) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 837768493448773684) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 1071961172771455038) (lf 130305886871693) (lf 130305886871693)) (lf 131407344681134)) (node (node (lf 7822230220957885309074) (lf 8053882887) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187619) (lf 954863184614424630) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 8191020978444014092300) (lf 48933972254741) (lf 48933972254741)) (lf 3252619)) (node (node (lf 10537361555) (lf 8634085116382599184408) (lf 10537361555) (lf 10537361555)) (node (lf 102816283967642) (lf 963886876543598676) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272217) (lf 8781505953182282924068) (lf 15101272217) (lf 15101272217)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (node (lf 88521223348365) (lf 774704905868115996) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 117655261184086) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 8191291221909447508030) (lf 15101305045) (lf 15101305045))) (node (node (lf 1663115) (lf 3375485) (lf 1663115) (lf 1663115)) (node (lf 1351717) (lf 810742498980167724) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 1103496268250480666) (lf 1630345) (lf 1630345)) (lf 1603345245796859940)) (node (node (lf 14027202705) (lf 1053941278180196404) (lf 14027202705) (lf 14027202705)) (node (lf 11068316686594672508964) (lf 8265105214304626065460) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448519) (lf 5460866824533992112136) (lf 14027448519) (lf 14027448519)) (lf 2023603)) (node (node (lf 118209782145171) (lf 7895981166252251250712) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566751380) (lf 1053942376416755766) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 7969669061156398088212) (lf 48934106488855) (lf 48934106488855)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228112407) (lf 8264961085922410414108) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 128650377511012) (lf 1597507) (lf 1597507)) (lf 14967038159)) (node (node (lf 7526974222789667537028) (lf 810731505138958360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10846928735012479320070) (lf 8265060173910305767468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 1103492970386636836) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 130307900334283)) (node (node (lf 7748434236364146507923) (lf 100064618807350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 98963563528244) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 6051252706886319079432) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121147447)) (node (node (lf 2214797333) (lf 7822239225953552613400) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974220161190) (lf 102262635364410) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 8781415873493153955862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440925))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 2214830105) (lf 7896161312436369653788) (lf 2214830105) (lf 2214830105)) (node (lf 55531042021443) (lf 1103486371437723656) (lf 55531042021443) (lf 55531042021443)) (lf 141302345490649)) (node (node (lf 1433745) (lf 810733703893778460) (lf 1433745) (lf 1433745)) (node (lf 1351817) (lf 94566053969964) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 1103489672657010736) (lf 42336231399437) (lf 42336231399437)) (lf 62129856929895)) (node (node (lf 86321931657349) (lf 116556286296071) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452263) (lf 8265060179407863906358) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 5682263784414951669772) (lf 14295916739) (lf 14295916739)) (lf 1941725)) (node (node (lf 7969714099905612644488) (lf 8265096191712208519192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576050203) (lf 1053954470105088076) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438565912) (lf 8191102054232423186464) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1008894837821472912) (lf 1053928081826021404) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106338197510) (lf 1103490769752735756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445746396616225063072)) (node (node (lf 5435957261) (lf 819754091852234763) (lf 5435957261) (lf 5435957261)) (node (lf 129204361715875) (lf 837768494790950964) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707800064226900869260) (lf 1103500669115629636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657386792661942320)) (node (node (lf 1237015) (lf 9060679782) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8634040096878999814198) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 7453160222693544607756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3449251)) (node (node (lf 12550627475) (lf 83570400722968) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 1008922872280514644) (lf 4094124061) (lf 4094124061)) (node (lf 122060556353738) (lf 8191210143922015158310) (lf 122060556353738) (lf 122060556353738)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 990879889489084564) (lf 7822230220953321111580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015844126878) (lf 1053959968602800214) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832803997) (lf 8781650082664010203198) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773132750418740527108) (lf 8264961094718503436332) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777861) (lf 855771897982861344) (lf 1777861) (lf 1777861)) (lf 65427854647335)) (node (node (lf 1812111379) (lf 98965375615028) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 963869283820683316) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7674476113383164837896) (lf 14966972619) (lf 14966972619)) (lf 1108019663920054450)) (node (node (lf 7896026202252887867526) (lf 6862999526919656341528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405351) (lf 7896161328929044070458) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215151126) (lf 7969714097152671875092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 10805829783) (lf 819740902141902876) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 128650914381926) (lf 5570617411) (lf 5570617411)) (lf 53332690051161)) (node (node (lf 385041) (lf 963853892201398296) (lf 385041) (lf 385041)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 1103512761596231716) (lf 129206375243971) (lf 129206375243971)) (lf 131407411765419)) (node (node (lf 46731190542357) (lf 102263910498362) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 98964100481076) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 8781415865796572561416) (lf 15101206733) (lf 15101206733)) (lf 7986798679)) (node (node (lf 2214797321) (lf 819738701910687768) (lf 2214797321) (lf 2214797321)) (node (lf 450613) (lf 954875278034370636) (lf 450613) (lf 450613)) (node (lf 9076798001593970114710) (lf 8781505945485701529622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87046200935750735069642768) (lf 954848890426392604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 1103496267042521096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 141302345490593)) (node (node (lf 1695883) (lf 963856091224653852) (lf 1695883) (lf 1695883)) (node (lf 32438747504683) (lf 8264961099116549947444) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094493458500) (lf 1103500667773452336) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 62129856897103)) (node (node (lf 117108257235077) (lf 1008923973335646294) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583703085) (lf 918834387058524214) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 6272559594774731063308) (lf 14430134419) (lf 14430134419)) (lf 210014640652350)) (node (node (lf 972865490711117960) (lf 954846691940007960) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11584834534455803985946) (lf 112158239932492) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384981) (lf 8191210140623480274976) (lf 14564384981) (lf 14564384981)) (lf 3457325))) (node (node (node (lf 10268778629) (lf 3424627) (lf 10268778629) (lf 10268778629)) (node (lf 2885984291) (lf 85769423994908) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 1103512759985618956) (lf 13893165251) (lf 13893165251)) (lf 6778806339)) (node (node (lf 3288604689) (lf 954862086377865268) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 918833286741590068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1103496271203270726) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 47830836371475) (lf 6346382606463792283672) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 1008906378935009334) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7010483400919983849484) (lf 117112149942421) (lf 117112149942421)) (lf 3211529)) (node (node (lf 18143888236557) (lf 1053925883742339096) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074925) (lf 116556286427220) (lf 4094074925) (lf 4094074925)) (node (lf 122059885199514) (lf 7969849217236121141290) (lf 122059885199514) (lf 122059885199514)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 85837127663781805736280084) (lf 7527046286976412385308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 1053958869091172436) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 7674728344649111994430) (lf 6241820749) (lf 6241820749))) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 15235063971) (lf 6862999537914772619308) (lf 15235063971) (lf 15235063971)) (node (lf 14564253893) (lf 1103478675795738646) (lf 14564253893) (lf 14564253893)) (lf 15772442819)) (node (node (lf 11879456909) (lf 98965107015732) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 7896161325630509187124) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1103503968053215306) (lf 5302214727) (lf 5302214727)) (lf 13651122103079349665842)) (node (node (lf 84023517546408279848181766) (lf 7822122132363240767512) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 1053942375477182518) (lf 3557187621) (lf 3557187621)) (node (lf 9002984002601856041108) (lf 7674638245168773726220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 2214846491) (lf 8633886960198017777692) (lf 2214846491) (lf 2214846491)) (node (lf 516129) (lf 1053965465221382240) (lf 516129) (lf 516129)) (lf 6376054815)) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 7822257251347178405932) (lf 12148121765) (lf 12148121765)) (node (lf 1712265) (lf 1103500666699710496) (lf 1712265) (lf 1712265)) (lf 1925227)) (node (node (lf 12013707411) (lf 1008906381149601846) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907620) (lf 1008905280094470196) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 5903633718300100444168) (lf 1712209) (lf 1712209)) (lf 958517)) (node (node (lf 1677910037) (lf 810731502521712664) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 963872581684478010) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 7674755343157132083220) (lf 122609976631447) (lf 122609976631447)) (lf 3293463))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 14966579355) (lf 837755300651417628) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1103464381204840456) (lf 13624729795) (lf 13624729795)) (lf 53332287299617)) (node (node (lf 385055) (lf 83572212678680) (lf 385055) (lf 385055)) (node (lf 11879637157) (lf 963864886311043116) (lf 11879637157) (lf 11879637157)) (node (lf 15772246211) (lf 1103503965637296166) (lf 15772246211) (lf 15772246211)) (lf 1062978719843958954)) (node (node (lf 83417800140907063963435012) (lf 1008922873824018516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 837769592960401462) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (lf 761917)) (node (node (lf 84122774184073) (lf 7896044216647034552344) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623129) (lf 963882477289128012) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769431) (lf 6493974574551758274586) (lf 66526963769431) (lf 66526963769431)) (lf 3211559))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 123705863938201) (lf 8634040082585348653084) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931077) (lf 1103463281961631756) (lf 13758931077) (lf 13758931077)) (lf 141302345441441)) (node (node (lf 1695903) (lf 85770967646236) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 819754096281436212) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323595) (lf 1103492972131467326) (lf 130306155323595) (lf 130306155323595)) (lf 131407344681134)) (node (node (lf 117110136283269) (lf 123154362990688) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 954863183406465078) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 7453151215494289850380) (lf 46734814781461) (lf 46734814781461)) (lf 3187075)) (node (node (lf 102815008792731) (lf 963853891194765336) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 963886875335639124) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272277) (lf 7969759141945038684196) (lf 15101272277) (lf 15101272277)) (lf 3424565)))) (node (node (node (node (lf 548875) (lf 3162443) (lf 548875) (lf 548875)) (node (lf 88521223397517) (lf 774704904660156444) (lf 88521223397517) (lf 88521223397517)) (node (lf 516127) (lf 8634085150467459645526) (lf 516127) (lf 516127)) (node (lf 1810645) (lf 7969903271426765963326) (lf 1810645) (lf 1810645))) (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 12013887651) (lf 810742497637990444) (lf 12013887651) (lf 12013887651)) (node (lf 14027382921) (lf 1103478676064174106) (lf 14027382921) (lf 14027382921)) (lf 1603345245797105732)) (node (node (lf 14026940553) (lf 1053941275965161479) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103503968992739416) (lf 7449731143) (lf 7449731143)) (lf 2007219)) (node (node (lf 100615985504407) (lf 6641602569237720039448) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 100063075156022) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721043) (lf 8781505939988143390732) (lf 52232775721043) (lf 52232775721043)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 2080595991) (lf 7527091322972686172188) (lf 2080595991) (lf 2080595991)) (node (lf 4094042145) (lf 128649974825060) (lf 4094042145) (lf 4094042145)) (lf 15101321375)) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 810742502000967812) (lf 837764096207568940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175202411205714526218) (lf 1103486373316771876) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1630361895557480490)) (node (node (lf 14161207443) (lf 100064618659894) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 98963563511860) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 7305586267904576503816) (lf 62127843418129) (lf 62127843418129)) (lf 991351)) (node (node (lf 1677910025) (lf 810731503863889944) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322663) (lf 102262635266106) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 7010510428015306260502) (lf 135804653068439) (lf 135804653068439)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140627843104918) (lf 918820092736274460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (lf 12986944727638820388896)) (node (node (lf 1187979) (lf 83571944390680) (lf 1187979) (lf 1187979)) (node (lf 1368201) (lf 1053936877919060012) (lf 1368201) (lf 1368201)) (node (lf 51132727140427) (lf 1103503965905731626) (lf 51132727140427) (lf 51132727140427)) (lf 15906480301)) (node (node (lf 99516339626131) (lf 116557293076564) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 837769594302578742) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 7969930263337716285448) (lf 5839151123) (lf 5839151123)) (lf 2105565)) (node (node (lf 119307280507017) (lf 8265060162915189489688) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 1008918474234003532) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 8781505947684724785178) (lf 53332287332377) (lf 53332287332377)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 8264866511433774596240) (lf 1008892085283848220) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630279) (lf 855760902866583564) (lf 1630279) (lf 1630279)) (lf 9445746397716005191840)) (node (node (lf 1140957193) (lf 94567060668460) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 837768493582991412) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1103512763341062206) (lf 114912724033677) (lf 114912724033677)) (lf 62129856716849)) (node (node (lf 7822230218758660702340) (lf 9060679780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 8781316788803793485836) (lf 51132995510293) (lf 51132995510293)) (lf 3260675)) (node (node (lf 12550643867) (lf 1008889886931681304) (lf 12550643867) (lf 12550643867)) (node (lf 499771) (lf 1008922871475208276) (lf 499771) (lf 499771)) (node (lf 1008925627905638552) (lf 7305766428382346068006) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506840682645) (lf 6715425576528734748700) (lf 121506840682645) (lf 121506840682645)) (node (lf 860289795624386718) (lf 117655798054998) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 8781587032269226901566) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 6863008545114027376684) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335813) (lf 1103503964831989786) (lf 14564335813) (lf 14564335813)) (lf 56631493189671)) (node (node (lf 7674638256168252833928) (lf 98964099989511) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11068316684945203691532) (lf 963869283015376948) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14966989007) (lf 7010393326728413020168) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 118209782210711) (lf 8264916047727113371672) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098977826827436180) (lf 100063612108854) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641470535) (lf 7010456383720266088468) (lf 52232641470535) (lf 52232641470535)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3293529) (lf 1089541) (lf 1089541)) (node (lf 6375596055) (lf 819740900799725596) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 128650914381924) (lf 4765294659) (lf 4765294659)) (lf 14967038111)) (node (node (lf 7527046280383705464964) (lf 819738704125280280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144907794593103878) (lf 918828888695078956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214411) (lf 1103496268921569316) (lf 13893214411) (lf 13893214411)) (lf 130307900137643)) (node (node (lf 1220629) (lf 100063611633675) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 98964100399156) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 6125039683181291503624) (lf 14027448525) (lf 14027448525)) (lf 974951)) (node (node (lf 1677893641) (lf 7896026202248525037592) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220161174) (lf 7896161338824648720460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 7305766419586253045782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 6509830173) (lf 8265096193911231774748) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 1103489669972656136) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179297)) (node (node (lf 1695889) (lf 819740903148535836) (lf 1695889) (lf 1695889)) (node (lf 1450121) (lf 7527091336166825705524) (lf 1450121) (lf 1450121)) (node (lf 51132727140421) (lf 1103490772168654896) (lf 51132727140421) (lf 51132727140421)) (lf 7584211051)) (node (node (lf 99516339658901) (lf 116557293224020) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 918834386253217846) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 5903624713299868942348) (lf 14295916691) (lf 14295916691)) (lf 140753864851676)) (node (node (lf 972865490711134356) (lf 954846690597830680) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 32439015923739) (lf 112157703045196) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900407449987498008) (lf 7969786161343779700768) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3375405))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1008894837687255184) (lf 85769423978524) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736550504384708614) (lf 1103496267310956556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859683)) (node (node (lf 2214731785) (lf 819754097556504628) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 7822338320538517733428) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 1103503967650562116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 202317723467824)) (node (node (lf 30238650343447) (lf 9329115238) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 963870383332311094) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 7674521151578461880332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 83570937593880) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499765) (lf 1008922872817385556) (lf 499765) (lf 499765)) (node (lf 122060556353690) (lf 8781505954281794551846) (lf 122060556353690) (lf 122060556353690)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 990879889489084556) (lf 7896017197248293535772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105015575691422) (lf 117655798153302) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 7969930297422576746566) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773348923200854310916) (lf 819749696892747820) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564237449) (lf 1103489671583268896) (lf 14564237449) (lf 14564237449)) (lf 13208400242012121219142)) (node (node (lf 1812127763) (lf 837769595577647158) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 963869284357554228) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 7969624018563054534664) (lf 16040714443) (lf 16040714443)) (lf 2007157)) (node (node (lf 7896026205551489900678) (lf 7527082313574408159256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228309031) (lf 954865382295502906) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 7453340371076686266388) (lf 122610110881991) (lf 122610110881991)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 12819112095) (lf 7527109337371195686940) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8053981286) (lf 13356277955) (lf 13356277955)) (lf 53332690018385)) (node (node (lf 647185) (lf 1008889888475185176) (lf 647185) (lf 647185)) (node (lf 11745419427) (lf 954857685714108460) (lf 11745419427) (lf 11745419427)) (node (lf 15772262603) (lf 1103478676869480486) (lf 15772262603) (lf 15772262603)) (lf 129207851638955)) (node (node (lf 46732801155093) (lf 112159246712908) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 7527109351664846848054) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 7674701293364533772296) (lf 14027432081) (lf 14027432081)) (lf 16577650871)) (node (node (lf 48930482233353) (lf 8633895965198249279512) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691421721) (lf 954875278705459276) (lf 3691421721) (lf 3691421721)) (node (lf 1777753) (lf 7453367393773962166294) (lf 1777753) (lf 1777753)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 88521357631641) (lf 954848890963263516) (lf 88521357631641) (lf 88521357631641)) (node (lf 13758931139) (lf 1103500665089097736) (lf 13758931139) (lf 13758931139)) (lf 123709890961617)) (node (node (lf 1302663) (lf 963856091493089308) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 819754094939258932) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052440094493458444) (lf 1103503966308384816) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 7449960551)) (node (node (lf 117110136316053) (lf 1008923973604081750) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 918834387595395126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728707) (lf 6493920523659648335884) (lf 1728707) (lf 1728707)) (lf 210014640521278)) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 11584825526706189451290) (lf 1053954471044661324) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441764505) (lf 8781505950983259668512) (lf 119311441764505) (lf 119311441764505)) (lf 3522861))) (node (node (node (lf 1122437) (lf 3473779) (lf 1122437) (lf 1122437)) (node (lf 2886000675) (lf 85769960865820) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 1103478675661520916) (lf 14430036163) (lf 14430036163)) (lf 6778806307)) (node (node (lf 5436088337) (lf 963869285364187188) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 918833286875807796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 1103500669249847366) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 47832447049751) (lf 6641530511643681980440) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 8634085132875273601078) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 7969714092754625363980) (lf 121510599237781) (lf 121510599237781)) (lf 3227913)) (node (node (lf 33537319477275) (lf 83570937692184) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074909) (lf 1053958868151615572) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8781505956480817807402) (lf 1810525) (lf 1810525)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 85837127663780156267462668) (lf 7822194192156302082076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 116556286525524) (lf 516155) (lf 516155)) (node (lf 6241820701) (lf 8781532989073698357310) (lf 6241820701) (lf 6241820701))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 1630405) (lf 1103489670912180246) (lf 1630405) (lf 1630405)) (lf 15772442787)) (node (node (lf 14026940557) (lf 98965375451188) (lf 14026940557) (lf 14026940557)) (node (lf 33538393350187) (lf 8265096207105371308084) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 1103512764146368586) (lf 6375989323) (lf 6375989323)) (lf 2023669)) (node (node (lf 84023517546408279781031942) (lf 8264843990133075312664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 100063075139638) (lf 3557187605) (lf 3557187605)) (node (lf 9003002017000365523092) (lf 7969786150348663422988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 2214846487) (lf 810733702350274588) (lf 2214846487) (lf 2214846487)) (node (lf 4228259873) (lf 123153356210272) (lf 4228259873) (lf 4228259873)) (lf 12913153249393488019486)) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185285) (lf 8264979109117012951084) (lf 11611185285) (lf 11611185285)) (node (lf 1777801) (lf 1103473179177041956) (lf 1777801) (lf 1777801)) (lf 61030076604459)) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907596) (lf 1008905280631341108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434573) (lf 6124994647185017716744) (lf 62127843434573) (lf 62127843434573)) (lf 2007253)) (node (node (lf 18143619768329) (lf 810731502655930392) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 963872582892437562) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 8191327227616722354196) (lf 118211661586583) (lf 118211661586583)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 12819095703) (lf 7822338307344378200092) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1103466580228128776) (lf 14161600707) (lf 14161600707)) (lf 12986944728738600517712)) (node (node (lf 647199) (lf 83571944325144) (lf 647199) (lf 647199)) (node (lf 1368229) (lf 1008900882584829996) (lf 1368229) (lf 1368229)) (node (lf 8634004080183119200394) (lf 1103512761730449446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1071985919098699946)) (node (node (lf 86321931657363) (lf 1008922874092453972) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 837769593094619190) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 7969885227341442498568) (lf 5839167571) (lf 5839167571)) (lf 208914994659388)) (node (node (lf 119307280507029) (lf 8264979098121896673304) (lf 119307280507029) (lf 119307280507029)) (node (lf 434201) (lf 963882478497087564) (lf 434201) (lf 434201)) (node (lf 53332287348761) (lf 7010483408616565243930) (lf 53332287348761) (lf 53332287348761)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3539307) (lf 1122439) (lf 1122439)) (node (lf 123705863938193) (lf 963856089681149980) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295801989) (lf 720652914045222924) (lf 14295801989) (lf 14295801989)) (lf 141302345375905)) (node (node (lf 1695919) (lf 85771236081692) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 7822257255745224917044) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1103500668712976446) (lf 114912724082829) (lf 114912724082829)) (lf 131407344681134)) (node (node (lf 6641530511650192507012) (lf 123154631426144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 8634031089679745056822) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076869) (lf 7674512144379207122956) (lf 51133264076869) (lf 51133264076869)) (lf 3195139)) (node (node (lf 10671595675) (lf 1008889886126374936) (lf 10671595675) (lf 10671595675)) (node (lf 104466155454618) (lf 8634040113371674230868) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709622493337) (lf 7969786163542802956324) (lf 123709622493337) (lf 123709622493337)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 86322065875085) (lf 8633850931400998748188) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 1008923971792142422) (lf 4228341815) (lf 4228341815)) (node (lf 1810637) (lf 8781560010671462629438) (lf 1810637) (lf 1810637))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 15235113123) (lf 810742497772208172) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 855768599447978010) (lf 1777863) (lf 1777863)) (lf 1603345245797105700)) (node (node (lf 11879587985) (lf 1053941277911760948) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350181) (lf 954862084565925940) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 1103512765085892696) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 118208171548823) (lf 6715389545532692463640) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 100063612026934) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 5903633724897170210836) (lf 52232775721031) (lf 52232775721031)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 7517028452) (lf 401441) (lf 401441)) (lf 123710025162959)) (node (node (lf 112711552966797) (lf 9060679691) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 837764096744439852) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1103489671851704356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407546245347)) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 98964100382772) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 7969669054559328321544) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 48929945346057) (lf 6863008534118911098904) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 102262635282490) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 7453232285785140805654) (lf 135804116066455) (lf 135804116066455)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 918820093407363100) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1103475376321282056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025212113)) (node (node (lf 1187975) (lf 83570936971275) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 94566053888044) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 1103512761998884906) (lf 44535388921869) (lf 44535388921869)) (lf 130307833036972)) (node (node (lf 117108525670547) (lf 116557561512020) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 7822338321638029361206) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 8781623031379431981064) (lf 14430150867) (lf 14430150867)) (lf 2007277)) (node (node (lf 119307817394325) (lf 918817894920978456) (lf 119307817394325) (lf 119307817394325)) (node (lf 33539064422427) (lf 1008918474770874444) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865689) (lf 7010510433512864399392) (lf 66526426865689) (lf 66526426865689)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 1008894837821505688) (lf 1008892086491807772) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 56630687883331) (lf 1103486371706159116) (lf 56630687883331) (lf 56630687883331)) (lf 9445746397716005126304)) (node (node (lf 2214731789) (lf 94567329103916) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 8633913994989921583156) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 1103490773510832196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 202317723713616)) (node (node (lf 7822230220957683957892) (lf 8053882891) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 963870382527004726) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 7010438364923710062604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163)) (node (node (lf 102815008776339) (lf 1008889887468552216) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124085) (lf 1008922871609426004) (lf 4094124085) (lf 4094124085)) (node (lf 14967005339) (lf 7453340380972290916390) (lf 14967005339) (lf 14967005339)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 6862999529118679597084) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015844192430) (lf 1053959967663243350) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101304989) (lf 8191327250706466537534) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894341157) (lf 7822239236948668891180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712325) (lf 1103472079396962336) (lf 1712325) (lf 1712325)) (lf 65428391780423)) (node (node (lf 1204243) (lf 98965107179572) (lf 1204243) (lf 1204243)) (node (lf 11068316686594672459788) (lf 963869283149594676) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040730831) (lf 7231754255613330292744) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 6715326495144419672198) (lf 774702706844860440) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134152566636692) (lf 918836585276473402) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232641372183) (lf 6493974571253223391252) (lf 52232641372183) (lf 52232641372183)) (lf 3326223))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 6375858207) (lf 8633895967397272535068) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8053981284) (lf 5033730115) (lf 5033730115)) (lf 1008928926440472734)) (node (node (lf 7527046286980775231620) (lf 819738704393715736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912192639614982) (lf 918828890037256236) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 1103500666968145956) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962059)) (node (node (lf 46732801122323) (lf 100064887242806) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 1053941276368257076) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 7010483398720960593928) (lf 123709085573325) (lf 123709085573325)) (lf 974935)) (node (node (lf 48929945329673) (lf 8264961083723387158552) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986125593821334) (lf 8265096220299510841420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 7453340372176197894166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 6509830169) (lf 954848889621086236) (lf 6509830169) (lf 6509830169)) (node (lf 55530505150469) (lf 1103490769484300296) (lf 55530505150469) (lf 55530505150469)) (lf 141302345490641)) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 96768164659336) (lf 7822239241346715402292) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 1103492971191943216) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929871)) (node (node (lf 117108525703317) (lf 116556286296075) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 918834386387435574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 6051198665889813790732) (lf 1761491) (lf 1761491)) (lf 7449862207)) (node (node (lf 972861642219094152) (lf 954846690732048408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834534455804051498) (lf 112158239916108) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691900407449987481624) (lf 7674701306558673305632) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3391789))) (node (node (node (lf 1188963496369373188) (lf 3359091) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1335331) (lf 85769960849436) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 1103500665357533196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 6913040483)) (node (node (lf 3288473609) (lf 918833289090400308) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 7896125296833490157620) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 1103512763743715396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965)) (node (node (lf 47830836387863) (lf 128652189565034) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 963870383869182006) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400518164) (lf 7010456379322219577356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3383707)) (node (node (lf 1286173) (lf 1053925882802782232) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 116555078467668) (lf 499757) (lf 499757)) (node (lf 122060556288154) (lf 8191327237512327004198) (lf 122060556288154) (lf 122060556288154)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 990878240020267148) (lf 8264952078723155656732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860289795624386718) (lf 1053965465221365856) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 8191327255104513048646) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 8633895976193365557292) (lf 11611185315) (lf 11611185315)) (node (lf 1613961) (lf 1103490771094913056) (lf 1613961) (lf 1613961)) (lf 13208400242012121219110)) (node (node (lf 5570224147) (lf 954863185621057590) (lf 5570224147) (lf 5570224147)) (node (lf 130303739125901) (lf 1008905279289163828) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 5534689829625983565832) (lf 14966972615) (lf 14966972615)) (lf 991349)) (node (node (lf 7896026205551422750854) (lf 7822230218754297856024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 954865382429720634) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881943) (lf 7674701299961603538964) (lf 122610110881943) (lf 122610110881943)) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 14966595743) (lf 7822257242551085383708) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 128650914431082) (lf 13624713411) (lf 13624713411)) (lf 53332690018337)) (node (node (lf 253963) (lf 83571944226840) (lf 253963) (lf 253963)) (node (lf 12282290339) (lf 954857685848326188) (lf 12282290339) (lf 12282290339)) (node (lf 13893198019) (lf 1103490771497566246) (lf 13893198019) (lf 13893198019)) (lf 1071986469458690250)) (node (node (lf 46731190509573) (lf 112159515148364) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 7969849198544423469064) (lf 123709085556881) (lf 123709085556881)) (lf 16577642678)) (node (node (lf 5972959257) (lf 819738702581776408) (lf 5972959257) (lf 5972959257)) (node (lf 8120623157) (lf 954875279242330188) (lf 8120623157) (lf 8120623157)) (node (lf 53332287348821) (lf 7674728322658879438870) (lf 53332287348821) (lf 53332287348821)) (lf 3195173))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 123705863954589) (lf 8265105201110486532124) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295802051) (lf 1103503963624030216) (lf 14295802051) (lf 14295802051)) (lf 123709890961569)) (node (node (lf 1433735) (lf 1008892087498440732) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 819754095073476660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249052438445024641036) (lf 1103512762401538096) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 117656804851798) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 7896161326730020814902) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 7010429357724455305228) (lf 1728659) (lf 1728659)) (lf 210014103650366)) (node (node (lf 85231410240267290920763402) (lf 963853889852588056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 112158240014412) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 7969885240535582031904) (lf 15101272279) (lf 15101272279)) (lf 3244337))) (node (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 11208532131) (lf 1053928082765594652) (lf 11208532131) (lf 11208532131)) (node (lf 14430101703) (lf 855765300913094676) (lf 14430101703) (lf 14430101703)) (lf 7181492323)) (node (node (lf 5436219409) (lf 963869285632622644) (lf 5436219409) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 8633995059783214399540) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 1103503967784779846) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 84022336846697872777953286) (lf 6715317487938654404632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 1008906379606097974) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 7969732107153134878732) (lf 119311307415701) (lf 119311307415701)) (lf 3260681)) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 116555749572692) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 7969903260431649685546) (lf 6510321749) (lf 6510321749)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p34686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24471e419780d2065a0cec0690339067e034819e8167023405940b1811a02c20cdc0690335066603481988b131c9c2c445858e4e16122c0c7270b01161e393858687271ca41c943978e520e5a1c8c729072107d604781f49caf1ca472b4e2580d638923e4c23b00d2070c3e44f658d0a00ca7b1c7610ea91f6e43a87da9ec301a411d81c9032d3d7e32a826e890301b42404f5d8c6e3d6e2ab85f89e2f03dc78b4f5987421f2a6d7c39d073e36ba409c7f310251ea644787a89eaf04640d1817e9eab00bc2354f53847603a27a8c03108d520160c481328fa31f44171479380c62012065c79301953d3e2f58672968f101c5a34f4d8226144c0744f4b82263d2628a80e89e8f10245154f45894a19ca7a1c5df04e53d0602f8ec29e7f1bb42984f3d90021de279dc5eb0cd13c8621c8f209d973b2c0654ea1866e3a8279cc6091c7d3cde0898ecc9e6b200c407c891101d3b36048834301d120161ce82ba8f1b017c065878d111e1de403a80051d451e460658ecd030101ce065878d0f22223c43f8779100a01cc00384709e6701ac1a280e89e5f08bc0438f2e9e630e8c3e54f2f823a3cb61d18ef29e5714f40744f298732107a793c03701411f4e3be87d29db713f402f8eda9d573aac0654f2580be001c03947978f2e032a791c05f034e0602790c6a709653c7e3be881c9e3b1e34065407980be01e278dc0cb0f1a223c3bc80749e33123c2da4ea39d460ad278bc1ad0f9521e644b88790e092d062048b4080e3017c01d80709d3f3a7c03c4f15834e03d419887ca9e27017c0394ed580be00f40394eb38c8214ca3e5c05f1daa20fc3e582b3001e00147594ed580be1e043d28ed49d973b2c15c4eb7802a032c75b87669e2301a4124859f03311ffe43f87fe90171fcc405478f8f1e032a787c05f01da02740398f0d8efa1e2216fc08905bd3c2e45287ed912e1fb2784cecf0f753b9e046810506423b9a783c7471106225c44a4f058b76072c2d84885910e22123cac795019520c641888491155208644b88209e070fbc1b483d89e030b041d94eff8e6e18843ae4efd8486107a77dc35508353be61b6840f07b13a760818e9c9143228c4508e8c9def145c0744ec782023b1a3e8c0cb1d6e1f423e7c88f0f9d3bd613e869905751f1e43f87c68efb21fc3be4ef380c2032c76681868fd7228c3f54ef181ca107a3c3c8910f0d38fe38287471c7e21da777ce850eb93bb638f8e851d191dde3bb88a10eb93bae718884a9dd31a3c756c7051d5a212a773c05101613b2e76587c69dbb018c76e4ec7811a012405847c3941a288c14b8a708edf0124025821e8ecb1f0c3e587650ede1de44048ec69dcb1e440654ee3863a0b5a763cec700e93b8643f88049dbf1f2c41f88089dbb09f415a4edb887211ca76cc4390b2e11e276bc1ad1d851e8608e8ec88ed7018407b81ad01961e343c887650ed61de43d08ed580e2000c0bf4ed3847a106a768c0930a2203a2764cec901953b3e43f87a09d9b1e84765c87f0f213b263c98e5902fd1f863b787e09d8f001c2394e9d811a084c74e479d911e1e72762c061007603d40d38ec380e23a7e0658e9f0ef11ebe43587ae9d83090c20d4ebf869a106a757ceaf0f853af6116817e9d77223c3e147ab91221eaa74bc0d11d2d200644788009d73032c3d58eb791221e3a75ac34708353aae75587948f9304840cb47a38f4621ac3e44eb382fe01c4758c79d1d5f223c3bc479991221e62756c8a310ed3aae1598ea98ede1f2a753c351076d3a964528861912e2182751c7cb01961dbc3ca4ea184fa0aca74fc88f0f193a7602780b09d370344069841e9d3322a4439c6f10eeb1dd44394e9781a6106a74ac72d0eb610667198742882f106407184169d271c9c23186190b010a2e144828b0e353a460c883b69d1f029427c4e8d8e5a1d723f1c8970fc53a2e0aa8e898e523a223b9c8450ee63a2a415c82b0eee22043a14e8b910a1d0a744c36f07253a1e1258e7f083539f63a3864b1cfa2252742c8a10eee224e44987469047208c3b9889991321d1a741c3c915193a0639c875c9cff039c31b4e7d912e210a73dc7270a9e177430d81570b0539e6393837102ba0e4a43dc87b0e091ece3d98e77910e208a73ac8a3105539ce1f383e906fa0bea3f2c8870fc939c6016802f0d1139be30e80a504ce0872736c34d05f139ae1a582fa9cd3116400a87fb111e1d8a733c6c90c1e12f42774e658eb21bbc731c8a1114621b2730c647110a221c4224e5f87ce0fac0488281069a0bea72ec5ab0b4604ca72dc8071cb321ac3d14e5786e20e4272ac0db01c200ca729c7210d2639463a3884f110e2262141c283050a1c6a727c52301d1393630a84f49c9700bc220844302de0e3c38d4839911e20e2724c12102d1391e30a84f884eb033c06e827084df09d4068826e9c8b038c1384e43821e0d8a330c149054600ca2dcc3490dd116ce2dc87110b65195e33386610ea9193e32b864f0ea9390630e87549c7f228c4494e3d8d620d3c17e4e3b850e0be271cc883109b225c4264e37862638d63a387db10ea226a29cc5390a8203a2719c8811c63228c4504e2f9c5e2fcc2e08c0e9c5f17142e58be894230fdc5084e2d8aa615540194e2b86b61bd2714c36d0806389e1f683d69c4b0a1c1a582c29c47180426d4e2186b60c4a3a1c71f0e85) (ReplayFast.packedGroup 6 0x41b62df8eff0ae239dc453506b88123a02834c1550725419e3098580a0cb155c2fa4171824607d20b5c171003605aa831c6d50eb541862a88e92a0bf0d3420e505d8c56131a82dc5510b010f6e1f683daa0b3041c2a150578d1a41564278862a0a71c0c348505190ee1dd437a504f820e02d2826c5bd209718342a88582a09312f47e750478c423bfc2128648a08b0dc41f550439042213434687010add41062a88586a07f0dc41c9503d8e7a16ea81dc36f204940e639e83b4a06f153c2c250358c3e1d62819c08303b540c643b885d0d5940be2a78582a05b220c808502b8a76399a814c8830e85409e2f28580a04b1cf40c883b4a0470bbc1f550218ae2209c445874287b7101c1ed501f8c1e12f42f9501d8c22405a80dc73d032240662f185b4a02f07b42fa50158f6e1d1a809ce770ae140463968742a01f1144346500d82c2161a805c841112540262928646a00f172c2b8856f026a114411084f9049e149432650058aa217ca801c70b0ea94006133825f01d13ffe0ab85829ffb0bbc3604f079e0e1d0a7fdc2ef07c90f761b483dc9bdf0a0417d4db7910a218a26ec52b09b936be6db8daf074237ba7fcc6790d593fde0b185829dfb0d341f18efc9feb018c4048ee11d523b9400582b49fe7023408180e89fe3183c2fc4fef80a602ca7d1c1111f453fb63c388029b0b03e407680f71b093fae2398fe99e7a01d27f3c23f02223d2272dc0610b2e225c72d81869fcb185c1104fe39e7a3c4a7f0c049016536de6d78db69fbf04a47b04fdd8c66155c2f94fdb848204a40fa4fd98d9a13da7ebc39f02fd19c62f5866b8ce21d343354fd5825e0dc40fa4fd384660e8c0bf4fd188d6126c30685829f9f155c30586290be53f360cb819f0b3e076a7e5c1230472082c0fa404381e6010c26b80a09f9307d409885f29d57021c031833d045e3aaa7c4cf891d413d963438f649f8f186c3aa4fc5868e0d8a7e1c449088e1c6a7e0c80b08e13efe1c8816c8fa3022419c83d30fa13ef60b6861b04393abe13c80711d5e0aca7ddc36f07213ee608d804485c70cdc1714fb78a3e12027dac069048e03a27d9c03709ae3c4c7d8cf0d013d3ebe3c1881f0a653eb612481969f571b243624fa9894e07527d3c39d1d413d4e0348f529f4b03b401b8f129f4719641384fa18c321d527cfc3d3045e077a7cec41b083a3e6e1bb83ea9f330d1c1258f4a9c9f092c7274f9782d205c409283909f2b176c2a78e929f2719142974f91886a11c27c7c121033d0116022838b0289136e40b84da9f1b004c2394f8b8a463dea1d3c3af074e1c6a727c3551c9d3e2676f84769f0f3c7c2974f858a2a18da7c1c3a11d793e06322825a8edb39643b64f7f90921e5c3bc880b00ea001c2384f098c7e164412d8f0903013df62cb81869ef70d543744f79829a0a840194f4d887a1202171c27d1d761f3c1598f4d05c53dde2c584809eeb0a0c1564f739d521e0403c4f71848e3dbe09081969edb1fdc3a34f6b8d921d527b4ce510d213d9e016812b07260ab27abc35501d13d361cc8f2f879a1052793c6cb064d3c8e0da8f1284db044413647d38fa601d2790c44308821c6a78ecf131d623af278ac35508393c3e44a88470c8d3bd640c88949db3069c75e4ecb9d521e0403a4ec5834201e21dcc1990e7a0eca1d8c3b10e260ee2759cedf08e53a8e3be80749c97018c7514e2380c63b2a710c0571c951d9603287649423089c762466182b21982451c5011d65227e0458f20913b0cf4797489b80ca3bd244bc5071db122460428f0e911f089c7ab488780da3d3243fc2271e4521f61138f1490f70214793407580be01d203bc05f00ed1a46390869083bf021c0ef42b380c60aca050c08501410b8604482e083c3021c0f041e3810e078a23ac06508e911ce0328472813b021404e44af811612ba238c06508e111e6032847888ef019423b42b780c60ada15dc06305750ad603182b48573018c15c418780c2061a0c0c0610301060e0308182830b01840c2417f80c205fa256c08b095912c604584b0813f021404f48758a56388a1c6c725071915ce39185728aef1c8c2bb45758e4615d22b8c7230ae10b8e04482e28967022c259456f8e4615ba435c3f9142121a61fb8e208d271c84349468d8e421a32347c7210d1d2196443887a90b7221c42d482f910e20ba427c887109d217e44b887c902b225c40a47d7912e1f5a3b4c87f0ed11e6e43f879a9093223c78e4763911e1d8a406c88f10d11fe6447880c8fef1fe43fb47f18ff21fc23f4c7f90fd11f763fc87dc8f6f1fe43db48479092211a413c849104d206642488188f6b21243da485d90ea219242bc87510b9205e43a881690a321d4428477191461dc2420c8a310bd20fe45188568fe71fcc42048378fe620da40fc7f3103d1f0641f87c0907b21ac41e483390d620ca3dec86b0f791d9e44887668ffb22443fe47bf91221efa3a3c89f0e8d225644e874690fb22543a3487791361d1a382c87d0e091dc643b8704802b1dc400a476d8eda00523b4c76900291d9e3b380148ec71d8c00a4ea180c63a8275ec11d00c23af2735c0911cd539b60488e6c816f023405b40b5811a02d21cac7290729131e04984c6858701ac161430181220c0217cc09105f10bee04882fa85fb024417e4e3b812238ea17fc09105fd160e39385829c7b)) (q (ReplayFast.packedGroup 6 0x3f82025c04b024207140b451b18aa217d28d7c24502e1106639684190eb146b62ff91ab8b9636528d4c437099612b2735c2871cd5469e19e839d1c4546960dd80f51e25468e364868509761afa8d0c24708391b8e13f82c28dc31b8407386e2a33f0bbc19250758cee41e436c90749b27014c0584d239a4606b46c9519d8b86171c2e48bf4a337466c4a285c51281466e2e585c112b5450634c9140a333187411051978c32161a8a4c8211086193284bc2792291198e84b864c8cbb19743318754a32b0e6477e5193846a46462cb8180a31f183c27a518d874621f2050c3110141462e13c82b2a3130b7471451878db21a728c2c6d9081242ea8c1c65703b13b7613e8e4a9a930cdc76e4d1b9a92134c68d514583da45128c0c771110145fe3948e40a2fb0954472517b901e1f128bcc6770d1945de19e8f30a2eb00dc76151738e5a1d628b8c4bd0d7d45be36680af09f145b62038e8ca2d710e425650c7845a431a8b4c2970d25459e410884322cb17fc3244feb802600147f55163826a458612781d0a2bf00f4789845b22bb1ff43bd515b8ef2200423851599fda027a8abc5470add37ce2048df2a2ab1cd483d51538aae16da692c1b11a4945460d48d1e9a4334940d28d209b1f06ec0da81ad1b1d453e15d87a3030d45361db83770835452e30881ed04353c96035806906de0eda403c77f100e3c9423851498662392a7acc1ad1eb11d963b282b4a28f1c5438c8290a28b0ddc1f3514384f2450619f82b4a27f14bc751cea310391ffe27e84cb095a11643ff8810a27b262c1e4897ca27708b408e8186a273156489bc44d0e3544d60e18198a2670cdc15d51318c1e12d47ee50a18bbe19a48508538a25f0f2c4df512d8aae1bfc37d85f50be6077425583d90fde1aa2895c4ab0bed44a643b885d0d51449e0348199004e03a2892c09b07fe1eca891c72f0e8544862a7911f8e7a1c6a88ec6790d19446e11e90948acb1c042b28690a0db17fc8365119897a13da88bc81910a5445639e85b0a2271b5433c90570d513bd633c884b10821aa243ac6011dea21d2888c6d30cfe1aa2887c6cd015e0c9a3d9c2090f6615d27aac01b1ea944362f3904aa2170d643785109909e21c2883c3a11be9323e30a8c8ea20b246c0a088e6a20717fc391836d081e371a880c4551ca536fe33b87211c7d35d6049808f0c2217da6b8cdbf1aea132c6b84dbf899e134c6df4f0f8a563c3a447d0970c911db63b6888ea1ff14ec33950fd9c621d6a647c093011a1b2464750fb904e15ba87cc08303ad43de30e84f4a1eb1ba436350f38bd2160a870c6d10eb53ef604181d8991f14ec27a47e790a21f9a63fc6130bb240ba636c6790d1d23d6049808f0c1a23d248ec08d004e00640478fbd043123d62a885f88807438447a8403123a009c06b8197033e036420a893711ce31b463f85fd21cd31fe47383f31d0a024c04785570bf6187c7404c6d811a023c391872518da323c4ac891b03fe057463f50f190ee1dd437747ef90ba1fba877c87310ed43b643b90eb90a21a32874c85d0d5523d647a90e1880e2472805d00b0d554366742875a9b8f0fc486c4d7b854a0ca247ac0d701b210541e1840311ae009c0cf80cd012623d41018fcf04e123d606b80d9082a0f0c20188d711ea009c0cb819f01261f240e3815d1f9e438449382551bb1080e046808f03f3080c0fc8d9903fe35ea101c2031b8d372e6e58dd903f6362a873c093011e3d6a872c0371e263c3443d4403811a023c20190e921ca1d3487350e9811a023c3a990e7843a1f2410f50e591ea1ca4871c6110ea9438649085cb124d25de046808f0c2e099410e48f587860f2447a4403804e035c0cb819f1cf62474046808f21c21f2410f87530bfa24dc4ac872308060fb41b6809301220eec48d839707260a9438b88ef0d8a43644bb50e1804e035c0cb808d011e08640aa89370776246a432c865114d404e80988989e0f208c2b74d958e3e3c1a101cd95040635da0fcc1f903f6357a48ec91d1275437e7ae85f6923b0f0c48e50dd9d6205fa86dc6dd10be229485d50d985ba224c3f583d6a1af0a34147871aa1ab1c6c14783eaa1a7141421c84791e6a12ca868c6550c6d433e0898542a19b018c13c8762a197142421c869908f1432634c8476a18f04743c850c58116141c42450c3867a08dc77250c184f20a6a85fc159072d42f62d38447090142ee39a875aa173043c11e80e8a16f043c11f80e8a16b0d0c18c828105f122864508880a16715642d484490e3542c623e8032a14301a485050af8aae405a7fbc6170bb2153c7fb50ad8cf21a42855d09501d2023c1f550a9899e132c6b050a78de242963ba8888a14719dc33f8b849fc73f8c23841af9ad206bc6a850a180da16ca84fc1110206359a84ec4ff1fd211da84dc30505bd426601b84cf013d425e4238894a12b02441a680e8a1271b243605091823204746a947678ece1dea3c8c0610f21423e02c8032a11b035406986e685c30cbc13d830505c1422e1208129033d39b61f18e6ca1131aac843c401210b0b641f243e188360f847ce508385ba1b546fe50818c3a02bc110507f868e107a83ece310eb141ee36c8e64947f0fe451f4db1873e36c283cc6770d1d41de2a385bf0ae141d634f9073907e212a836c54720d93ba633b8ee8a0e31924837c8471155) (q (ReplayFast.packedGroup 6 0x29ba98bc6090c062f3a98ad3150c02180c5255315979218245355313a6262be43048a1ea62718043018a18a6232bec3048a20a61f18342a8805900aa161a986c6dd23d63a9485d4e619cc24042985d1eb1d4a4c0287dd0fb10a54c261278430a60f0fe41fb89fe9d1f1874747530587f60a5c729530388aa3c1a980c6dd0e6a1d6297fc45520854b4e22a92d3104a15ba97ec3871c7d20661fa8818a5f7172c5bc52f9820602c297bc84f20f14bd643b889910a21f94979c38d0e061a3a95dd2bb10a5415e82b91eaa5e3104c84a52ef8c421d62976c60510ed20663028818a5d717fc51952e9879228ea973c46d0d394b962e58b20a5c7095c33152418c424902970c55722294b7e071826a9e0f1c8c78352dd8bfe29ba801c1ed200549fe052821d24fe087a96dc73d032216d296cce6b23b14b5e12a825313454b5636e8b34a5a7214488e52d18e4a48c61fd9230a59f014405b52cd87f60a5c880481988aa1c8c44a88992062206442784df061a46f28f1c61123c544de2259136a59707742fa4c098b82172c6045231852e4a828f5c67f0dba1aa280bc67921d9292622a868c851b29248f591e11cd6024c80b81ed215e087407380e5097e39542fa821f1ce60a343889135246147a642791bc976f09940b64a49805a00bc8f44a4794922edc523860114a92ede3018609176d292630285ff0c0e2922964c05101654aa652e8609177d4a0e94192a916214a0e1e49282a58f1f9c1c652a787924a9a962c3bb17014b0e2888668a5831b7461352bf820e02ca95ece3920214aee4138576a05b410c816444d889a1a22907c3c9241d4ae61dd8b5ca56f182c3aa52b58abe07cc2fa52b38a22131a8b3c62122ce41da92ec54724b9208e4118576a563188444752af888a146426352ad8dba42ea955c3bb07922daa954c3bb16d54a9e1dd8a3aa54b170452f52a38e5a1cd46184c0d8b823032950c679253f394434751298cf244a294ec25504a6279a94dc4a122dd4a661e389f4900b052c402529781ca10723b9c7730c9148661fa9218a52b218c427911ca5271c7c3908b2ea5233f2c336528f8e3e1c9448b528d878e27ea945c55900654a262bb856f07161592943c19123a14a1639c84090eb54a0e1e18ad6a5030974074527f84c605b2803c61d1106222c4108847200d49f61e589a8942f0fd450b527b904e214a93cc3f91445499e1fa9266a4ef17842d852758e2a1c3c2d852738db23a52938c40915c149be1dd8b94a4db220c37d8742a4d70f0c56d526987862b8a933c3f91451499629d86689b6f36dc888526384aa0822930d0150411497e33b90eca4bb208c2ba525b90c2496643786eea4ab1cd436c875898074954601525788260ed292ac6d917f9494e19e8f58a4a31b5436e8bfe96671b5436e8b32a49f00cc1bf924d8ab61c6a925c49b0cd149261dd8b76a38f471c0ec51ffa3fe0f24923c3bb12653db67b68430a48b1b5420c5243880e2eb2920ceff20de4592801d0030be948fe413888b202145262df814104aa452483b523d9c62489291dc6d51d2948e631092378e6e3bba91ac3c924670eec5c45231876e1072917c3f9144d48b677f8b18a4572174454875aa4530f2461b52278e3e1c8c58852258db242ea911c23901d1488648083c912c9487e1e48c28a4071714901521d84aa198a6dbcdb72245415682a868ea4370fd41fc8a1aa4330fe4512521787ea0fe44695215878628524bec25712f9484e143834b0601365e6cb84231b314846091816ea41f0f0c570520d95c60f0c59d49d18b8a2742905c2550409482623284f8a40f3c2c3ad5205935a0f0c4cc50318cf240c2901c6d90c421062900c5cb0b7e2c728ffc91723fb0f0c47851fb90be40b250bc3f907da285a892c60722491ece30387b2a27f03e489f4fd180b23f427e6c2491f993de61548f789e1308ac78447d1845e1f427b3c1211ecd461e39a9186900f03e440347ff886e1ffa8fcc5572035430e03190c2a13b03e484e4e5b846a396a78bc3311e2d3c8e01c8f22a33f1b2c8cf40a1808202828fbc23103c544663079118a2431c9c89050c180764302864c50d219142e61a390b8a1a308fc8684fd784663f5a7d9c0f31f65228e07e88a2913f141444f489b8676226a44bc065112d409e3099026a3cb18448f251dd8c1a47728d4c4fd235145be30e916ea26b08ec89a51f586a60b0a8f9c24b1e2941de2ff9076a15f18448574fa3847e3e8a43dc0ed10f50f761f783dca3e30dc41f24e3b869638ea8f0d1e123d602d28f7c051055947b62638551087e161a80bc4c70062112c80b82fea3d7007400f91e985f6039c26351e78d321d928f2c1ed0bed478e0f685f50e320faa1eec08701120f728f0c0d301aa0bec01884c6a3bf148c1a780e8a3bb07b48d851db9c6a0c528ecc3770765475e2ed8580a3a717948e951d58daa1bc28e9c55120cd47462f185b280e701cc000800d1fc53fae7f582b6a39f03dc3b251cd9d623c4a8e5c719076d47261b883e6a38f06747c781daa38b14741a786bb0dc91d967f58764a38706b403b513384fa44ca8e0c05502dd28fe1f68a3ea37f0f2c1e4899aa37b115485651bb8c26160a68fc1b91a3d2f6683c868f0cf22f628dcc3eb0632397a8dbcc0108aa2f6a448c037112146d688486f0a36719142994fe184f20cf415941c58202) (ReplayFast.packedGroup 6 0x7b430883e7080244ac5458a890b8a490499b93bea25707b41f582d907ce100430883f7225617fc5868b050c424f4c36e8b0aa2571c8442f88771dda229442e861f245a44ac7fc44eb89d63d8e0f69231215d13ae0f68611278a0f9c1f5905f0e164e0411e85f7051a08742758f62a5834d449b2488f8c3e223a91bc3bd0e4e48dc960854f0e7a4b460f690d4a5834f541de523783da0ef482f938123b948c631a905ea063176c817481985420aa401943bd877a0dc499f43bd877a308c5fd8723186a2b2c2ff83f710be224c4528841211230c21ded2d1273e40c46148ac7164e48c41bb8b810e32259c4b281ed0c2217e42558819179e4f641de5231a062375c614939f164e259c96881ed0c220eec1f383eb1cbe4c845c0840108260b64735801d051e48c43028bcf24fe4dc425a91e50c3e4b049e95231a0622b1c9cf8b27052e0fec61492d1246e47a45e75031a5a217fc9cf872103da184499f83e707d648c420082d915262b441fa903110be12ac45285f91dfe155c562533f8c2207b438c871306ee0dfc9e2901d0bf2439c3198635264e037c06993d727b2131c957801f271602d410e81cf278d48c639092d10bfe4e7c1fb885f114a18440f6935907ce0fac2008e6b24622ce41dd8eff1726306c96ac73d1d2148c60f683eb264200741f384010e424b442ff939f07ee226473b8611246e0a349c5861f026a48c422a8eef0dfa15d2918c72124622c0a91bd39f26d6375c0f683e707d60b64990801d051e39ac2008e5f0c224d64390927f267e104c9b884b52262479430f93d30dba4b5460c83fb246d4cfe9b5861103da417c9dd933f0ec2400a9e0c455257646f2968cbf5273e2c44602895503da18449688601177e0eec5b583771bae4d641f383eb2782100420982d924fe425425a91e50c3e4f4c9f0c6dd18014b4656092d118094f269e48b1f87922c7a9e4c37120d20f2c4f352c587860f2456e4b0987922c22434d3c910d14ae69628b26a5434c64549526fa4de2cea185d2b916050c1e390830710be224c950886f10821bc418293ca860f0c1c437884d10c231b418593caa52b4a549e551e98e4247a271cc7431c7231b24eec5cf0b8227729efc3c30782276a9eec3cb136543f687e886c907b032c41e86269baf00b46eb53db914a21346365199815646629ecc61103da12e49e09356a7af09cc9d953d58aa24f12838d0710eb94f4e9e58ea50ebd4f461fb8a8ca79f0a4c1ca53cd8a56198a8eac3f70e42217c437835b23a941561498390860f19e43788307061e41549e553ab86b610c49d593b910d14d3e36a93ca9ce7086c9a780e3047a39ca915d22b279719e435553c9a78631b29e3c1c30b6d435686a9320851b18440f6828d0bed4f1630881ed203a17e49c0937aa47348e45f153c38fba21529e0c1530156087a9dfd06d15154eee30881ed26d6417c12e933f27754ef630881ed06e247249b5905f267e08f49ddc5f709d60872874c8770cf243a29cec1ed27394d262319348a6b34d649904f2b8a6a3caa8f4d1e911314ee61498e56a6f311549bc53b79f8612029dac72125414ece10d821d009e05b29d8c0d50c6d4e7e0f6939ea75f0f0c49252e38e464b8a9d6c0e50a854eae20082d923e14ea61ad83f721dd27ae83489eaa74f1b6474c9254a5c7173497153a58ab21c6a9d1c4ab08a213ba9d0c72d07ee4cac447539f86e24e7672f8e56a737188492a539980a6087a82fc3eb20be0f9a9acc01d005a4d625e6c60517994e5e4379334a72b18042ff8af4a7271b5439c8758a723217c4528758a71f0efc5c8538d8a36131a852d345214a448a9c4c52b1c551fee29593888ec71d8c3fd845aa717086c10f810301694e2636a86eea70f1bf4783538587ea0fdc54951818e3e1cbc33f918122454e0e399872f16c94d660b69358a40b4d44902538181ae4cfa9bfc51526fb12d4277537b8a3618da9bcc5471e0d4dde033806903b14dd604780211c254dce9ab83e4a6e3009414882f101d14dbe10d908b03a94db6034806703ad4dae047802926413a3e0888e8ea6d30fdc54353678cfe1b4c3555365935a0f04572536386e24d860b18392a6bf0fdc548535d8796268a9add35b13461724589535b8ba217144d05359a69e0f9c11e821a9c270f9c1f4809126ad376e047809107d1247606680d704e624726ebc1e9264118fe31f8e130c8a376a31fc63f0c7a375a70bcdd91c22190470b535786fa0dfc0195355811e023410f535384e608729a8c3c907760f1c4e0534f8436087c08182729e1f1804787534d887e131a8ebc54f0c36475a9a5c54f23ad1e8603087a0a11319fc36e908921754d2630d81570bd216229a3c72d20f54d1636c86eea68738c4980534187924b1299fc0e3049639ca99ec6210b8a10621dec3bd13dd4b661bb92d8a6771b5435486fb0eb54ce6308821f0436478425a8ff2a66f04d4127821aa2cf16fc8b353358db21bc2999c6d926630d6c378532f8cee41e442588511c6220fc4449255230e163c891532d912641f639a86d90c4241f2995c4251ddd4ca60cb85baa417180c90552d9a5b20f92993c41d1ce54c96027810501614c8e1e589a6a0af19e482b4a8f87ee2a3a971c3f725c54c861f583e7069a0bea98fc0e7252d47ee38f91faa63b38e43a1531b8e2e0f9298cc3bb15414c5e98b8a510c02)))) (q (q (ReplayFast.packedGroup 6 0x932a0ac8410d55504e2038ba2a8230edc096871aa49b1cf4926540f829a00caa06c37306ea00caa02c3792809502e03580df264d502612481d8a80f155c9e2540586f600caa01c61f278950065d886dd175d4ffe39e855b06f61c6a9fec61b1c5a00cc0a78582a1ef02bc87b53fb83220ec29fcc155072d4fde38c83b29683101c5a053f58b962cfa9f9c2650cd54fc639a8b8ea7db4a149f6875a9bab108c2128dd49c4f101c713407380ca01ca9efd3df16d54fbe20493ed880e2d329f5c3ed080e0f5c785875ea7d30494093871aa67f1cb499f53e781aa039413953e586f60eca9eac23f0c6d4a061319280a79318747ec53c58c2217ca9c0c40724494c9e03480dd25e3106c1d8512b8abe17d2272c61f0cd10bc614685bd09ca0ddc1de81ed05e239bc1f5932107ce14dc01292f0a1ab17244ec42f183da0fac990938105e244aa82ecc0713fa170c60e44e5851a139482e9363077a16f430b93d527c1417682e84e5051a0ef486a82650b7a185c29d9327111d4ce6452884d223943561de8a8d21a92ae655c85c10b9e264a55ccab90b92264286ad33921aa4dc61e48b04a673173c90250d58b920f244cf44e5851a41742de90610b7a0ef4272874b0e924c9c327865721aa400e38c901c89cb0ef430b93c51f7e400c38c870d27b213943aa5003877a4ce48015327877a185c0f6938120be1c6480e93d90cb6024c99380df26e14e061de938104be19aa9e2c5bd077a185c9e48672a6a3422c0e950d5877a185c0f690d5043a193c27391e4a0bb0a342de83bd0a760dc41de93510cd64d8482e535186e20ef412f905d83da417a6ebcac1158a170c4cb428d851a0ef430b935120ba1c641bb93c50b06055c6eb53e38b6e3eb42d853d59cf6055c13293d527af422c10d505d851a4f5c82e4dd79bae4f861e59204a73f0b649cf53d983da17e29a8d35106ee0a349ec905d877a15440f69321006241729ecc28d26a20ddc9ebc3bd03da47741f3932107d639bc9b0862b004a42529e9c25f0416417a9a8c28d1bae4f149a88e7b25814d461de861727a64d4484592c127ab055c0ea5351a6a2086a9e9c3bd27930994960535f87ea4d7a9e3c7351831417630b91dd20ba17e29e2c28d0bca0ef29cfc4ab0d594e7606980d108394e3e567829716694dae1328672a6a3055c9605269852e2c0a922c6790d51375e9b1828c905f4e3c59b428d905e0a341b88377241e0a34386882f077a185c9cf871906ee407430f837126a249149344bb7868e1072146c3bd0c2e20bc9ce81ed07ce10041f58bb726420bc40128dd726d640444408e311d1a187c8f2828d096a139c800867127654efe1e48b0ea77b115481653bb90320e429d0c35b214f1b548539010a15f0f0c5b4482f905e1c341de8617215e4e7e3678755077a0ddc38c861703da40742fc862d0c56196c04984c7043a4c9c00f80d3016943fe2ef90fea15f0ef454690aea6e30dc41bf871903da17e49ec93b2a15f0ddc1b88365215e4d461bb8719077a185c0f6901d0bf218b4049932701be4f649a850af8e422c4459c8b3b163a2b9433c86d50a8e1cdc4329284951b18a4857482f905e2a329b2cad3052e2cea92cc84d24b12ede6eb83bd0c2e4c8410e821f003a2eda969c3c716213efe9238916951b3efc9b292d315a2306c5ee85470c0a2a32969c1ed07d60b64990803107ce10049b283bd0c2e0a3430f862b098e17e42a293d30daa2f7c30292d2a6cb30145f5873703da0f9c1f5840105b24f84915536183ca4e029acc73710621d627dfcdd7077a185c0f68e5f07ce4c841f5801d069a44ac316825f23ca086c10e84e70ce23efa99fc7370e722dda801c61703da400c1f383eb1cde18ac3169094a67307b486a83e70822104c895527f88123a149125239914a1d6a895d36b077a07b49908e6f004a03a425a862b23c943566eb83bd0c2e07b49de93bb20be097c9d950ab9d5a41e2739c85120f12a366028bdd07ee4c0a447c53b1e9d0c1e369830689d714fc29b80e8877b0ef427593c9184513ae73983bd22564354275882f83da155c7b190ab26420fac39e872921ad13ae73984eb111e43542ff83bd24fe2f8c0f693c50e5a18841f383eb0a8a1c442008e6b0eba229c417859b02e60eda447ce73077a223c1e48a8d0b8a2c52447d36103da4c8401284eb07ce104c2088401278a15141f58611077a39cc93f871f273a2a341fa88952472209c2b8813504364ce4127888f23c92a3638f8a8d162a18849d0527f981248de2e28be2a2570ddc1b892c49ce748dc38c8e73278943ce0ab90f2877b0ef48958e7386e24cfc1b88e7b123a186c1bb837f06fa1c648ee81ed0bf218d4739932702c2037c069803304e612e4918c0b5043944ae1de8719278927ae1e389ee877b43541de83c913d64356393855103da4f5486a873d1ec527ae8959231164649fc1e589eaa66f07b41f35231a2564e74583927f2462170458990aba1563d8a918d27f03da18441f383eb08020b649189010a5a311842c3527fa25649fc59348319062166a93fd361077948c6441888110c238c47fc8e8d0956187c2fb512ba25648c4275854f0e7a1c9c9685231a25613ac9ce90ab9bae07b42ab90af0c220f9c99085f90c6a18cc208801d004a00c4263927f215548b62e285cb157144ae89583c9246d44ae9ea9237273a) (ReplayFast.packedGroup 6 0x520627e8530a8ff50340198149072551f62a385c1247e15c2a3dc7211b2a1bec94f547982c63a22a3bc72f0dba1d62a3ac1632095375e6eb89950b962642a11cac1158e17344cb4dd78ba2173c55d4ab99572375a41dc62703c21eac41d46f38daa496463644cd914a22a4430885f0eea444426686f2a75f132c37753778db246d483c53599e2e0e748ff53279c5a1602947c6d90d1a212c718883f244a1a7c92dc401055e0eca923c8571151482e26285f2a3ff48947759078a3fb17ac9f951cf8cf2214442e94750d1d46c692d86a8a33701646c3505989ce4162874c72121d13efe149832a9efb0cc48e74f49971e0eec59a4f3f85ea0b9c1de4f1b847207d270fc0ff1e7d37de02f8f1a9be70e847504de1846a1644a114dd38a163e426d3c4ff12cb164c7c84945821a019c1258f48917302441a580e8915f141421c8470851f0bf417c828f0d7d20b611a8f7c8edb10d42b584588c9318348d8446f81ee01d21b5c77f1e25047e1b5811f00d601a41e4846f07860edc478446f81be01ac1e188f106ee4c9a1b5c11f00d601a47df91ff06ee0eda08fc46f04ea073c08f836b0ba2172c2de8023002e4ddc0b3904b117111be08f836b0e2211bc0e785d10b8a16f48cd8fff117511be0e7811f06d617442e5873d0786247c73d88b486d7245c0e7811f0b7a01a4033836b04ea51dc4af85c703b223321b5c11f0e2251e42de81cf2416171c7ff88cc823f51ec8fe93af122e0fd494781cf0e56047c6d389550bfe151c2cc885f1059047e8fe93af28f62594070858b01ba18dc0e780cf00d6047c1b585e9119a09cc12b8dd286d751ec9d791fd01c2162c06e8637023e0dac0358069122e073c0338955128a11bc20083b088df49048b1906c86d7037c06e806b126610746f9411fa8f64ebc8fe8917251e073c6d38955248e151c2ff88af0e5601741cc897308de1a6434a875926b22294455882110f2211c83b811f06d619240a1876c9b4f47f49d7947b12ca17a48fe8917078e23324b2c0e10b16037431b81cf0e22033c036806b1b4e387c6fb895512ca22ac423945f11ca3ffc46682731bc151ee8fe9478a75f47f49d79479922e257ca3bc73d248d4ebe31081cea3fb0f248fe52f180da01a449191d1116947f697881cf23fa1cf431088fca5e301ac03483c9078623c41d884011141488628682791d653ffe30d8ffea1e7186c879411f823e04642b84f258bd2412a6f6c6a50dc936d62a385989b5b0e7c6f64da78a8e17fc036806b00ce37dc70f8965114a22ac41088470ade191c2288525095125160e7894501c2037431b895f241625540118017119a05b42f6813d1b4d259639587590d3225ca4adc06d00d601a46dd8dad0d3236d24a2c62112bd24960b781d6917b1cf479241cf839e256c45e89250e7a3c9491049018eea442a46fc0df01ba01ac0348e5725e122f61e189648ee30d943b841cf92ca22f44b2890128ee259446f81cf28f24eba46fd4770b7a2594398806900ce074409a815502ba237c4a285470c0e15c4413888b0e862592a3cc06900ce07447458274a8ef2594a3b88bd879622f2a3bc06900ce07640eb922102aa09d2480c3c912011d9e3b38074a8eb4f2c14982d9064951ce4109156a8e33ff4177931a9ffb1b2c7fe520b8b16466c4aa85bf12c941d61fc920a9e2f1cd483a480789fe201a43fc3a11e2d068e0d1887ea79302bc9e453d98c224f62983c3f5260d028607880a0a2331b2488c54358c1650d2895c6112255416e306905aa5271c949495135824244d2764c0611d9113ce1a4836289e313cc3a984f09fc70e747f04eb38d323acc8a0487f844e508a001c1a7100e396443f801100063f8a863c087218d51be323906f0eb951b6390885ea8d70a941c8546986ea0e4a77bc1111ded26f61e589bca8cf179c8dd546587ee0d6c2185463854a395aa30c349216d517e12a86030c91517604181910bc6075a450c8a120213796047808d1bc9516e046809309ed516604780930bf1515ea02924ca8ab06241db545383224b6c38c9038a8a3029427a5375811e024406b80d91f3a4dd2a27c8d1078e246a459c3cb079222ca080c101016947fea0591fe9bab3754700842f1bb1513620181d8a4d74d049354fdd8c223f72960d3e12581512e39e85b6a8931c5c38783b4a88f0afc14853c78e5a4f1aa22c407135d510e125841a9fbb4f142fc8fdd048a03a2a20c18f03b1247630d935502ae2472a1fc127043d50f602b816ca87700cc0f48e128ab315642275439831604caa1bc37725a94e9639e93a4a6a7088410e814d26a50f6e16e83da86270b741894a8587da2a12a1ac62920c950960ab910ca6a7023c0194df9811e02441f54de79bce2fd43008bbe9bcf17fc3028bce9bcb033406b93529b0f024ca124d8384960f9a6bfcd7f1bf2361c1868de69aff35fc18283111b0535fe6bf83091bc950ce2048407152950c620383d8a25707ac895511f8aae447aa17c34306921b02a16c34305f1378612b8de0a85709040cc542985020bfa691cd23036a06946975427848204a40cb5425887e00caa11c119030150861a68300a83f1c641c9541d876e0ecc1238198a7e31d7474093f0a44f1c9491353c78e6e4f1aa0dc17326b11bae1aa86eaa833165c86343b987720ec2a0bd38d0bf1079e0f385f4849b0794209825d031a)) (q (ReplayFast.packedGroup 6 0x7dc6208633013a3162319c0f3115e133c8ac409d8ea2341a008c56b190e31ec2418083034216f403b87790ef620043c38011095233bc08885151f46150c45781f7099233c482c8c7101da027a008c77718f618cc2de808309061ddc643856b034201dc3bc84970ef61e643c387f90ad231ec09a81d328ba1c74394801119f603e404e827103ee31d4639820d1922046c0a293410712172c7a4925f246531d60fb809f0992133c6858cf8813b0684393872901a6040c0878c73196631d464881ff1f72027c04e8cb109920c0ca414c7598e633ec3a887270e9e17c427a8cf908d613f42678433095900462de808309061ddc64381a100ee1de440084970f06207c3bd87870e161c1c2db818b026a5174a6f8c7b03a6539c3a887270e9e004406980eb0206043c1318cb3198211ac26484f50be2378463a8c9303fe027a6f0c5690ad61c74394909d09fe14bc2e5926724be340e3948b2f028229da660c8af086610fc23884ff1a0532ce00e8059008b0b0c16b40118ef22004457877b0f3204d4393827101d207dc6608d0b1a0613fc2388433002211ac02280591965342e3a88727087e11ac2f8939899831d44232845d006609dc15e8cc109d2341e2f8821e99830cb440088af1d76330486482b31a0e0e741aa8ce4990f31ec09a87770b7a020ca714c7b826a1ddca2e85bd29ce120c38387270e521c2c2d885b508fe537c94187290ad615a463d85cb24d531ee3948f4924661c74394925f24ce10a49c2928106be121c6694a658e5249ba3bbc4830e521ddc532856b0ad2172c9008c1507ea313c428868d0cee3062627c71d10ed2996393872914c9303e33b868d14c7212c71892548eef1ca460883c91625120e2de87270e520994241865914c61ddc607937114cd303e04194e509511dde04184830cb216f453184a904ca18e40d081350ad6315401c80770efe20cc2ea94e30eed298e22882650c721c9c3948a6314ce1ddc9b84a678e5253da531c629090523f6629842318a123760a08137028601dc62b8c4718a60e2c4578f9f18963164627828123351dde383870d0e52299c531872f0eee0f0c1e4928f15b11dde3948c0f1629120e2de87510e9219a424b87510b7a1d24334848304ca020c0d087070e161ddc2b58c5519ea122c01c85b100ee1de43ce8de1190e17d47ed908b08223c023bbc7510b7a1d2433487070e4e1ca4385848b0b622992241c5bd04ca23f413087510e92120c3bb8669091623723bbc26129ae020c09a86590952147c074802b29c61202241c5bd04ca23f413094d70e121c9c3a7872908a2120c46e861f18f63fcc7f784e90c5e148c35f877714cb4dc45f547778e3a15a46858a6914c21ddc5324d0b8e3a1ca40a083f9162a405c58c48dd91fa1d4438387490e4e1ca438586690b6214e447f88dd0282250a63dd4d704c2099447e863901061964a7080e909f618bc28d852314c6299c36c8c6118f6341c6858039099e44fa533c7270e52299c5f4528f8cee4a3a47ed4e711f9538601594e089071d443a4806d090610f4334851f1fe6538407454fb8c6219b2780c7070e1a3c02a7cc3c911fd53de58e872717d6050453454f58e0e1c2c11f823b0b69428631790a0a9e7539c3a887490cda19cc3188538a9e32fbc2e889d682731c9c3948b1113b604e452e54ef8b96173c4f454ed8b96173c4f654eb832e53a601682c2a4671ca49198b2e83a71c1c385818f0b6a08fc0e95105826a1d44393872926aa44144ac54df8e1a537aa73c7070e1601a403685b6a9cb04d4a71c5ab03ad53863a887270e9e006404984f508d5537e6fc8402981f05045304a67981e2c6c132814114cd277e2e789dea9bb04f44fe54db88fe148c2d854d98ea24a0407481050441535e3a887490a8209a43394a638e4e1ca45318b1702822f9247ec7270e52250446d814111f90fce39c840f07e643629edd3db20c54ebe36993af222153561b0832aa39f0d648e74fc78e4e3f1a434c2dd10d1504639383b3076e091ca0891210331534e1b28390a9a33fc48d7d1af0be50c4e1f88312a99f410c81454cd809e02daa2bd457006551862919460a99712f48f24d83848a360aa64c60f0be5531e02f806100ca34b2402c55106ee07cc40254c58a9e530e39e81910b6d4c9e393860d0ea920c639b88310eb9040630d93268093012408047778e5a447480b884b08421ddaa60cc7f0c261764a5fc0570b0152f6207836d07ad52ee0c881d6a9731b5435554b78246049c2fa54b58c36161aa59c091069e3bdaa58c751043552be4c583c312fd52b660c89f90b863002a55c4b9089d4fde38893f6a95314348f354a781da01d299dc34f06011be6a53885d0d524cec37c8e84a94f22a443b86f70eb5529630c8588a9471c8c303885e9d67143475954a18a1a09e4759c4351d65527e4b888ef052e246a697c1a9037606fc697549da1ae0be2a4dc24307c63f22a4cc5e523754d36288934ca92f12ac2f95151848a07d27c0c1b3049e363c8a84381806200bc1c08f20808307ec020809e9b5b0e846d64499893212743394e1781fa3e0231fc63f1c2d50ae094942aa92b042413954938a32111424054919fea11cca47c00d0026392aa46c4bd1fe1522e090819aa58718ac96185f295ab0f0c1e48ad4a91306440ec548782ba0e5aa42c3530dc5520e02c8f510559) (q (ReplayFast.packedGroup 6 0x222489189a6827b12ac394813d097a26a44d58db7134d04f63948727133e1e2c346904324d904e609c8359007e004439489ab134e448c4448775266904e61e4803f8e5204f44d6838b007e0b5409f813905a232d209fc2d1189504e608c813d0e5226b41c4838b0e4e276c0a18137026a1d4409c8221007e04fc07e81350ea21ca44d6813904421c9c4ed81370286232c46789f513ca00443a48f130ef21e740d181b508a611543b389cf04ee420487f91ef13de32dc64186410b3e32e20dac1350e5226b409c820d06b21d4411080950e4e276c09b81431196233c4fa87670cfa06d44cb90810642324465b85df14c908361ac8751044202544fa8727086619ec0da899721020c84054846b195d06d618b93c30d2104fe1ac80951196233c4fa872713b61ca46518c97059e0c84624899723de03e418b82770fb21d9c427867b08a61a4201fc119026a1d44394813d135a04e4110872713b6050c4f2801125820e6409f81b30f0a3c4c3bc88010f3a1db40da8ca5194632042d08c9f09fe11c401f8435193906d63a88749085e336c66c8c850b3e19bc66e864113dd06ce624842f18a104fe09f842f094e336a09fc4a7194904f608c81b50366004465284a71891046600887270e521e6441f9105189e0464648813d162226b40d281b5027628a409f8d09094e316a09fc729027e2c9c295820d29ea525462e420d8e522c0c3a8874f0e16129c24d8c4509f2167c10685f4827f1ca412f8267258223f42ef813e827b20fc08c8c91189e44143cc801107120e2c09c813d078e27e44fa907910a231643d4825f04ce05142ef88dd19e11ea60fb874f0f52299408481031d1e126c6434c598e4e276c38e8d090bbe21dc2ff89ee988f0d54360413d8e4e233409e895494cb27bc29589ce827f1c1c3858cdb29ce23743768c5901d104e609c813d0282262a08ccc4f107e04d408c945d14c9046662785e300221e646848cdb0dda343c62794e729ea00443cc883f027e441409a83bb19e20464623814104c60424a5d8a3a827f4414393872916222cec67d80eb04d2098c0848103164e28a42f1813f1a12336c62e8c770a560d6c03a8f0d10f533ee3948b3b122e178c6848cdb29ea33c43768c471a1d237607380e31a12336c37688dc988f0d5472780e90a42311a678ccdb0846339a47ec7070e1a0ecc16688fc9983108c629411983420e2c62787990e0e1c34393872925060eec7488191058e0b3408c4c4f907e1ca458e872717d604f453389e504ca30442ff838b0712305460c907910a2313a3cdc79b16213246393872916765374603411998961e146258119190520fe1e4883f026a1ca41e18c9115c72c6ca2e8ae299230f2441f879900221ca46488b1501062c5c39786772246220c444884d10ae41e414982d719670abc649c6d90d3d32462f18d0919b61bb42118e9498f741e434f8293055e0b5a41fc3c90f321ca4008883f18ea1c9c1e589ab133e31ec3d4826f1346042408181f70bfe321c6488cd918a231ac24d8fb319a532461e5874f0e5210a41ad947b1f7e2632643ccdb18ba31dc1ad889098f71d443a485df0cd2336c30f8423114120fe1e5883e98eb1ca44d2c3cb0792269262cd4db1a1d311e383870b1e092376a738f571a1d1ea6383870d0e524b04139823d04760ed208ccf2302323ac40c147998f521e6446e838b0e0e1c3416882cb19060edc65383c907422dda46ec7070e1a1ca458e83c305960edc56c47998f521e640d0810f00221ca40e581c91a12317407c803911ba2c741e182d105963c4c65b8cc30ef63abc3df833f2182343c18184f291bb00441c582d1196d1e66008872905a220fc0da879907160f2c58e483f8e5226841e489e48f530044383870d0e520b5416882cb0f5220fc46e83b325812376087823d1e8520fe0878d091986317465b81b501f201c41c587790ef63aec3df8fe32182339c1818fc48f530b2c16882d5002204d438681a125aa178c6848cc303ae317465b80f900e21de475d8fe319ce0d1c8d0479b88aa2c0a3cccc4b094e32da3c5c729134a11544ce478988fe16da3c2c0f901ee33623b6c1190305074e13c82b68237138488b86928023046c008856b0ad2074c09e83c903a627d438e89f907ea497a0e9c5bd0e0e1ca4385876d163a2cbc59d8b350cee1cd436c868d109638c441f925503a61a723b6c7290e0e1c342e789a51356269c3a0928f2409046e00887270e521db408d4777a5ee22623b6c0110e4e06e41e489da8c6753cca7a82670289120e4408e311112215c383870b230e49540e9c46d0c3e16c20c5cead0d1905163a88749214203a208dc1b9133d00462de8135010600440ed409f9e7a01da04ec76d22ba01da01fc0530e4e327c624803900ee1de440088af19823284274846a802304d439387290eee51749418c7b026a16f4041877703a6120c3a8870b0ad6004401c803f18aa3104081879904e100462b585bd0eee1c2c3838c870b6e062c09a945d18f6020c0e994e709060684393801118ae315424b8c5b09fe027413880d301d6040c0878c4118a232cc319843f0be211ac62384c9023607fc04f87890f0a1e2c770877d0f361ea440f81451c3e23748f98c608c67310462d87510e9e1ca462c84f5099e18cc56a81411605027662a81350ea21c2c04e8799841a17e42748d0a813b) (ReplayFast.packedGroup 6 0x73478851a1811e13f43768d6d1c9e423435284b2a2bb0eac6ac5159849206627c9c4fd01fa01940458eab1f2645746b54f9389fa10e47708473115e162c3e380671f2608a411382251abe35446a9808f21160e641d58d590d323a846b68d5b1c9e0f8c74b4f939d56019404584fd01fa212440d84a701fa13f46b491591f253aae1988eaa9dbb09e419884ff00ca03fc291851d1ad635940458edd1aaa457611586411092206c27f852f22b3127c8544edd811613fc0328edd10123b847548ee5056608d411883991aa23f7c6a94ea380ca357407f803b00ea1de44008ebb1d463564198827921ca0acc6b683990a4614746b58d65218a22bc11a82310b1635448458d529d47357407f803b00ea1de440084fb0d2e35b4291851d1ad6359404588af0b16165c2c78d511ad2072ca75942b0756354c6af822f1d4545460cf8d50a27f3554894c42f1ab9251628589451ad5449e2118d5e9e5f0c1479782dea22f1a941708d5a9fe73fcc24f84351ac13e2616a8d5c9dbb10e428288af08e604246b686991d570b346ac41098b163b747558d5104760422755c5930fbd042608481c9285606748938d5307320d241aa834f06a612946ae8d5f1ab635646b380ff04fa3aaa76ec5231ad6163c3efc4a71ad1188e07c80748a67022476e440d862a12946b343158dda03fc149833f0d3214346319491220a1f7c40e835d1c3e14cc1fb840d0c4618043a38eef0fba1cdc39c8f890629441634c850d1dc21f1c23990f580264502872c0ff21bf0cfca5450a189c64d324a2c50509fe35946b380931289411643f8d509e6301e4689480d9aa206bc79846df884e357a34bcd5d066a03fca548d590dda13fc63182c71aae00ec03a87790f021e0c40687e1103e0d7470f853306060fdc18284230c02356c6af82871cda39ac6a986a5010e1b7c6fb86970c463bba7f9c2cd05a635649108d569fe310bc6aa4fbd8a0603e43768faf00f1261e4c289870b96262a7dcc3911d1201540b449f1879627c27d1c3f5160526764ce83c707962c0a7cdc5cf0ba22fb27c0c5e31f7936ae204840716892d1e2048b468b47168c2d4828a9a4b349469c81ad1b5534960e08d249a434fbc2038d2108124fd27abcc51084e314a7a8cdd728453d0ea0290389e7b063c0eb4195832a3c8e39e85b483cf18440f34da58c3a13ba4cec9cf07922672269cf231b4a134c6b34f2389ae132c6b24ea3866637da6f0c0f91d463782415c1a70309166e415859a9e3f46dc6184f05844e164c0c24ead89fe46ca748c05908d53a3e07690e49ccb013c0b74e3580ae05ba6f0c4cb29013716393801d1ea136de72c877f00ed366e07c85331e3e3c4a6c7c1f12391269e1fc89a69af70fac12183e49af309843354d21880e10245a141f5825e07d2684cd8f1f023482683c6070c122eea47cc3c911f133ee1e488fa99e3058c30d9354996b05549aa48ff91fe23ea474c3c911d1257630093cc928f0f244814943928617042e5895c9287250c2e28946994f035c0668270994b14ac32648ff8b8223fa4a7c5470b8215c24a5c08d012235ea462c8c50b9e253a460c8c10b9e252a651c3ed1ed9321e873819907690086468896711ea25642e680d700420334046802b004e0064014827304ae328c0b48c8702d9328e046808f0432366c09d88e699230084046802b003200a4643c61126a5320e04680911e4d320606d80d70126023c86f4c75811a024462dc74b0651233e30288ce98b31c848944c4f8d9a39023eac31305ba50543ea4c458bca3a4a571c6e90d8507fe6bc81ff1b89299e048808f1f35269e301921c92c323441e0893691fb18dc46ec60b0bf1233e47a8958907f036c06c8093012243d20fdc1fb04b51f66048808f20891ea615293f88f33182442f478b805e15747f8876da2a217ca33ed31d223919ee18d834707d6090c074466f8daa1cb43a190a7239e2222321d2dd14b918ee30185ff14ad114e27c84f508a212ac88943898c76190c7324321862e0bac9b94317806607cc709420d896a18ac2f941b585de467c0d9c32903470414059413d8e3e43ba08cc3ff0c06217a01fc13d0792046409a803f027a06d40d18317036652c4190838b192e10946568243068e32d407e8011196e1d44110810502864414106896112be536427d85eb010630440e88c4b04a219041d58df71972329c727833f19750c8616881a2862f1c9c1068bea836704d41068a66834704f41c58389007e046400881350ea21c9c38e81a30366178c2f58beb14ce304411085ff012a30742958bc721022b141ad82679c6a0c5a0dac13d077600fc08c8135027e2dda09ec03f02321ca409e81b516390836383870d1d22064416481d08367336c2178ca4827b00fc0d08119002204d43938729027a08345828b150786068c0418ae303b606cc2f5803900ee2c4c3bc8b170bfe14a4400872f0cee448c4418889109a410c42b907908a60a4c23882d7055e1a8a106c119007e06d609a813e8347328c2178cd8827f178c819413d807e046409a808303b6178c1e1872915b21c1c38682cb076610040088b1724e62c6a09cc455223900fe01f83cb007e0f2408c803f002204e430f813c8273046409c813f007e0044450413f884a108c64c413d8e921ca4393899f18ea1d4433789a30bfe04fc3a8870b027a17ca09fc72910a2))))) (q (q (q (ReplayFast.packedGroup 6 0x357c6a99091067a0e8c0438ec9034e48ca001cebd1ace08e46aa84ff01fa000c689800d0fbd08e675e8d6709fe00946ac8015047208fc11e8d131aa635ac6af80f90b2e2272006cebd1ace13fc0128d590b2600346aa8015047208f46898d531abe03e444e400d8b263af46b384ff004a3564031822301fa19140d58eab0f4e3b3c405881f106e1eec23890c90a5e3ab42e985d51c2e003430283f91dca0cc409e4eab835600946ac8f0523223aaa75ecebd094a344a75ecebd1abe092c6b59423048e35441219091047a355407a8497091635846b1803d239a464a75ecebd1aa208ec8d04ebda83200946ac83a3067a088c8bb8ebd1aaa03d47ac51778f4a3aa40128d590746088c8bb8fe101ee355c1688d5ca84708f41238d55034e3542894d423004a356403182231d86021c6a98241048644a286bd0d7060144a64068d5e9d570e8c6af4025804a3aac6aa8015047636dc6894eab9d5606ec012d1290f3a53646ae82c9004a357c8d0823b1ec23af207dc0fb01ee042e6aa80151a250096894879d29ae088c12382431aa2424408581811ada00948fa54d9885e108c6aa823d1abd464611182470486092c6a89091232235aa894c77929b244a468954d985960b1c6ae8d5701ee01c2a6bc2c72252344c1cc8d57007601dc3bc879d1db2357c1cc879d23423af611d82391aa23af46a94ed9847a091c1218d551db23542894c01522523552a5dce590efe01e2a58c1ad1a2552560d48d54a9071d5c6b654818eae35aa215cd6b049608fc2158d54a84735a40d781bd04763552a0cc1bb1aaa08ec6dbc1ad1aa1042e6db823d1aaa042c0d38eaba252344a6dbcd5f1d5636daa0ad4231aa936de68981ad1a26357c1a0842b1aaa08e411f8d531ad6143c6db803b1aae0b14a0a80f71ab936de11c90911b6e3f5a085c10b22530b24894410b849635ac28782431aa6021c1118d1301ea5204a0c810b1ac5520619a931c9db33b646a95423884e3572a0ac11d010e088c1cf8ec88217021c8638f410b2200f46b484851ac100961438d5b04fe355c2c58031005200949fa8d630b2e164c6b58d690a46393c125810b21a249b408a53f58a4212029e6c247033d4f0e6aa83ab08554dc60878f52a6a70d4c16682cb058e344c6ae8d570076453c6b184ff0c461de43e787f926a603947518ff0a6a735741a986e50d4a0b846ad91c52683359421c84b2a66b0eac893514f80761494243914f1ac21a9431187790f9e1fe41708d5b238a359426984fd086e12ba98ec2cb1ab9453e1a985210dc93fce00a8ff09fbf10e42394f61873e3542755c2c91ec104262488d62802b124c6b180151abe3e2475582cd1ab23fcc6b682d31aae129424f839d2316359c6b087cd09fe10d4405810908e10056166823d05aa0b4c6ac8d5704f200546ae833123161f344058ff31ada0d544a281091f22127c6b044898912359a7b0c4231ab907262488d68802b355c1cc8d5900c60e846a88fdf1ec207246a98117033a127c24984a5010e162c6b08d631ace011c27f84351f820052508c4271aa9003e1198061074620ac7728ef30f8e003c15d482b8012002c8a7433b9aa20eac6af410b8216344c01d810f1aaa044c6b380eb01a6089c0d3931d1ab20cec27e84ff266a35946b182c329260e642c58f131d6220aa19dc0eb0216344c0878d55263a35640d382270076022406a80d318ca0cec6b1934105860e647898a110ef20ce43ce8d5f030a0e941d6858b276d0cee0878d550216344c0d382270112017c0898d6701d6000c2cb80711ad61de43be884923de0cec6af934d9f1635b29a0c0eb0216344c0878d550062069c113805f01aa12042c580710ef21df43ce91ef030a357c1cc939ca66b319427e84ff0a0235946b18d6b0b46524a98ec227066e3d6297bc1a1034e065c6a84f2f865e3cba96ec2cb059a1a5c68951518b16165c8a85233894e344a90ec79d1c4a0e641d58d51035a0612902c5ab1ad523f612586bb11f9297e7ac8d5891471a9418047b3812635942528d67092607346b1449580ce042c074442b884a357a037cd6b00de163c6b481cb1aaa08ac75d8f730732068402f80eb084a357c1d58d5900f21dfc3c187bd103e10ac424800b056510ae11580eb01aa03440678c6306623cdc19f8d670c82228c12d852f08561824877406f9ad606447b988010f66355403781db107211c421a8d6114be12546b34a5f845619043134807881649ca3d9c1a1049e427c131810f04d2072c6ae8d690c7a163c52f88071f2211c4419842908761ecc2e951ef81120ce47724f73831a01a40d0839909f648746899233240a47bc6b185050a1a3dcc6b28d6d1ab2024c1a980e8a3df06448f7928f8916359a919c191246647bc6b3523389f606440c684891ac6142c9198d6aa4df122c6b14f3786620cdc6ae8f371ab549b628b92338ca218da90ec1c9243a359c8d08d5f091a358c286894506aa35b290ec19123dd48160c892050102076a902d09f23df13fc8d9c4fd1ac6524c6b24f73817a032427d85050a1a35946b6809301d20d3c6ad827d1ee60aca8d0c4251aa93c460e58f10a11f3c848474f9380d631940388f131aae00d413f803d00663c846b041cd81fa10e403284fd0116019c16a8d5d1d563e4c408881d1dca08a41158227044a357c6b58d511aa604a48d08ead1ad2) (ReplayFast.packedGroup 6 0x204c34a869b23ee078445784ad079e0f542ca8f3888e709f427d81291aa602ec8a086990f9a14cc405823108e635ac21c851b1ac904b6094812d0216359c28a85110bf5030627d82c51ab204a46a980bb018208c41128d6b1aaa148c28f80151ada358c8f38d12818313ec1628d5900c604a46a980870176032c3ca8ee50f2e1ebc7548ee1102603046b687f30a32358c34c90f508e713ec23947f38252354c04380bb09f60b146ac806301961ebc3cb8813018235b47728ee1022e00b46b2881b06020f348fb87f29037359427d80870176018c3cb88130d4a1e4a3f9cd6b0a3e358c34c8fde8f2713ec2598439086e19146b140c189f6045c01685210a4614746b18d6b1aca47dc21c80c085930b146ac80630252354c043812b0176045c0168401045e1e4c3d887f30f5e206c27d85210a4614743cb8d631ad6359440991f708720f4c16484b290371ba43c947f38f261ec40948d53045e0b146ac8063010e02ec06587d11ad61fcc27f84fd1ac635942d594928fe71e4c0948d53045e021c05d82c51ab2018c3d880cb004e008c00184fb01d21f446b58d67213e3d2ca0a47d18a02142c3d9d28f1ac51ec60118027000603ac08580e90a2e359a3c9c023004e000c6b6879301d6042c3d880e885931a941648d5a8f2735b40948d53045e0b146ac8063010e02ec19687951dca3aa477087b30b161f446b1869908f2004c3c947d18b5652023d9d481058a356403181291aa6021c05d822f065a3b9477087951d5200bc7db8d630d320e7415dcf8d05750cb609581290a1e14342848d6b1ac6359472e949285930f9c18042c5a9d20eac6af8023004e000c16280eb021603a46b385170a2a52046b642c5865a358c0948d5329d20eac6af822f010e02ec3d98d6709fe108c6ae82c50592355c689803b1bed1ecea7483ab1abe0cb46b187b31ada008c01380031dee46823d9c023004e000c96e8d670f6203a484f8113227d1ec66b3851529011da61658696865b53a41d58d5f032600bc9fa84811ada147ca4040c189660f3445140bb865a00b406080bb058510ae001882d02fe061c6b5858b0b2618dc6b48655292902ee1cc80c1018a02ec08b82cb1aba0ccc6af83ab1aa210ac373cff31a2510ae0d6842a8d6f00bc01691f50d6e0dec92693f489630f8c6a940c38abe04ca060c32d1ab20cfc6b680c10dce356419b8d5b067a357c06183e3005e009c011801b26ae030419f8d6d005a319435c84b11ad61da42ad924f0b5a04ca3b4c55f11f912c66ac83371ab60cfc6b686bb1aca1a9419e8d5f01860f8c6a983cd066235740018027065a030424a8d13004642e46aa87b31ace032408b91f70f5a1ec43be8813096612c400384392152358c24281cd1ad1030e6ac8003067a357c19b8ebf1ab503066ac833d1abe0cb4001841b067e35b428e8d650a42358c21c85231ad6008c3d98d67066e356c1988d5d067a357c06480c30182045c017801b004e0f349ab83e31aa647dc3d687b1102612cc8d486a51ac246e46ab82790ed200ec24f8d128f670cfc6b680030a2e3cda313c63d0a021fcc2438d610f1a189a3d3cd130c7a140408584871ac23b543c687791072189a3c6c06d0c7a042c118822b046e354c6aa8d5f011e070476a8783103e07f428c90b91aba146401e863d0a02366c3768f7b1ad9190602f863d0a02042c424881b03fa111428c8f7710791756030806322ba35422e9c5030a1a14246b38d631aca024c443442ba97605fa158c425021e355211cc50306823b920fec10b0a4a359426984fd0a5d073607a81bd1e25042608481c985963562084c1091a2613fc085806500061a646b6852306921b947c586a51abe072476680e91ab6023c13e87d11aa5072619e80691aa208cc7ac4109800600546aa87b3039a359428d8f33092a35641a486991ad9009676a8d6080073af46b380030a0210aa001cebd1ace042c0128d59044608e41588d550f1a344c0e4889d1abe091c121824b1aa2354c8488d6b0c8206a40018d690b223c243c8818103fa0cfc3d388370baa174ca51872d2471000e3c68d130006042244ec2b1234106ae0d58d6883933af46b3810b0006358c0128d59010e03046a98241048609146a88d5f1ad6003c2c881c88f1b0ac46aa8ebd1ace042c0128d590f1a021c00080091aa609041218d511abe069c8e68fd28fbf01e43bc879d1f051e361588d551d7a359c08580031ac600946ac87df1ada121c6b0878d067a0cdc6af8d5b0496508c8e28d6b1daa134c3208f868f1b3af46b3810b047200946ac82230f191f7e75e8d670216000c6b180251ab2018c1119419067e3b943be87bb9daa1912158cebd1ace042c0128d590446005411d823d1a2635449298d5e821703e407e810a8473000c6b18239047f124c6894239847200946ac833d0562357ca1194bb1db108e60018d63047208fc322c4871ac108fe01e91288473000c2478d6280070394071800d1d7a359c11c8d13004a356403180031aa208ec6aa80fd09fe09046a980870446091c6af833d1dca1df477094190d323c4c003847284733af46b384ff000635441208d53010e088c0128d5900c608ec6aa80fd048e357c19e8ee51dc209246b580e501c6129c6b4858f219200363748d6c80073af46b384ff004a3564111800d1ad208e46aa80fd0006165c6b5824b048a)) (q (ReplayFast.packedGroup 6 0x8fc6b680c31ab203046a8822d0176009c00183490f62077c24a8f591a25077e11f8d6d018235441168087004a358c03080bb09f6147429187971aca35ac40584390b2e11c2094c0c11aa2030c6ac83a11aba04a40618d59004a358c0608d510046009c00181df1abe078c27d84ff128a03a484f8d1310fa35520f1cd5d03be357c07d823f1ada03046a8822d010e00946b180bb022e008c01380031de6162c2cb85931ad635a42918e4f24da4344253811483bf04a407d823f1ada030c6ac80c11aa208b404380251ac6018405d802d03c61e3c28981df101e356c1e683010d4a1aec9a041e3804a358c0608d510046009c00184fb09fe03a46b3810d213e344c8c68d54825308fc6b680c31ab203046a8822d0176045c1aa834f1abe356c1e9812903c508fe0618d590182354411680251ac602ec34c850d0ba60b146ae80fb0b220e8c11f8d5e858b174c0128d63018635640608d51045a045c1a183471ab6357c1e983a3058a226a2e9c0251ac6030c6ac8699018235442e983a10a65174e0608d51018635641d08591804a358c28680c11aa208b405d808700c21e5c40587951d52030c6ac8699057514ce0128d630182354408b8023004e000c075810b01d2359c28a85111ad6396c6b240c3818614c607d931c818714c40608d5101860d2c1a883451ab6357c6ae839f0a25030e06081dd005a030c1614531804a358c01180270006143428584ff1ada35ac6b383531dee3d2c89f40c386f6030a139c65504e5077e0128d6301823544043822d022e02ec77985931ad2165c6b58ec9034201843c787ab084e077c6aa81f71ebd144e0128d6301823544043822d022e02ec77985931ad2165c6b58ec9034201843c787ab1f3e07dc2138f5f1aa9124e06083a11aa108fe1a3834d1aba356c07d8532830303046a88023004e000c0c04025804a4a3a0c0cf990226357c79983a31ab100960178025090203046a88023004e1494085823f1ad616742498d13035e06040638227046608b46aa8d5f1aa642e46ae84871ac23b543c1881f08e614c42f884d288e71bb49a6440d807a37841b5c5f11ac906060178025090208fc6b5859d0182124c68981af0216162c6a88117030239643bf87ba847f042c0608d51046a140411f802f004a12042c580c11aa202ec08b840d03020dac3c8440d818236da0c1c3e31ab5009601283990182354401680e705860e846ac40258182354405d8117004a13ec28f85190a2635ac6b28d67046a022c0858ef30b2204b62478d68804b03040c18e590efe124c68980251ab204b46ae840d07ab03ec3dd412d804e000c632812d068a221c2e983d51acd00962498d13030639643bf87a51d5202ec1e780251aba02f409640258182123c24381af004906ae0d58074879f11bc0d5c0050565060e0608d51035608d41138d6b1aaa005468983cf0182354408b858b0b3a06bc0c141ab8182354408b817f035652c2206c48f035d06ae00a849103563552096c0c11aa2018405d8117005e11cc1a383431abe356c1198089025a103477246b78f4644ca239c0c11aa202ec08b8023004e000c074849501d6043c6898d55034e089c0bf8ec906d73964000836a87ab13f46b68d650d6e1b92196c0c11ec104b67678f77030d04ae16184810732162c89d41298f5a1f1c13e83a305650306060812d1ada0d4c6ac83551abe0d3c6ad8fa7018204b46b681291aa60d546af834f1ab60f4c0958117058b0b143e2412d87aa1f14060812d1aba0d146ac83471abe0d0c6ad832d1ac60e7444d432d818204b46ae83451ab2018c09581291aa6021c05d83d5065a1e3c206c10b251d0f560948d53018204b46ae83471abe0d0c6ad83d30256045c162c7ab03c504b6060812d1ab207861a89126825b03ec09581291aa6021c0968d6b0a1e078468982c50926358a162c0fb0d32425c2068d5683c304ac03181291aa6021c05d8ee51dc21e54754800303c2358c34c91411c46004c002839908f23b0c2c581a10339078609581291aa6021c05d8df7007a1912096c12d0a0614343d9412d80c603ec09580c10252354c04380bb005e1e5475481e11abe04ac0948d53010e0304073802f025a358c34c91a683c3039c1a68d5b04fa45040968d628257030407380d30252354c05d802f0046009c05c8231044a08bc6b58d551abe393c00a83511ada344c6ac812d2952358a060c1291aa600bc06081e11ac604ac1188d6b025b16ac240412b83c2358c0968d650252354c043812b0176524c2d08e5d090e122c2498d691ad635846b386411a2507860f08d6d004e008c00180c101d203ac1628d590252354c05d86990a1a0f546aa822529210f5607582c9802a52a4689412d83c235b428480270046000c06080e901d60b246af82c51ab2018c0948d53010e04ac05d8117025a358c1ea81931cba107c6b583cd04623ae48fb43d5825a358c06083cf805e1202096c1e11ada0b146ac86990259078606086e8825b009c0118003018203a407582c51ab204a46a980bb0a0a52441128d55002a1d9468940c1858a356409680c11ab613ec03181291aa6021c05d81e11ac6147c28c85211ad635946b682310d4e1e5c409879283c30b146ac812d0182356c13e84fb00c604a46a980870176045c63184731ada148c28e8d6b1aca08c421c80cb1dca1e5c72587af1dc2) (q (ReplayFast.packedGroup 6 0x1e544248ee51d521de4770847122a2163c1cc82731ad100560078003045608d46aa8d51002a030468988af1012202c754878300f206ac0d08180830b0cc41ac851d1aca148c6b5808b021613ec07380031dba344c01d8ea31bee08ac6aa412b846a08dc19d40c98596123c28f805f18ca357406484810b1616ac2d18d51035e0f543bc877d0f3a08e4161812b0732354c0c282331abe11cc20686448473042c1a8834b06a6357c6ad8d6d0466022411c40c9887a358401e84451aca147c08580751bc21bb46b6835301910a267e68d6a847f09dc7978d5a83e7355c06a80d31aba1b948e2911683c70a241d482c283bf003c001858b0b2635441d5819e830f0cc407d800f00061df43e38079079e06840d781818732065a0bacd61007a11cc6f08d6502631e0c2de833101f6524c243858b1ac2189c6b585ab1aa204bc6af847310fe08b42068d52825f3544119880c81931e0c40f87790ff213f42438d61215210dc70f84af1bda35b2061c03b066a03eca5480751ab21de403587cf00060cd417094a91ab622e46ac40b98186357407d85170006129424584a1092e344c6b18d691ac2070403c8435025e1de43e788011d7604c408881751ab202e46ad809129663d4c0648d51018e259205cc1110a2e003c0018ea11be60e646a8819f1ea6162c05c847082eb000c03588b9058e1b946ad8d570d4a0b82098c0c3227d04be07d8355069e0d4c6af8d5b1ab20e747508ebb0ef2129468980cb838201e2064c06700d2411468940c38a2e16e2060c00f0006162c2c78199039635a205ec05f1c4a1b8c6ad8d5701120ce401d8ec281771f3c05d8d5b0d4e0b1c6ab82e1263902ee284931d050e0d44045835901f60b1c71283ab0baa3544424822d1aa60f8c736830100c31b2c19540259a2602f406380c900c202e4001802506923d2a05cc0931aca1414937406180d6297a012cd551aba1b7c27d8f7a801f00946b180c31aa6003c285850506d635aa007c00f025e35ac05c8d6d03c6077c0f980c11aa202ec08b80611aaa089c23c4061801e02e46b681e3025e35ac0ef81f3019635640128d630182354403080bb0046009c00a94611a2635747bf81311012202c7548783079e05d403c4131804a358c0978d6b03e6030c6a988af06d502e6007812f1ad600946b180cb1ab21a640ef81f30182354405d8129044e0b246aa400f83e6032c6ac812f1ad6030c6a980c11aa202ec08b85f11aca022c05c800f1ada0d546af82331e59003e05c80c31aa604bc6b585f11aca07cc0658d59004a358c0608d5101761a6400790d31abe1a9c1a68d5a8173039c0f9812f1ad603046a881170172042c07d8d671aba06041a48343030e35b46ad879f101e04c20f9c0cb1ab204bc6b580251ac607cc08580fb03be359c6ae80e703020d241a18d6d1ab61a64899917b026107ce0128d63018235442c98d690b16032c6ac812f1ad602ec0f982271aaa00542498d13295235b20f9c0c11aa2032c6ac83a1004a358c0608d510b2635a42c5812f1ad602ec08b81f3047e35b40f18493292a3b22139c1ab246508fe0658d59004a358c0608d5100c202ec34c832d1dca3b843e382ba83e704bc6b580c31aa608fc0658d590182354403080bb1dca1f1c0f98d6d069e3a846ad41f3804a358c05d86990571032e065834b1ab6022405d83451aba03ec0608d5100c20d446af82330f2e204c1a98d6d025e35ac098c0c31aa600946b185f1113e3592086c1a104e606ba065c12f1ad6030c6a980c11aa202ec08b802d0006077c065810d1ada078c161839903e63bca086c131021905de0d6807882630b3468980250ed2358a065c10d004a358c06592dd1ad9032e0608d51026205dc0bc812f1ad6077c0128d6300c202ec08b81e30a46032c72c842a826303046a8812f1ad6077c0618d530176045c0168003065a04c40f9c2331abe07cc20d44938a464342196c12f1ad6030c6a9823f81160daa098cec907320b0a086c12f1ad6077c0618d53026200946b180c11aa2018405d802f0046009c0018d671fce14546aa80e9044e043468981a70be2359404584390f1e3d04407803d007612b46b08d5709923f420efc023004e000c075810b01d214546b3412f847e04bc1cc802d03be3564162c351058504be0ef8d59047e0d440608d51046a00946b185970186354c098812f0176045c0168c650a623bcc044808b1ab635941f1921305861af41d6871a847f077c6ac85311abe00946b1811701823544196882d1d9e077c6ac82350b2e018405d8ef323de356c1a581e32905077e24981df1aba00946b1823f1ada1a6416280c11aa208d42cb80bb022e14cc4158ef2858b00946b180c11aa2045c1a183471ab6357c1d186b7105908fe0ef8d5d0182354411a80251ac6165c0618d530176045c00183490f62078c3c88ef3047e06841cc83a31aaa357c087841503d209aa0f1c0c31aa600b4044808b1ab6078c6b2423f83be35741a487b10182354411a80251ac6165c05d811708f1077e0608d51046a00946b185970176045c07d81df1a2600546aa82c51ada08fc23cc1a90f2108fe01680890116356c6b2823f0d764cea162c0fb0182354411a80251ac6165c05d8699025108fe0618d5307c61b7a0efc0fb03bd078e35d81f30601077e0608d51017608d47ac41299fea523c23c40c38252) (ReplayFast.packedGroup 6 0x3540c28d1301f6042c08a826900f21de431b806e81f703046ae8331030a344c05d8d63001e000c0cf81991ee600540758764818302ec6b1800f0006067c0cc8f7303420e6400a80eb030a344c0608d5f0756356403c87791d763fac00a80d501a61a6400640c18562005205dc48f001e000c0cc8015030a02ec84f81da8177003c0018199002a061405d80c11ab902ee0c28d131ad2149400780030332068400a80eb01aa0d6408a826900f21e0c40f80bb090e3584a4981fc8183043c0ed40bb8c7a18dc6b54015830a344c0078003018200546b181d31ace09f405d851f0a4235ac6b6822b046a35546a880fb02ea05e46b4863d1f7903ee13e80151ac602ec28f8d6b046a35440c28d13001e000c0d081c1033216846b440bb84fa06146898003025e354411a82271ad6355408680151ac602ec6ac827d025e35441198d5f000601b484a8d5b01f61de475d8df2825f05d40e98d67025e00546b1806d018202ec6ac8331030a344c0078003033e06641cc81a101f61de475d8ea105660ae46ad80050122524c7a680e91aca35841a7833b1ad903ee0c28d13018203ec03c40cb819635a20bac2391abe09f40e98d67002a358c0c28d13018202ec6ac80fb053a354411a8d6b0b3a35a40d78079090e05d214ec58b03a6359c00a8d63030a344c2d085ab1ad235ac0e087a6847309f400a8d63046608dc11c427d83a6359c09780151ac601b406080bb1ab20cc40c28d1301f6000c13e8d5b053a358401e82731bee1de4045800b1d7635941598519212a0e746af429d802a121c6b1427d825e030405d8d590662061468980fb00be022477281851a26030405d8d5903a6359c3be82731ac200546b18485030d09ce01e862283c3089c6aa41d3802a49ba097c0151ac64a3c1398d6b018202ec6ac833101f6061468981d303c204bc6af80151ac601b428184fd1ada35940498e4e84e7030405d8d59066203ec0c28d1303a607840978d5f002a358c03680030a02143c2838d671ada35941aa8ed083c300546b181e11ad6140424441e1802a358c2ce8489002a46ca0e9c0151ac6003c00181e103a606620f0c0151ac6003c0018f73033e074e2d587d11ad505e60e5819882171a6405c4015802a359c06080bb1ab20cc40c28d1301f652a405cc0b91ad9005623680c10176356419881851a2603ec00190e5002a13fc6b6810b1ab602441a780e900d235440e98179011647146b2417980be21247728df71efe1de43e3800500f205e415941d3846607846af410b817635640c28d13018213fc8728d6d08da0054007810b1abe0d540e981e11aa23ed404780931aa635941188225087235ac6aa8f110dd6061c35288110965078611a8f8b1ad5074e05d8d5904fa022427f81851a26030419880fb00be003c00188491dca3dfc3bc87c70b1601e415981a102f2074a085c0bb1ab209f404484ff030a344c060833101f6017c0078003021621247728f7f0ef21f1c2c58079056606841d181d383323542085c4ff030a344c06080bb1ab20cc407d800f000608cc6a8810b05661f3475d877908de01e400381a10332162c7e0410b81760e746ac40bb8176078406040c38112017c01d830504f601d43bc87810f9e1f8417082df025a101436b8848817701ac001810b1ace3b446b280c30176358a061c10b251d02ee0858d6700d603040c28d13000602ec6b585151172356c05c8d6d0d4e030c09540bb8a0a022c0858d67018203ec0c28d13017235b419a80bb1bee06ae01d812b858e355a05dc1851a26003c001812b046e08d46af8d510176065c3bc8ec48217042c6b180c106b20614689869726a635b2096c32f0355042e06080fb030a344c16380c91aae35ac01d8501021635b437682c90259042e06081851a260b1c8a78d568183042c6b38d5d053a0302085cd5d091603060e48d630182125c6b08435017235b4910810985a2355a060c0c10006359c08581091ab6024479981d31ab104261398d651ac6359c0e48109030a344c76d88091d523522139cd631ace13fc0c28d1302160304084800301263ccc6ac81d304e6356a0e9c109030a344c00183431d9a0d8c03483191aa2355c1d081d284e70cdc3b240c19ac6042407380e101b60614689800305a20b2c6ab8d59007609cc6b691430f9a3aec4058779234a35543118d671e9614446b58d65112e432c0608d5084e70614689803b001e000c05c85231ace35ac085909d22a20e640e94109830a344c007800318c60b2c6ac82d11aae00ec15d8d630d321a6c34a8d6d017213cc6b3830309fe042413986231ad61de43bd88011d761fe43df90c1070a0dac28e8d65087222bc2ca91510e0a0e6442e8ea106590dae34c85b91ad90d76365875485774a3c14ec2cb1ab20a742908d6d067e0aea19dc52509a6378421b86230da61de43fc84ae853b01b40c28d1305a2355c01d82cb1ab209e400780031d9a356c04483370c461de475d82b31be60e646a8819f0b560a746b5432da79612ca18ad2f71aa90b2631e8faf0c450aee28f85191ad63594045829d890e35842478d69030a344c3c6864084e709e401d8623053a1f043c041d383a600ec7654239a40a35420d5c30506b906167f98f88802b358c6ac80151aae06146b690e50dcd00561988065021613ec0078003062a35b428e85231aca35ac0458439002a)))) (q (q (ReplayFast.packedGroup 6 0x1c6a983e30835001e0038d51002a0614689800b1aaa069c07587de8017000400a810f1aba0ccc6af832f1ab60cd46b683311ab203140038d51030a344c0058d63001a1de490e858b03be165c6b484931ad5003600a81851a26001c6a880eb02ed002e00083331abe0cbc6ad83311ab203140038d51002a03ac06a80cd030a344c0078c651c4a0e941d693b7035a162c7c9921d0ef100060038d51002a03ac0c28d130002031c005800d213d002e00081850026005408a800b24dd004e00080c7000e354400a80eb030a344c0898d67001b297c0058d63030a344c28080c91ad5002e0038d51002a061427f850d0a16359c84f8d6d004a35aa000c0071aa2061468981ad000100261b883948003001c6a8800903c2002405e87810fc21de440087cf000e354411a8d6b045a354c00580131ab200040378d5d002a427c03883a5075a01cc6b1800d1aae02ec6ad828707c639b4030c061242502ee00a80eb05c204b435286ed211a35b2006c015213e001c6a880cf019a0614689800f18ca00346b084351b4e11c46b4858b0d2e124c6b64073802a427c0038d51046a35ac0c280c91a2501c600a8009017a1de43e780071aa208b46a9800b00263564000806f1aba034c0018efd1ab604ac13d8f2e8013002c0098d590002005407581851a26017c0d58ec28003001c6a8801501d6034c0c28d130006022404380bf000200246ad8d531e260f8c3bc879d1e5205fa009c0071aa2004c6ab827900e21de475d83a1056501c60098d57030a344c01d80728027061468980071aa206b40388d5d0016001c6a8801501a6061468980030176004c1168235044e354c6b58d55213e02f43bc8ebb0182358c8728d6d23e60e6420d8ea10305030600a80071aa2089c6aa909f046a35ac1168d530016035406780cd030a344c0078c650bde03046b084730819030602c843d00660a0c2d48f4c817b005407581851e61004e00980148177001c6a8801501d606146898089010e02fc6ad8d53232a1f2a038c0071aa2005407581851a26043c6aa82271eb101be0038d51002a043c6aa8227002703ac0c28d1300be3a7a005c0071aa2005407581851a26357c0058d5d021e35540d380131ab20e8c75781088017005407581851a26017c0038d511abe08cc0058ee50f8e21243bc80131ab20e8c1e74013830a344c0d580071aa2357c11981851a26017c00a80eb1dae002e0058d5f000e354400a80cf030a344c0078089011600040048d5b1aca004c6ab82812336358403787790f3a06b47eb406f802a03ac0c28d13001e000c1398f13213e0c52009cd5f030a344c0038d51035a06146898009000e3544119801501d60e7c038400b9abe002c6ac801300de358400780891ab60a1c0458d65002a033c8cd8d57010e354c00480010732001c6a8823301d606146898071035e02ec3bc879d090a358c41685f11ad502ee0c28d1300e70054075807480e305fc758807080df004c00480010732001c6a88233002a03ac0c28d1300de35740878d55034e4374789406f802600240038d5104660054037909f142101be1cc80071aa20614689806f0f3a06b40bf406f830a344c3bc82728027001c6a88233030a344c1cc82cb0ed63572006c27f211d002e00382af0761001e00a81851a26001c0878d550376005406a80d301763564005833f0019002e05d8d5900263aec03983991d42356c00a8007017a01bc39e80c1021e355407581851a26017c159800b1092476411284b08183005400381131ace01bc27f8501240a358a05ec0bb1ab2004c75d807307323a846ad8015000e42d46ab8fe11d2e357a05dc073002a001c08793c280e7001c0e48003001e065c00a8007021e01bc0c280bb0026200400a8007021e35540898d6700de162c07581851a26003c27f90c9115e35b46b291c51ab60cdc039822b051102ee0ed85a11ac5004e3bc8015000e043c6aa80eb030a344c0dd8078800f01bc0038d630b5635ac2d08d69030a344c6ae80bb1ab200540758187103a004c6b385010c7a14bc24390a91ac2359409882728027357400a81111fe1001e6ae80bb1ab20cc4037858b017a1de44008ebb000e042c15a801308e9001e0608d6900de162c05e8779100222bc6b28d5d0176356419881851a26005407594a91ada3aec3e780d3019e003c0018c631ace13fc7c88f7d08e2358434d8695000e004c21d82b303e60e648cd82811ab60e6c1ce87051abe21748f982e31ad6444416440c1817a1de475d88011aba02ec6ac8331030a01bc2c58015001e000c2cf8d6b0a1603ec238810b0026045415981cb030102f60c28d13002a03ac0078003017a3b140cb40bd830a344c6ae80bb1ab201bc2c5801501d60e6405e8d6b0b3e032a05ec331030a344c00a850b017a08ac6aa909f0c460f3c0038fc10f9902f600a80eb030a344c02f81290216359c7bf80010c4502ee6ae8003001e02ec99a8196817701bc00a80d318ca064405e8d630b4e16bc05d40bd8342005407581851a2602f43bc8078817b01bc0c881a1018235ac6ae87cf002a034c00180bd1abe0b1c71282c3047e355a07dc50b100211da05ec50b002a03ac06981851a2608dc05e40c180de00540698c650b4a16b405dc28b058501be0078003033e03046ae806f266a3562037c0c10176358c0078003033e06640d0801501d6) (ReplayFast.packedGroup 6 0x9e61268b2304f21adc13c858b0d761d7435e88a68d771094203927115de1aec42286bd910a404459c46bb849a2c8ca2f9165144a2c3405dc55101751ade2e28b388d4f2cdc1268b230c0214ac73046a18aa243ca34dc15b08ce1612187c24d164617fc3018b0d1cf6289213ccb2b166e2cc43908b19049a2c8c92a86d90cee455428988a5114e22a42958529109a216c3ba8aff20f21a3434f86f11f2a011c7c88279161a200c2ff87bf10be0c3c14d424d849a2ce234bd46d1655191639190128c7b19d4346424da4fa020c3968b37049a187c59886d924aa22a43ba8b2b0de20d641e745ef88be1602172c15703b5093659c82e515fe09342f7927c849b0934211824d16720ea638f8b3716620ea4912424d9672243c48983cb078626a4570863d04ca19141f68aef049a0ddc99b84110a7219c2322c63d05ca2bfc59c83cb135217bc59b871f0bd619149f9463d85ca2bfc59c83cb135217bc59b871f243218f2322c52520a10b9629d82e48c47108c43942e596720b943118a2523fa49f2172c2e526be2a4459c8b3706b61c7c31ec00f16610b9659c871f166e0b948b78a252432188c42f8b31114a003c211922485cb18f43a58b2b121e244c228846308ca117458686450c0e28948fe90f7225612d4019943d21024004172835f221d191659c83cb135219c413292190e3e497c59846238c0e1914311463d967218f493e46958c0a4bfa322c5e51619190e3668e2b1521060639181808c7b182c31e8aff0bd6499231ec60b0c7a2c342f3866920b64284802463d8bde182c31e87230bd619b4132921910ee1dd459b9345166118f630585251e7618f2320c6cd0ea918f631389a88c6b17842d9462787962ce2311c60720c22c322f7c6090c0218145128b23284a2c322eac4550a8e04ec89245d395220fc41ff8aef077a28922d7c2c51c4a0f922d3c35b274d16960a086070409168e3f384948b4348341dd83c9172916762ca859d0daa1b641e48b308b3b20bc59986dd077e2e322cac595187a1b7461f45958daa1b6461d4593810a017c07691748b2351fc299c1591d1114c633f86dd0d3d14be7ee84c301d2079e31a81e684cf0ffc04d860904cd146625e94d10abe05a402b804f2231144e33b9255248e461a283c6d524b24472281c6c50d7e13ee1a786e889a743f437744b18db2044a256c6190b01129617b8290892b0da41f7838c892707b4990448984861072242d23d10950c6636c831888f319dc5244477909a4e5a23ac4010c3e514a215c6c91c810136026842b0e3e172c3968abd157e11d49bb83f507da0a4c5448e57154911d636c8389001d11ce0aa81da885711cc5498639158216fc56285ff0e463d44026842b08ea2a82215cacb08562b3a23ad03b1d161004509825507f23db2239cac10bfe1c8c02683f5001e2b3a21cc5631c7d0f3e33b83ce886f187c92a404d87aa172c2df8ac50c723d442ff872315962b3c026873d08562a82026c3d50b9618e45678acb0cee3d4404185bf158a23bc47683590b7a10dc550819103b2013442690790d1a0a4c22882d7058210e423f9281142610ee1fc94a288734a1c7f384a8809b18e47a885bd032223bc476835910b21b648a98191010611b423e86a1055e4b5416b804d280910de31c85cb0bfe3d44391842b881249fc8ff938507f20a4c9fc8a12881b0a4c9fc44058c7a49521e7c8a5079e229a1eacac10c723d449168ac107920f0c5448a97030e0dbc163839087a719dc39786ef10de21c41e7c84d10b631ea1d4c8a50852217a1d2c85b230d0e8e2df9240873f0a5c42687e325e50dae33a86fb21c21b0219ec0730e2a523219dc5bf017d0cde58c8aef065b101c77f43199d321d7a18ac6051ddd0b8e2a884bd29a2161a16fc4bd29a10b267919115032642c215dc3f707da280a15cc72310450ad66a284cf1a850ac66b88dbc853b007401681688517034c96f4289a6724e4a141c62309fe456a13ec21d009e086a139c05500a2087a11fcfe9115d08e6093928a846b184c0ae85830e32154c2aa8819072908b635587ef07ad08ae8d78f5a8207013c95f40b38206013c05941fda4d64ae20f9cbdb230a2d720f0c62d03cd077e364917083a700c417c82ff069e468a0e5c6cb05de0ca20e4c52b0ddd06be0c6837724ad06ae2349196834f1bf43039012809b015402681d6830f0dbc96a418584d219c20c0c6070301060e1b7946a830304ec809417f95a62b1c2958ab682eb46740ba85cf0ba22f820bcd4ef29e105d68ce8175182105de29d8e4682eb46742e68bea826304c44f789db0b7e2792098c13113ba274a098c5cb13a104be4e589cd0b96273a095c7110e320ed2094cc6724c1044e33b86ef22121a32086cd2f1a49042e0ee83d30bf212ac98641098bba40ba07dc60f0191032e1ff809b0c12476a064c7290ea902ee1bb80ba818f118ca5240c588a212ac9e440c18b8202fe2a384550c0a15ba05ed3d703a102ee80e93d91b064dea05cc6cb05de1b12039c4bd1f5501c632186070c062fd2037c74d0e9613bc27b81070161009636690f6802b1c5c38783b280271b4c33f87d4801f1b64877400d9a4606c40e08d1e80171024a22400789ce413c00f92b280071b84374851d0d8900060c2800b000200540018d5d022a0cd405c40038392000400a80d300060cf419b8d5f1ab6)) (q (ReplayFast.packedGroup 6 0x22ec14988c3117e4cbc4634d2587da3be2691c67721d524f603680670fea20842ba8451095214ec49e845512d9347e035806908020ec42048932802f01a4033801703b1344e9128972994b058ca0f94b4802f099400b49419282181c6ca48b5994a0f0c1e588b4994b24cc1e088cc8fc711441fa806b00ce2294456884d0fc61fdc218835905ae0a4c1c6905312d9256e03586d9220e256a63dc6d30ddd1a0e0ef8715203d1a06340868298cf17048ab4c6585ee0faa631c05727313086177902307d21c5c1bb824b1e2a3ff25f0c72124bd2ce6398873312452cde3a98b318d7e1b141a7949c8f230d343c84b2b8da61aa635486ee96470dec8124ac3a45a2b0c2e08aba804700bc0118e891ef23eea030c06106452c662f08d788f43023c9114087810e1e82586c0d70fb2106a37cc6d50df11bb670e86ed1c052bfe390872317f52bee2f286130b112bbe716858695c34e94a2b413182ea04c2548c71b14bf157c52f490184ca185c10d42b19ae20ac44808d7294bf1574019490189ae37020bbc6cd02ed0226044808b1bfd0f3e4548901079d289630285c10d792846426886110be4474268911093d702e428e8ffc93a7213483c49d1a45e274451186d9142e4c1c177871707ca10045108a2313a61bc41ac919f13bb0a4c8ff49d388021eec43649d1942e4c1c05c8ffd0a3a1b44511922f144210a4378886f109a41e414985b9233d27361fa83f9143126ae13481148f470f243d149a993fa0f1c59d49659c5e30ac60e85bf180d251661086211825249615f82d6923b1b2c34382ed0d81244e1778f2692230a941cb41ff884a100421181ff1b2d243e2e090d480871d8c7f68042921b02448ef48fd81da52a2477c6850d0e0892354c4cb0d5122e63938fa091670eac16245b58aae16d2451c29723fd227e95486070c0a294244ecacb15a647fc567489b8d0a131436346b38e2a1acc2fc4897912e226c4e085c11369226e2e185cf16ed225e4d98b5f0b922daa447c5510abe05a2443c60b0c5617da0fac1f501ba183c077940c87ab0f5455d487f8ea61d2c9b5409f9f2200f404f487d8eca3cd44574873a0ea180c80a48458c0a115495d8a48907313d46c984ee906f0bb43439446905f0bb4148482d810612a23d3c5550f4d20ae2f480c690470bb43438290903f17a4830481d8b7a075240dc721202d204e29586f4901b153c08485dd0db6089421e8580901706447c04807a80a00cc34391209007187c80d41fb9b9e37240fd8d80832b18c40ca42038406239a3f9c02f003e05ba3f7c73d0fdd005e00b802300ce24923e2d1bf0f891fbe2db812b06a209423f3c4870db51f3606c94050f991f7e9748a148fab101c7a347d1853e0a9c01947cd8e7a3a9c7a147cb8a9e419a3e3c3cb133d1f1657983c713911bfe4f58b2689bb101c4498eef0fd61bfc26e47c18bfe287a3ddce3121751ece61585cd180d1ec689e87b1079628a23d8c3c722791ebe20388a08f5b0f2457d46d78dae41aa3d5d48d001d1e9e056816686172b5418547a59fde0c8a2ddcf190b751e8e1e589aa8f3f48a4596459f8b3e3f6c8324797a86a18a49484793934a1e4a3cac4071e051e4e4fa83c7165d1e46389870d0e32435a3c7c4cf1d1d1db63b685f88f1b103c77f42258296056c01941fb844a07ea2d2c3fd0b4914c639a85308dbf10ac36f478b8e6e4bba077c4b90f15010607780408f07182c961476b99e224723b4c5e520c11d96282916a8d3717a434d41858a8206123b1c4ff1f2103ee36680fa8dcf1864968420d8c160832372c037294d1b6e2ee94c48d6f0d1c76946a78a22416234bc58f1ba5191e03588b88a5300ac29442138c1a4012059c2130165190e2a794c08c830fdc9d546279d1a4fc22e9c607229115be30293c08a93006c7b3452980324dd226ec3ed286110b6459944e8753185444743458c2a43fa19bc60109b90c3e307937e83f703bc0fd4279868a42da0b5c16702d6015c82d42598c2a19cc3a584ee84a31c448e5424d8c0211542e594ce801f2cdc598824d164609e419b8251001e0964187400f849a2c8c59c800f161a172c4034337849a2c8c59c800f161a17fc2e58279066e2bfc12a8a252246222c42388890eea215c39785290db6190c71586471522142c057869d0e02401a13ccb39049a2c8c0078b0d0b96448c44185ff04f211448218b2a861f24344888ee51dc20c3c2288b39049a2c8c0078b0d0b96448c4448775110617fc13c8255144a0cdc57f86970ba610b4373916e866f448c44487750e5e14ac6ca842d0de90c3e59c824d1646003c58685cb2246222442b8883104217fc8ab856f0e021524238918684f32ce41268b23001e2c342e591231116211c39785ff0c9a1c142928aff2356174c8b79218801f183431389a9167209e438f824d16460c3c2de85c50d6e2c642a78e7b25b648649388b310752003a187c6271352093459c8b232022220c4408e310c822bbc19b83ed061e1a5a320cb392022220c38f824d1646190454883bd02322892320cb390e5a09343b087271646190457f86010d4e1b946ca47058c023292375c3590dcf149437a46e587da2bbc90c861f23b91b8e310946e8dbf313c1de46d7a0de517a341c6770d061d8a35ec72f1b291aee36c84d284f3187c39682788d6f093459185ff0c062c3451285511ffd) (q (ReplayFast.packedGroup 6 0x35c673893fe93cf17a48258d7120b520c62a386210bfe20c48369071026a05cc8b049d593ce172c4ea4e8f88be255272ec3c92645396e52f85fa9cb30f2458b4e4fa096192430694b71fb63c6c0ec4e4ba8560ec2722c60917713906324851b1c5538b63028bec83cf155c0f3428f851e1b0a715c5510c1a388e3b681230bf1387e38a85f29c3b03449d84e178e4e154438d4e138bd635e61348d789c0751cc4524dff8be61d4438d4df3a46e2fb26f6c411082603a26f0c3f7154d36060b28d8088d3186423485830b02118411244698c32154c491822508d216226e9c637048a17e248fc377123e0f9a15dc3f90575373e22c8e889b9309840ec4dc1a97e160a6decdbd133e17245824dbd8b82173c4d04db78956084a6b5c5511ad51f0630387c09b4f092c07442e584ca0b926cdd12b2765365e30d8719129a119c8064d938bbe020c13294889b0f18a49704d8182a200ca0c0c547030135e630586730cda18b429c4d738b9217044ea4d7188be08921bdc37b28a927ce1e589f29adb053c0194d6b8e4e4c3c7ba4d6987922c526b3c3c9144135961e48b2c9ac718ec3038a6a8cc319841c84d6187922ca26afc12302d1357625d806e846b179c11a47cb8bb21f2a6adc3ff28d916d631485b49ab30fc4a364d5789563f3a6aac0af0c3a08726a9c2dd245535460ae910c9a930b749a74d458ec245fa6a1d4350c523f6c2da48e18daa2382697c2551a4f026c0944d238e4243b268fc71920cd346ea5b816a9a3322f436744d786be0d8407444cb81a6391215ac0d501ca09aa158c2b1035a0ad468d84cb09ae3462375c6eb22dd345e0ed81d704ba067a05ec2d30179344e15f803299471b344704c67816213c2577c29d0729005e00b8aee921b005c48647a1802e1e8252fc01714bd2b8600b8ae091df005c477480d802e2032403c017100d09e600b82788fa3005c3e84225802e08923e6c0170f9914be00b852e8b23005c2c84235802e08d211cc01704710b2600b82c89673005c8474a91802e466a33dc0170cf5051600b81448643005c1904317802e0c5a319c0170c65040600b810092f3005c9b94973802e51fa4b6c0172875257e00b928092b7005c6c34955802e4ff24a8c017281913ae00b84ea929b005ca024949802e3caa40cc0171031250600b9356927b005c7094939802e446a499c017212924c600b90b8925b005c8004929802e3f9a330c0170cc103a600b80e88a73005c29c4033802e00ca491c0171c59247ea1583b4922f1b34064490986ca0e52482c6770e7642aa47ecfc90bed23de3a293bc91e3055484048ed885e1c12126c60508aa093437d86fd21f61a32475c695205123962e7818091c71b34057832891c31dd48e786f091bf10049fd48db8cee062a46cc2ef263602e246ad42f020a0d8a466c8cd07c65232469c5231eb9233636484bd1f161b0a463d01f29961c5430784bd00e6526c2fb48c3802e297c9058032917f0f2400748bd802e3d9245dc5dd209522d60a488b1802e4eea3f1c60f1ed502fe524927b017d164e00b82a110321a14548444b85d6187405785930882112c7ec4593802e50ec01983e3287d15c623084ac88b3005c0af940e879f04840cc42b5856a345a19fc33f11f90e8e21a845884eb151c3224219872a073e38c91ba823f1b7491540e18c1a410206fc6d32661037675d877908dd033e2ff92e2810f02d410c406b88a214942584069815e1b3419540679a46209202ec60718cd005e03480671162033c1e183c9002e23c4035891f00ba23540aa87a903a2075c47582650bc60fdc0e78b39235901b609a902080bb033c1e1801711620f24478805d00d717a40ae936c80bb033c39683c3002e22c40d08067123e181c02e936d026a51f4496893112524bc436c861f079e45ca02ec1f7002e033c1e188b100d2019c2f585e3039e09d4491825503a204d48b34017819e22c403580690762094420080e1002e16f42f485eb039e047c745940b207e395c09a806d0c060172036c8db20da236202ec2930e5a0fe412a894128f60e8c4a4401780d201ac1d880df01ba4534458936d026a019c03481d900d6094407083b10802033c1e181a10e56502c00b8e8b02ba395c02e806d0c0e236c47085c124e6238a036c293129a25248ff895080bb093c02e88db28fa236202ec71f00da01ac034806700ba0fe477688951126217c3da8e310fea0824102875b0862021407882310a1e0cd42c98ee5010e349c8828d2c802f019c458806903b201ac12880cf07921c7c08f8909002e09947499027242e234c47b84510c12497c48240cf916201ac034806712f2033c48b83bb12660ec41288401023e17ac00b936d03b2409c09a824f0fc6344a070c06d00d2178ca2540cf92f222c407080df01ba01ac067895f030e24cc68f841d12e61ba44ad40cf92f222c40348067019e16f42f485eb12aa073c39185471a3e17fc45a857103a240fc1278ca3127115c645881550ae20fe447248b580d6019c1ac835b05ae0a9447640cf92f222c406e80cf00d601a4033936d03b204d40ae8155049e255447282710a8e347c1fc8607127a519421888ed06b20a9416b45718bfe22c468f813502aa15c48be88290fee10c2458c06b00d222d41d8840111620f2c1e3891711be0a4c4b9896d23fe25e2458c8b5119a0f2445888bd11be) (ReplayFast.packedGroup 6 0x220c44283c3137a4f847918f7d109a1c7c1e583f91372447444c845123a6249a515c3f907da28aa7f3c3f907ee28024bed2d712f93f8649182eb228d3df61e594ae83571c640d54b199efa4c1a45ac37111691e66392879885cb179c172424d8b9609321cfc3fb073d279e47a89e68c6318c458c4aff868e390a359c7530d6503be30780ee8f231c7c57f43df87be1e42373c5530dcd133636984cc9eff01947bf47678bfe401a37bc05f0ecd14663078518834f1bdc0d34fb986de3ee2061c32f018519ee046867a907708c441d452f8aae14ba6edc03d047d0b8e30782e28457155c11543179bb60c5a0dac6cb036918ce2ef863293af275ca564f4995be3d227efc60523d10c866ed832092f3376c4bc4b6d96a218045b64a6b91c64e7c9e44989a53a262412b8a6a92fb25f450f4a5594aa172c2e28a529fbb015c7cb4fd987ee0fb45524fd7879626ba4c0c3f907da2602502c3f707f22812507c3f707f2283a5cdcb9b0b82173c4e24b9b938617245cd4a3d87f20fb451e40a78d9a029ca6a43018d9a0a94488946b06e63f4c7cb80ad06560c041944fd391c601a4180c35f0601390671584c701ca05c47204fcd80ae11aa7e4c92d04353f0606680d906c53ef67c390269f6b0f0c5bf4a7597f210ec53a4b0d81b22c327b2d23b214e0d6ca194c1f9eca307a7d7ccf11e2611846524fa796c617fc5bc4fa19b0220641cb4f9f96aa18045bc41ab86e636040d589509f37101c91d4f9996c6528c51a4f93878a225a7c6c2530c813e2651b860716cd3d7e01980e904c22ef2716c9511ebd23961e188968e670f0c716413b8e3e2264427885f11061d0c37d86fd0e6623949ee8a49202626c409d8a2c91cb1ccc37e8b631372239451a4f2399e23c8a7c3c46708be36044919498924f0f0c1e5897f0c0626da46bc8d70c06249a7c0c3f507ee2a227bec3bd15093de61fa8b1a9eef0fd49e84f7387ea2b7252bcabd07fe295a520c3ed07f22902578c3ed07ea2bc27b6c3cb1375058e30d81629ecf1b543c54f658c0629ca5d4ca410c062ea2239c5eb04ca11ca5dacb210bfe2c2a4e5c9cb0b922ed27b0cafd0c0a2c2a7afc973005a22c25f4c15d18fd278e0cd948b0aaa46ea45ac8b5207d260e3028982921f243c5f485cf13c538b671685cb0ba226ca72dcf5f1cb62d827afc5cb0b8a2d7a5bfcb7f0b962da2795cb0b0b822c5a683c13517df17ac8194a31945e17045184a6d96ca17045b84a5994b217fc3038a6c94b32fbc3018a58949b3cac6838a4c94b7296c50d86051431296e303860915e9293e5278a5a9eb7172c7acc5c116253d365bc860314693d1e5aa860914692f567a38bd49e97114482d4f478c1229d2530ca57129e29827a1cb630b822dba609cbf90b82304a79dcb250b962c3a79cc3f524f12ef60ed812103b1296e5de860914b53cde2ed90369e6b36041c94f3384863c52798c46700aa1622797c9230bde059c019845f002d17be2f485830bd217bc1124be78b9617145f34e5b8b822db20f8c1f11cb53cb60f88e450bee1c646c14e4583e217e2330c3710cc240fa5cec18f1b064742555c3f707da2aaa5cbcb9d0c0a2e5a525ca4b1c8937ce37e87330e5e4e0c7968b56981330246f94f2da6062e0a765c72f1d9538b64db85cf16c1058e0b19030979338b45e44e459c8a295a795cd0714b12b7e1e183c915bd28361fc83f714193ca69728b0a9e4f2dec2e58b6493ab3e6c4ea45b38aae41942f98fdb255e16ca792c17107253c8e0b18ca507263c6e233845f12a13c669f080831cf6055c2f490f30aaa345a784d395160e181457c4b539e122d4c3028b609e27116415482a11db93c465be85ff16cd3c2630085ff169d3c1694185ff03f9079e0f3855722564ca2239c08308e53bde38c837527c511661c8839702be25421cac45907293bce12582470b653b764a8845907252a561fb83ed15292a161fa83f715092a0e1fa83f715053b3e76786030c122d4a76dc3cb1db30f0c76bc9b30c0e25fa756cead16c2180c5174a4b8c0e1814525448986e2395c6f784891cbd37be1b88e571bde0f9276ac15d1e492bbe1b98aee9da3182490a4ecf945a18045194ecd8bd2416a6b1c3c915052fb65f68b4f0c1228ba5f6c6070c0a28b231dc63b1ac62fb25e8ca710c122f42765c7310e662dc2193c327064936de30f8db69d9338ac8254ec58d9a22e2761c3c3225d15c62ee854f0c3215c4084c22502113af612286369d731cb43ad4aad87da0fdc5564a4f8c0e18145274eb187922b62757c60b0ed93ab630392ea9d570fb41fb8aa89d2f0f249894c0b809208823e0c7c11436180c5834635832218d25e2cbc50c02474c605479987fa1e62742c6011d0a1e2a6c3c37721112fce7e792af1b0d2f2e74b8bcb0c0a2fba5e6cbcd17e618045de4bcd8bfe2f324ecd4ed17e617444ec4ea792463a7a751d1eb0c3e525a750c0d301ce150a3e3c3c90f8d3a7e11294669d3318349a54bc18b9617045e04d73880e2ba23c4c5e30f112f960c68413076129569528a5497c7524c2784327a5920c9a187c30f0c6d2f4e06a80e504e12ad673893e88d572f4455a8bd30dba19fc84486ab05ba2e5a4efcd7313be2f8a505c3f707f2282a4ebce9917ca17244eb4e998b9e17044f04a4d8c0a2932575c3ed07ea2baa547c3f5151d3a5e2ff86011775)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc0568951088a20b22eec0df0786058c2ee881c91af167439684ad0786058c46b8f431b2a24861fb8b451539235e1e1859d0e5a12b406f81630e3e19e446b8d9510be21dc40d886f10ba24845a78a6d16562da2490c5c108aa2d423a0c3c30e81235e3b8881d968a3f9a3b8c2650c2e05549fc821b0526422c40e8e388bbb23c41788a948b3b4b1433c84ad2506037c1e181630e3e1dc456a88d70bc2177440d885f08a2216429d808315be12a4397859d25cd177606f8615258a0f0c5ad85dd0d9a02bc67885a091af3ac439885c11b2a26645ad4771a58a115409c881b10a62d6c41380c115d63ac2256c0df02c6354406f8163078612b22b1c4a90d9a524c27744ada58a3c645ad85e713450c4e54b85ff1535037e06f85fd06260f0c0b184ad0ac620ac7568e5b02aa4d5483485570e2e2cf47894563895a037c1e181630ac63ab47d393f9052638e439793830bfe2dea2b1c4ad01be0c4c1e1816302ba1cb43738a1f1e9a235c71c81ab279d12b606f83130786058c78281fd0c064d243ef40df87861c7c5198563145a217c4378771095a172c54d8f2701be2dfa256c4ad1466158c1e18a2d0e3e217c4418df31d9e1dc62568a330786158c516871f10be220c6f98899109e31b41498e5710ee21743a0ca97167e0b745ab4563946612b418983c302c61c7c5a2892112562de433c881b1d9e224c2b187410ee251aa495c16307860c4c2568a33168a24842e58ecf12562db2767d3b51b2a0a4c37e8397026a1912490c92116db24443d4946328d605640778950968b1ea4a318a2a967b117423e94aa946712b476b8312945b3d6c7f344ad895a07f49418a2d095a2cf418983c31466220c8918ade94d717146ca44ad86260f0c0fe84ad0b8a29aa256d2c506260f0c0b18b45103636542288731095a3ac25a2c313078628cc44187430e6229ae7ca8eb0946721844268f73163219e488e8c6d08a20a4c5358b5a945b46b43978ade86270f0c0b1831316a63b3c73d815716da1cc482580e10b7a114433e8f9e86273c9438f83c302c60c4c5168899110a28cc5a28df387863d1c8918b82968b3c941e18a330e3e058c1898a2d10ee1dd442e8679276a206c149839106ca2d143a08e3f0ac63c9c5bf8b2b169d2d166f98d9494671c7c1e181631e4a0c4c5168899110a05745198b83209a448a519d3b50526521a516ca2d1cf228aa516c3f9146628b451a824d145d0c4e79283c302c61c7c0aa8f6310ee1f6c83493f9207e0d9414993b5168a244454e8dc708460c4a7b1c16307863c943d48f5b877a2a527a3d2fb16c53c9679283c31e8e2d6c0b192c510363d2e2288ecc9e8f3c64792c1fd15aa4b1412692829daf058c415c15d10553b0e42688211bc31a3438085749aaf170447547678a8e1d9a194c091011a0ca268fcfd51e4925fe228897e8bbb2a141788f76895b17742a784ac99e314ec229400784ca05547f285e11f9e18a400393f28b67182c3148e570b652bc629291fc95d72a347e7862915d62bc425591fd0cf22e3636a852523612dc67ec85cb16970fb46f04b3d83fa172c9414ab386e23d8a478c26511e128261fc83f7033a170450442198c26179c0ae8cf104ca088410d821900924d4250fccf102ba1b9c0d59068940f181455949b79eb62c142e28b06936b2b9c2ff8ae89213208438f8547129e21e409a8908936719e4426887918da0d9482a49b1a92612a24d7c6790315266613285eb131e3c640418135250607648e385c10a8e092481086710c0a14ec185421995f63e1c1518218931f185c13285eb26dd25fe1498068924f185c13281570bce4dba45bc551282e19220b1cb7107860f2c4dc83cb0786249c4d9816312fe3b5c1fc843b276a229414983c91332395c4d789bb270226fa0b1c3cb0786058c4938897116e16f49f08f13003e26ec5ba86dd07220a4c636884b1c62210485d90890015249e1e183cb02c616f44dc898f140e26ec49387cb08a2355c82b492792fe0fe449389a39e96206a4c7c3c3079626e40b185bd143e25fc1fc898f0c1241844d8498f87860f2c9f089bb02c626d42e289b70b7a268c40d898f08a2347ca354a1f82c616f4503d47527c126f61fa83f7131925ee1fc83f712f5268e1838ec2933f0fe41fa8a1e8dd7267c2e589a2860345bc4ad802482c70f0c0b189bc80d31bac034416387862d2c0b18a070602220c4268b3d1fda3b6c3e58451223a3e547a34b5b87f20fd450a4b4b8786058c59e89271fd92cf61fc8f7c8603448c7b6416387860c04503816320222a344408e311eca2d6c5a54301940e4f840b18ff707861cb480888811c62518c7f58fd707da3654302830116792d6e5c6840725592d5e5b4936716c92cf65ad8b3d27022d5a7f5cb6916ca4e0459f41638786058c7f583bd152a3fb49ee83cb0bfe26da7f6cd9507961cbc4dd4feb82c60f0c9f0946327ba0f2c18089b9136e09344d84163a7c2058c5034ab5956a05a2551c3ed07ee2a8a5bac7131dee11f44a84a07940e2dc61e189bc940f281c9f08ecb0e8622243ba888307861c7c7f58a990a8e3fb471c86790526534c43c4a9996ea2dc406f8a989fdb2e1c54e80df17053fae9f08a0707860f2ca3589b513760d942a39180940f0f0c7f593dc9307181c4c1419d87f20fdc5034087833a422ca4580d10476021a7f5cecb0e86) (ReplayFast.packedGroup 6 0x22e62308d5d11712dce017860d098a1db25b7c0e301a20d8a5b6d4271ee20f9a5b4c3cb078228ea5b3c36300892d9663690791875175656985d513f92d7e38b89ed12a12d5e8318a9f1852188460d43ff96ae2b4c1ff8a8096b71e4443b88510eea2d5c5a88c2316b307245eb4b57987e4ed461b4b49a3fe4f6c5a44b5581de183c640803296a34ed47298bd920f211545fe4b49984a172c5fe4b458ea62a5a52bc74323f6220c42688210d2615dc52b4b3d928625644b385bf12c52cae34289ed0d8a23c4222843f1d4212a2575c4c51d5d17565ef8c07150230dc2ea8c1c84db14ec367826c953f4cfc7774a9d9496293c8ff8a4c9533177c5ba4a9791363e2c4614a9585a612a235dc7350d7529b641f8ae094d71a144708e550dd127b625d8faa93d327bc4f6927313d11b1e34286c6945b28b45ee4a3997ea2f3c611864d184d17364fc8c010b9a309a3d9c7b313f9046651c948d0f22046251cd48d14a5046651c922523fe0462529cbdf186e30f43268c0694732f6c0658a7c8233308c53b8119114928de22a8c068e9b27644fe449d8e9a1d2c76384a3093a13e24fbce3920f227da519c9d513e928c6224873f0e3528b66028c3b0c9a30d250fcad3187e2ecc6158b952206301a500c7130e3216ea4e5c7130942122c77b49b386460cac36590d688b31b2447842a388b20a8c1558edc85132e046158c290512308a3e4c7c928d2065a267cd1d1a9a352c6a384cf10f91e8617a87a093330d5c074498f8c12356a497c057012610fc495c9511e69249ea0f85849243024c25d8e2c9213361403c48f180061b021a7c34f05f1238636086c3012622f2136c65704d90e8647083a1073a36e2470cdb11be1235e7658d94908b00bc00f816890573e5c1cb481d8ef23aec7f140399dea31b2000c039006e000202ccdad1a59015e02b8059072d06ae0d588b08ee31c5c22743f3931627041f989c88e830b7456046bd81ce3bc233fc1110a8519be1c8839300aa3922330cfdd072d193633b88448bbb1cf42f081910b6917262ef8bf28b67272c30489850b92294a2cec67f0dba4c042c7869c8ac741845f9453f810614ec2b14439978617045dc440d925a09f211ac84d10c244749d19244843347ac98084ab2805058ea2e81910e7a0ddca1b83eb057e191c11c878881bf08641e180df000e058c29f82351aa23e2211ac0df078614fc5c282190e5a001c51b83f9125e058c38f823516ce2e2c8518899109e41e48bc829329a610e210cc2190786037c0038a3716fa180c1fc81630a7e20ac5b385cb0d7a2e2a10cc0df07862d645be8163170a09345b3853f02ba22ec1e180df000e2df451b860307f22dcc7658a6a800f167406f83c3081a058c5c2853f043223c45b3800705e22dcc5a485c11722101c9398b8a8b3b103406f83c302c62d642ce8605284a2d9a2cec1630b3a1034003853e8b3b037c1e1840d02c62dcc08f8b6728fa04d44c7440d8786037c5be81630b3a2dcc73d8b670b963c445c2853f0f5228b4206947a8b3b037c1e1859d16b2058c2d993491e2116ce1e180df16fa17143988743110616745ac8163170a14fc2d98a9f077a35645a445b38d9a02bc50f876716cd16761e180df17222df40b1859d16e639ec5b3824d1709167629586010e6217143a1888911161dd442386f5085e193229fc0df241d07d621186f0823f39ec49340df81be0f0c0b181f50bfa14fc6a8859d0bc2047c5b186050c0e18a47e78b55146a4fcc132815509ce088208fc0df0a7e07d40b1859d078635440038fcf095616cc08f8607147228041ad91130ace429a08fc1630786037c0fa853f1aa2167400385fd0b661cb45f68fcf0972439c45a811e8b672fb47e784b90bfa439ca1a86611a3e14ec31840078f52001a2cec1630786037c0fa853f1aa216742d98b630c0e28d208fc1630786037c29f8d51152e2cfc16e8407023e2d922d9c5b302c60f0c06f81f50a7e35442ce85dd0c0e28c450093a1147117761e1816301be14fc6a885b30e5a1c7c5af8b69152e1b541ad9331214e2d9443785a70b1a26ca2d9c1630786037c0fa853f1aa216745f686cd0b66181c51885dc8b6714fc0b183c301be35442d9946311523faa2eec66f147116ce4708b688b3b058c1e180df0a7e354413281550b3a2dbc7a1873122961d0c4408b871c6236ac831459d8a7e037c0b1872d0ee108665f48769043114fe96281f501be0f0c0b186790a7e17842ce92830c0e1f7c3148fcf27e612ac5c685a08b3b39ec3ef86091f2a2b5229fc1f501be0f0c0b18eb10e6214fc941860713321f7a29fcf190fbe182440f8ad4895b3a74058853f0ce507d62ce83c302c61c7c0fa8b830cfe1b74490900b21b60b6420091f11b5507d606f81630bba167425683c30cf21d0440d93b5052616cc0fa881d07220d9439684398e3e10e46ca481d952e47545b441f58c2a4ed41498e5727f2206c22886cd072e0e44a2d815903ea50d22d9c7410b3a058c9da829327f2037c2ee85e10b651d062ee859d01be0f0c0b18b45000e3f9a2eec59d095a0f0c0b1871f0e5a17745b78b631e86151c3a18b83110619fc43c890906ca0a948348fe71f31177646b859d0e5a12b406f83c302c61c7c2ee8d9510be21dc40d93b510de21741498e57103a1d042e08a98903b14ec22885bd0c2a1b340bb839128b6)) (q (ReplayFast.packedGroup 6 0x1f247d689cb0cd507e601a80cd008a0a9433089111056013c0bb807d026a51ac20b8119291607fc2308dab17220a2c0fc41ff806a0114488946b019a0a94330882b00fa013c0bb80df0d960464a458417056a2dfc5c881fe856b199432f80c883ff00d4022946b0b7a244406682a50cc220ac0278177023204d46d581f983f22d1c51f864d1479046638985df1a8503461ac9308808b0114068800b052604640c0c9fd13f247fc4fa4119878626e2068c04505520a841498417006a033408c82b501a2060406f8b690c0e4f7a0c0c5fd03fe00d4066818108c23b1c76d889f0a761b2425e84f4830317f40ff82a9006a03343948181113e3dac24e82de8303033476d40d1819a00d4022829305420aa408c82b50f220aec06880df10be22941e083c5267e418c60d8a7f030230121e0c3c1112d0f1660e8c0703022a020ffc549033503460668035082e011408c829305420aa415a879105760b4c068824f0f924be423085bd093607fc8fd889d0baa217c3fa946485bf03443328460856b0aec6d593ef01be0a2ca3d85fd1722323c5af839314be0b7a145c409112d0466066804505520a4c20b80350bbe046414582d308c10a7606f86e10b2a38640d88dba85171e4415d8dab27de2d1c83c88511db621da0f9c2b513f50116066804503e617f4145800b105601f41c8871915de0e5c20b8b8b1a3e17d430f829d0a32037c4fd82ff0dc20ad64e489fd2106265a14ec983113e16cc45041f38722033401a882b008a002c3c8807d0e322bbc15d8b8b1a3e182c2fa861f03e50a2e0668391105601f41cb8713006a177c14e85b483e7217c4528626808b0334577882b00fa01141cb804f0cc2105c01a81f329162dfc15d93ef01be07fc5c881f883ff14ec3648e4683f34fbc7c988d683e720ac03e8aef072e177c14e810d008b0a2c7218044825f09bc09741ef93222654836899281a32dfca13866f13760e3c06880b1056904ee6038c2b20da307208cc66f080615245ba819a806b00d415482a50526033439482d3058e0b440f98371207e26fc5b6813502d2038c0f78d83024e12241f383eb08020b640fc81190e9a0fcc8ff8a3282331d8408c8b7912f604ec7b585fd28f507e6137810d0b7a17b42dd872b02324044441884d03f218ec50591fa83f341e452c8a0d1b29046608c889c83e70a4c1378417057607cc00589b916f215fc4f483c507260dd40fc8579074107e6a13819701a202c40fc81ff0bfe26121e2c29303e6002c20b8b790afe26e41c7866f078a0e822bfc74d23fe0fce0bc89f8878b04d45bc82bb0ec21ca42de813b03fe17f45e1807083ff2df48fd867713f104ee523813b139e27e432689da83e7105c13781f3072634241ba9427032e034405881ff056b07e45b441ff84de07fc3ea41f384de0e3c33782b4825f1c844c48c9a81f7271c4e2906d138500d6066882b072e0e44577803500fa395c3c880fb025e26041f98e5713021d8406f872d0d9603242fe87331b2904be1cb8e57082e0e441ba826f021a522c7d689cb04da2e3431f873307822e0207dc0cd10560e4403e8e5704de16f42f680fb1402187c097800b13d222844e086d7131504be72b82b481f70334415839707222bbc01a87610f22395c07d898107e616f406f872d0d9603242fe8d9481f71ca41c887130e320e5c066882b009e2bbc33080351cae3dbc07189b306b217b425085bd0ec21e4420b813504da167c07d85fd025e28e452981f3147e290451e84550a5638120f9c85f20a2229429581f2825f1cb46ca83c5145500d603e804f006a395c15d841706ca04d41378b8b1ede3f542bc810d00162dec0988f510e9a272c097851901be01c45c2412f930e291c097809b025235dc68a8d891ade03d478e83c314c915e63c882bb04de16f42f68a010c3e0ad400588a107e727e44e0807124fe27f215ac41716fe09b61e593ee839f248c7de40cd8af217940e783f305520a9415082d30bca0e3c2bf89e30e7e03340868917124609ac06f88d084d71c5441f8922819b1ca415a826d1f0e033406b826a84db1794833871512464edc41f80d704da12a22bfc54f122d15f633b8b7c8af315e41f982a10afa0e4c47a8d8108be416a2bec38f11ea3c6c493457997b20e4c2be857f0af205443b085db07e60a843948c810fb21d546c087d905520a9439484a10e7e1c6c89b88bd0d9e122427880d3016132062ed8bd9072615f42bc815107e623d4152876105520a84394873f16aa1d5468c871a97b32f6447a8f1a97b30fcc1c780e0922f23d47de43f387220fcc47a8f1b20b50fce1cb85e50bb615f4a458bd904de395c20b87610192245c36580df27de4c5c25386e10b2a2dfc67583f297b3129c5ec4c2584de26246118c1519364ac25f4cc270c4230625ecc5db0bca0e445f480d11c3a2f625f4c3910bca176c1b98b6701c6039c31b8bd99faa19225e1cf6b01bd26fe1b8903f1abe417a4ddc549032d26e64df89bb23fe26e25dccc051b8e2e8a5c8c40917d91f2611d87c8839f073c1c9446188c236e40d68d3e88c306c40e08d28835711840d54b8d9a7e06ec6ec429d853a19bc7b7838f171703440718b66970b037c0058997139227d44fd87211b8d2dfe5bf81bb035234a25bfcda9035a34da5afc37112a2074c5af4b7d8e424a7a5bdcdcb295d2de64fa83c31371) (q (ReplayFast.packedGroup 6 0x166254851700b107c601a826d03e23c4a136c6111bc907c602280350dc21a1479185ed0936156208dc26d0015016675086e8808b00d40498f13098a1b8201ac729006a0f1402287d928c622d402c811b03e210f403783d50c2a3dac24480d3016211c629d84f087ab01141b887290fb200d445a81f11f86111c08d805928c60f548d1848901c611c430785a90be50f560f880450fb200d445a83710e5214841ea8d83216618da1eac0450fb200d445a81f1088e046ca64805883e3016402287d9006a22d472b81f107aa15be29d845d1529142603f826903b10f560f885eb006907c608d8059008a1f6401a88b50062518c1b883c507aa11c46c181f088e3183c2ae85f30c6e039c29191a309110f5608d8059008a395c14987d9006a22d4018903f1cf2518c1e28239010611742f187910952113c292868524ea037c30f80710b2a0ffc37790f110da28349a18a0e8237016402287d9006a12e445a4059808a1f6401a88b506e21ca408d803500b217ac04180451cae0a4c3ec88b51cf2518c1b883c50e520f5439f8f21095211c472f86cf2116460a238c035078a011473c8e57052601641ea873f0fb222d401783710e52164a1eac7910bd6020c3ec88b5005e00c4a318fcf12b6131425480df0b2a149444f83ff21e2282c3798a0e833b0fdc1fc8a1282770d6c133411b88fa111c5184059808a1f6401a88b528c6016475084890d0a125c245813a816f13142274059806a0114a318e79148e0f1481f81351cae0a4c3ec88b5005e0dc439482d30aba016439f8a311e42164c25480df0b7a16545ad8a2d141628142b7819c80b300d402294630fb222d472b82d305a200c41b885af1cf2291c1e280b7207e04d41498433005e0684394858b0bc611f42c18a9520be114421f84431e421cac2bb85b30da20f542fd86270b2a046c35286bf11361d4c77e88c30b5a36bc28484b310223b843be8471121201621eac791148e06741ea85b5180e300493f8b6a8b671e4452385b30bf6189c08d863f14164d64506463f8812436208dcaa116ba2e045c4811b1475189e4358e53186d17ee2e58fb507863c9c7a38a9b0b770d6c9bb45b387aa16d42d98c068b6b42bc1e18a47169e2d8c5b08a2f0237026c295811a8aef291c52b84cf14a624243bc88010aee1bb428684708aef294c51c85b30aee209442887750d262d622d9cc0117f615fc089458388fa2e722bfcbf5180e14ac5df43c18aba226c35f82f50ea6391407442b59b163844706878f1a7d033622280cc836706cc19240cd88f6140a022c035008a0a94181841703420e0c06680df27de020c2ca86e11bd6350401d80770ef61efc14d90c104f637d47128dfc819b00d41e280450d96252c716946b0e2e1c6426286bf0a0603942918d1f0bf5011601a8045056a03346a883c5078115e63ea860707b10f0606f82bb0f2216549f782df078103361e28921191e033471682a10d0a0d3a16fc0ef1c5a256430388e6856b00d415a8dab008a354452582bb0f22224c71882df0a932eb461b938118610b7e1e18b83244a2e1a15ac035008a354415d82df056a12fe06f87210b2a4fbc1e0c8931c6242ec1e042df97da0f0c44f42b5806a0f1402282df054212740478091004e036415a883e893b38b452f802f15d50f662038409167d0f1615490be819b0e5c1c881590e321c4c38b80cc856b1acc535413b898a15742274045806a04ec15082a9078a011409d82b50f22291c06f93ef04060aec14988931c62226442790790783037c2ca9285171d0db66028bdd26f2306a101cbad171230d41b68202856b04ec0228a47006a020c3c882a905420aec1e088931c620ad41ec81e38106078a15ac7290bc60ad44b9893712ce24ec3c68962878300d4041813b05520a841e083d902760a84154803501060f040f143f387863d1a0f1c685005e00ac2628a5f0eda1d4c0f18b2a8783011415d85bd0e5a0f0215ac685005e00ac2628a5f0e7e0ad21ecc973194e51321e2cb5501de009c4b9434f8d923eac0f1c34f0d7d04ee01a83970722056409d81e3008a0aec20b83c505be01c49f783d9143d078e04193251d3a02c416b81d901a6078a1ecc79110be22941c8837305fe16543708deb1bfa36341869225159d0b7e01a83910e2e1c4c38c839702b2052416f43c5806a0e4438b87130e320e5c0ac814905be037a09dc391006a0e5c0ac8149026a01142de85e3027507e68818c3482771c5c38983650e320f149f7813b00e21e4415d885f114a0b7c0fc86450dfa2d5a1e2c7170e261c6415d80df0e5a03341e0ca471b290b7e39482b50126131471642b5966e1db2101cbad1b8e2b2a0fccbb91581033639489210d922cc2022c417006a0574a43839305421c641ba804527de03347d086e70c1a2dcc3b684bf23d903366538202808b00d40ae94870542037c2f483930e2e1c4c38c87290b06249c3a9892f166100d60668035008a0dc472b903f055205a44df8d8303f10a2e1ad8e3683f3182c95a41199416281447b819c808b00d4066804528d60a94488871906ca19844158791009e05dc0fc800b130204644e489c1113e1d1c39c8eef0fe207fe30f83d90c164b2a08cc11911ca260476c91fa83f300d40668045054a2444415807d28d61c6420b81f927de07fca45846116fe195432f8fcb0be907fe1ba85df08c2) (ReplayFast.packedGroup 6 0xb4c08685bd0cba0a341588bd6822b001401a80fd8fb2065c78940e781ce001205ec47d0bbe15ba015c18108122702006c53901d20b4408a4005800200d40068007000a3c4c4bb8960800b000401a847300620034002891105fe00d400393ef082e1b842ca8da3005e00ac0f9819b034a36ea002c035001a001c00093ef1e4600c420b81550056522c07e8005017a27d40e989cf13b6181425f40bd800e1654370829d094e02f207ec00727de105c2ca86e1291636ec31c81f705fe07cc14e80bd0352128c2488ddd1c2a382c105865509fe373470d811d0b2e20ea015c035001a001c00093ef082e1b842ca801f005600c454c85df28d6386417f81f3053a06fc3e48ddc817b36ec0d68d40801b00d400683930002185c05e80fd1e2620fc38a945881fb053439f839105521ca40158592817b00d40008617017a439c78940bd806a00341c9814d07220aa415080010c2e00ac022c629118500360008035038202f401a8717107e3c4c0008617003e07e4262837306ea230c1c782930382066c21986a5082e07dc791811b01fa003447281b90301003601a838f05260b4c1638045001a0e844dc4045891e126c02240fd9b22367407e8da111ca06c40c040fd8c72194432a8d9f1b3203f427e82270352096c259880f0f71080e248848d0ce507e601a8717107e3c4c00f837506e6000430b81f90d96230c262862b0a0507e61cb80350e2e20fc78983730e261c6400086170e52131446e8b3104161d2c0fc84a71e8907e60fc889b1c7650b416b41f980b213cc5b381ef86a60b5a0e0c0350e261c640e0800083cf117436484bb0a7636920e9c3ed139102f630b815527f2099405e41c18c2e51647e786291e26111493b81e6832f07b4308800b8aba13142fc40018002395c16982d1006a0dc4a3583bd0fb23c4c00591a3207e41a49b18729032e17b4098873f1e423f0c2548ea103824e749d6841c83830f9c1058dd4832f0004073cab30069002e000803506e251ac1de903f06e21ca43b0800b07ce0f9410886b10ea9002e7bd8355252d000601a800b00023c4c0488019004e1dac0f887530bfa18744a588e1000e006404884170b2a4fbc23589710f22039a07cc3ed155d039e7038dfd236e039c39a845515464362044c6770d3a41cc3474001800211740448001006a00c400591a3000a074c0038417194a065c2ca8a1f1bfa070423e80f883834cfc3ad88a5115221343ba8b650de20a4c18293f91ea217b470c40f9a346165470584c90b1612e443e8e0e81cf30143a08ba2819349446014089806a002c00091a3000e4fba002c2a51fa5000601a8001087a329422481ef0016105c23e847b091e122c002800727de16547038e151c3215fc2b5813102aa368a043cbf70db22fe2002c01f005e00ac01886bf0d8e1d4c36582f901c618dc4614001800a00d400080070016105c79193ef0b2a382c707808708a2127c24d84971a82386470a80f9038215fc03c8779100222bc2df858f0511021e003859527de1e446f38417010e381ca3583911e3e287c4ee8202810f1c643b84005887e00d40058001000e4fbc6528433082e1ca42ca8e0b1c0e0014a3582a50f521c4c6f58047010e386477b8130810f129c25085ed1a8238542c58282800b1d8436790e28003002c34284c50d7e1b2c3638e3b006250b401a875305f2034c00f80b5005e038c2ae844f09363c8c01580e7118618dc2c584510c3e3a8420b849f05ae0a4c0008d21000a088412780891bce2f345e586d9010d02263c880c91d560fcc04440c98d26394c4298aad16962a8c423852b0c9500160aa8f6f08c21ccc0c04001852610cc00f800502aa0002005c035001614840648f1301b21ba20f8ccb51bc903260058447006a07bc23e80c883df024c2228f12832f2eb45c48acb17f607e4611417b90ee0ae478388510ac903ee789868501ab074c4f6400b806a002c30e87290ec23dac37040c98c224f142fc85231d79016606980d50dd1015e37088bd0d721abc06c8a6a808b1c6438b8056801700d400583c5008a016483487191ffe1e443d487170e264fe4149837502aa1b4416882d31a2e075c0ed858b0b62100c131861f0a463c4c05a8543089e11440008d21010e379c44e83f70113217c72988a50a91021e5b8872d1dda2f345e5838923fe2f22000c417099e03ec6c280011c1208fc7064059806a002c83487170e32011424d86e100af113c41f8f128017015ca3587170e3207c402280350016127c16a844f0dc2320c151400b8ec251d4a35871906ea1c4c9f181311222522c181841700b2125c37086cb0192085410b810d00160ad202bc045006a1b8402b807d093e0b4c1c887190e2e0dcc227883f1db9015e01a81f128ea1e4402286d100b211447aa805708d611042218497006210cc044829305a20b1c00281311a424f8c39587331bce1ecc2e690d923fe3aaa002c293082e03ec7048e0d1c2234fc7008df1066200142c58087074211844dc400581f2022c28288af1efe0a0c4048223000a3aa44dd83a1056503ee6d593ef257a1a4a044c6e1006a51d420b8729072e0e445c5813506ca1c4c77b8197166204c4a638e3d011209b47048db91c1a37ec7088de91a7e1184282827b0076470c07c81ef01f60a0c37b877905b605ec424426d8f2236ac9f783d916822d1c396854711b5)))) (q (q (ReplayFast.packedGroup 6 0x37ba1bac53b08ba2f8c54a43739ca22d421b6c0011d1600d415980fb06da009c0498b0d12863abc16393f686db070407d82a1052600041598e8b0a6600d42de872914be0db440c80ef0d9e0ad47578a91255e4adc3058083152a193c33385f51fb607621b6c5bd0292062487c436385423eea1a7c53915290b6e4ef8ab9121e16ec4eb41c185b600d40e08e57207e0a84154829301fa0a244228d5f062e50d420089df121e47fc4eb42fba346140c02c85170162117427842db83821f6445a86851cae0a841548a5f098a0b6c364901f0572468a16dc03500023a2c1b781c10fb21ca472b82a9054222d43428ae114120a4c16d8a4b149a293c54e82f988464dda16dc1c10fb2395c15482a1006a1ca4000836f1d1622d43428ae10d0a131472b8293056a1f6481f81490c16230c31585030e96187c2de871f10be22948b986d111360f0417a8d78856b1c7c6048a551c5e2b0c1ad937704ce2f045dd41c18e52000401a81c1042e0dbc07d82a1055229b438a82930b7a0a24305862928b20b22144c9d91bae05e42dd89d484b71b649d4421797362ae448789d727021b6410b41e39d1200020e0c0010a6600d407d82a11d1205240e0808f0122036406d883f0d661ba447041c18a663a2c2de8591093a078a043c355069a1b0201ac035207e1f640438e57054236040a882931cf20004a3c836f04b6070417c84010e5a1d0c441888110c238c415a82db114212e414442f986de395c150823f1bde0b041dc42db97a21aac844860914e50ad63a1888d0fee220c3eb884d1c7227dc83c8c39159a3e3453c425b810e183401a903f0fb2395c1508d810552248c0a882931cf20004a3c836f117a0a7417d88c3098a4484395861f0e86220c440884d1c620ad48fd825b17a249545ea425b8e86220473a8883109a187c08c869320f21c04228844f08da16645e2403581f60a841498001010e51e415d836f0e5200d412d872b0e7a1d0c6ca88831112220442687751c620b6c17c89f106da27ca16dc15d1aa2038422886931752307c8b68f9b128900d6043855111ea03ec15482a1000251e41b78b731b0200d425e948d203e0d3c7ed870f076e0ed41609442806b183401a855116e63f4212dc60d0aa2385c12d844d1c45096e47a8e1701c239c459c411982321a3a10cc15d1d110466428888902321d0a07dcfbb0001032647a825a810f00041b7808707220a8406487d91b9e065c249402b86de0e441508e8902be053407d86c9191e00ac06a8dce819300040438e8906de0e4414980c90542057c16d83632022220c444888110c21dd47188219185a2eac7cd8c2e84330db44b48c3314be08621b6d3810db24cc45544363810e1844000836f07220a84744815f029a3a2c17d87110e1e51646e788c301aa187c1b18e3320210d8e8b68b9685f70dbc394859301ae2c3464342db85263a2c16d872d05f31d0c441884d079627da16dc2a105261cb43088e8902be05341b787290e86220c440884d1cea1a3c34990790cea1c04228883f223e373c4618a5f098a187c227846d0b321ebc5d240c981923aac8fd40c981921bec3978aab16f903263a18d951106213406441198e5e1cc41e589e081933aac83c8aaa810f021c000836f0192395c81f8fb905260a84093812307ce4c84200948d023107060e0872f141a47ea0e0c7430382365208cc119153a47ea15cc5230a05021e000853301921f6472b82a114be0a4c45a836f0e52021c39e903b03223f0c200903d0c3e2282043c7290e5a1d0c441884d056a36540438a75057241e45ff40878bfa1cb43a188811c6222243ba82db149612e42f9861f010e495453842db8bfa1d0c4408e751106213434790791c721a4c33a8a4d08a212e403785f3089e1f8c30f846d17fa36d460b42b5941641e450640c9857600041b7872d0e86220c440884d1c6247ec15a8a4f14ea0ae45ff8ba1080e45b485d861f0da21a0c06442b98c0e29ec82a9078810f181c043933115790ad63968743110238c4444877505b6181c15a9381080e45b415c82f914990ad615a9333173d0b6e3968743110238c4444877505b63e6c9c0840722da293453c82f983e63a5216dc2b52666290a15cc0c926622a949c08abe856b280c3038aa4856740ec0c382b18aae0b04a21901a83e326c427740fb8c3a07c407d42a59a4a09b471442a38942126c733429d8fb205946c086c911710a2630f82128507187425e94510a5d09b616c81dd067909ae129825714dd060653f818110e630a212dc8bd1c2d08fe07182fb1af5089e89884bd0a050886600860714f9085e7319330842301a4107c45122f107e69988aca83e7187c368868283a71ecc52940cf93f2309c61e8acf17b614ac06741b9837210aa0e0c8831416274c50641bf980a2f740df860506d906fe1f68bb08373079c3b041b187ca35ec20e41a9978e18145f541a588be36020cdc1710c9106061fc8a7e81f30fdc07c411d892e19ca08dc68700550456a17836281cf50248e34057975a0b74565403584d6161a015c8bd00ae0244470400793f6273c4fa89db03a63f7a002cd7514be17d2000c001006a1ca400287d906e2395c81f8f1328d6039c39f91371e42045472f820f08e200d4002903f06e251ac72b81151cbe083c83482930002001c01587290fb23c4c073873f1e4244dc5b693d30d9e) (ReplayFast.packedGroup 6 0x17b40ba802110be22544498a5f114a209c420861108120cec0df8ea32601001601a804b0002060c0068e8b28f23a247dd80050f220a4c00380f9074206a402b82d30071015e55c905d13ae170c1ad8ba3177e30142669380807316543708d4f035a06ec6e191351bc5001600680011d1200d4a3c8fbb0526012c2de86170e52060c74582a12852001c0af86e10b2a1b3c95b86650ca632440028a5f285617cc25582d3019e015c01c81be804300d4010404b8096000405e8fba809700d4025806f0002060c7448fbb052604d405bcde701f20f52037c00d006a185c0008e8b1d123eec0af814d0542066478988bd14be078446184c5079e18ac46e850304161d2c06580b70406187c247806e8197126430f849b00df19cc086852513f245544fe404b9e460036394804b0fb20dc472b903f28d60a841548a5f0002003439e8ae100de397c3448fc305b6012c000800d0e7a1ca41b88e570fb20a840378d7116723a62037c04b0002395c05e800d809640fc09a8e5706e251ac01a80cb1cbe0774071800d148e06743c8818110be225444988a5104e2104844833b0811003601a80cb0096395c07180010f22227c1b8946b033a397c154903f1abe1f640ee81c1026a4b3c149859510be225443b87f50f6a1f6c041806f07ca1004208889d0a7204bc12786710c560032097c2050c822a02037c89f0f22067443b885110be21bc16c806f1e3e0ffc83c81f881c7032c071804b06e251ac3678761264d033e6d981ad1a75032e0678133009640fc09a8e5705520a84149837128d61f6401a819d025e22d40a4819b05b2032a0cdc4c50d0a0f945a286c4819f04cc0258e5705521f641508a5f05260dc4a35903f006a182c06788b502921a1426288c30bf218ac0d2850323e21d2c35882f51c260f02067c89f1abe0fac1f382d90802033a099c60d0096395c15487d90542297c49584c50bf239e481f815106e200040d282c7026505c60268ac6825f00d40258e570f22227c1b8946b033a40fc09a92cf02620e4c1298a3904d60d3a071c04b1cae0aa415087d9039d033e3c8819d113a0a2c1da40cb8f22227c0378877112a3c7c428882720f21022037c79107c62f5c53b80cb1595012e00080e30e7a0acc025860d1f760b1c1db404b8002060c07181e3299a04d4159872906de155c39e8035057608ac89c817108863f3444f83b7058201bc81c8fdb0b3e012ca1a906504de0e4c30f85ab04d612a42158525019e45540e940e38002060c15d803503c604d407185fd0c1a10e47dd40e383c604d401a800103060aec1b78729088e038c1e2844481c700d4000818303c604d415d80fb0526110407d829303c61c44711844702e210fc00f80310956516439580350002060c15d8ed5039e416c98b80e30b7a10f40978c251dde21dc7398be882e3388c263938d01ca05c42fa40e380de3a1c071819a887b490c21e840728023162222c89f0889111e000818303c6110c01a889f026a0aec222c43901f5021e3878711010e01ba1d0c7910741110e000855111ea2dcc0a888191f750ace1598000876f00041b7866f076d110644f83d4887b101c5d843a190be21dc45288510742152221cc29307ab1e4442f8877114a21442a483d507c510ce3908f6888572efc52e8d2715810cee60c8c0117b60cec6134409982a2fec83b8c2287e728dc5ef43e3912a21dc41388510d221c0433b857518010e861ea83a080af015c61a43d9983230042df8c2687ab41e478f43c59c8244dc715439384de0e4a1dac25313f90e8634890ad0cee30ea129ca8104a617521c9d317132e273c4c58d2f13dd0e26228902686e70fe41f68a44869f1d1c33187f70fba19040bf4035806a060c000404f836a013c0e542db9abe085e2f194c2840f187ca3b4193a23e11347e740bd858e02f20c3c19902f104ce72583e6817b0aa4150836f0e521cf453683b707661a140c98b0d103100be1b7903b030e064405e8b0d058200bc0a4855b026622d476040b794be02da0e0c4131b1d05e645e80d5006502f6299836f0e5240ec0c38b0d057e22f4570406f9d82510c2fa4035817a00041b780fb006a009c06b8b0d058e0ee201ac0fb054200d4000806f02f23a220d2c3e3152d066606b8b0d107e0664a244179834a16f482d40bd80020864037c0350b7a00041b78729038201bc103873d017a1f6472b903f1cbe4b646b888b105522ad40f284111e423f0c1a783bc817b000401a806f040e07041b782db07220a4c10b817913aa230405e417980020dbc01a81c100de081c16d83910526085c0bc89d90796232405e4179800200d40e0806f06de0b6c1c88293040e085c39e836d118a05e405ec0bd1e250db68ff925b1e2d0be617c91fe85b70704000803500de081c1b7872901f60a4c1508217056b03bc144c689223d085e2de8bf30511081e10b93b905b501be01a85bd00020dbc394853306da1f6472b88b50542297c037873d1f86530a037c1c100020dbc1b68e57054208fc2998e8b207e1f6452f8e5f03ba04d414988b5006a16f415a860b040e12e422e806f095a0dd2103ca090e5a1c7c1b98c13149610e442f88990e8e229473b87b714c2081410384250136418c564437386e6293c9da8b7d0cee30e21b9c71f06e62a7417c8a4c856b1cb472b8293181238bc15a8b490972183c20085f31cfe)) (q (ReplayFast.packedGroup 6 0x16f41e4808320b6114492f8aed22da187c727436d80121c7c42f885923f616f4309872d1cba19dc92f84510b021c4438a87190f4632cca084195801204cc0ca82b18e3e1f1c0158e5c832b0ac438c871723f616f419d883f03220654a6192db0a12147c30f80e91dda0b0446f42b186764b54158902486770f2438f885f114a0acc5858b0f27022b9a159c71f113239dc01580c1162d06d638f83c91436115401587c31ca5013e1bb81cb1ff6467c0df860b13d618ac2618e1e8013000406f833b00124c1c50b92c10d96072c027919f036a0d7c029808d038a041400d921b11ee09342de81fd01c6075c0ed8f3d028a3d4c32b847f056500264e68a05001228f21b1c2d91c4d0cee000833b03fa0c2c12692831d2e4b042f4836286770f24000830b1da20004960833b0bce0d8e2d08adf069f1c7c42f886f10b219dc92f9345230e1144292846d10590cee000830b250604cc19d433787920cda19dc0010e3e00ac56f433787862b6218cc8a510de10149a242fb9436093450c42f58fce3a6216fc67910b2216c426886110e21aa488e42db8db20f4a15ac08300020b5c15a8afc85a71c7c4ae42bb852e099a15ac2af0cee324a159c1c51fde12a2154d2550b1e461a150d1fb20220a74441905b0cee2134807429d95fa1824511428b837605ac30f8a6282d71c9c825905b02d6114431e93e884d70d4416b42598d0e1292129c55116e508fe2ec85628477183445b422b8b164cfa110c68513d9085e39b883083171c840c5420387da13720fcc6171f91078e0008f7483a71c8448241cf8122112a0cdc19b1185071e46688c683831cdc37140c381ee030a0dfc1050cf506ee3068d1b209506e60d48b0081c31b2c7e38c75102618040e4852b06b21b44195891d012a02a419b84e1124612ac22886bf296a053c45e405380a6013c07041ad8cee4d14524852b160d06ae36582ef11e106a6592824d161d069657e84551615067e4ff8609150d02062a080811355066e04780930bed06661e4935c83270f2458541739b2a0f2478440b782e602da0c3c62b0986084a0c1caf70c1228720c0c2bf105d05a65438b0126662bf20b2c2bf094905463a1888311022184718815123f5057e38f885f11064e1c3a1415987ea48ba0a8d219142e361c79c414d879236f20a4c7310e5e3962099c3c914b504be0b781da824f3b24825905b087e390208ec71f0e5a4362086cb0f160a4e6c58340fd8936047207dc497249503e624f849b03b62ef471a40ef897a077c30780b90a06148c07288fc80a706d402981ca81c7076c0eb823b033d035625e81df0a06016428b8838819f1d4c3a585df0f2d032e0c68ebe817b182c2fa40b78e62166a037c94909f1015e7638e9d291100260278008809718042ff8ab08073153473440358a7219ca003c007179d00be38a86be8057115492f4023803e3eda010cc0d17e1003660d8c290b7e3012003c5bf178d00165fa8455179d0006394800d0fb20dc400081831f760a84154800715c2001401188bd0925001600687d900023eec15482a10e520dc40038ae11d1208e439e800500421a247e182171f2a2112010c0011f7602f4003c00d00023eec150818306e21f640028729000e3c4c0dc8492800f00d4006800103063eec1498e89026a0dc40ce80211cbe07740158e79000e00340158e7900023eec1508e8903060dc401080050fb2397c09188b109720aa452f823f0e52083401784111bda13ac1348039038e0ebc7108258807317ac284402f801a00ac00083710fb23a240c18fbb0042397c09188b1055200146f780d3058202c41d881c706e900ae002800d00023eec1508e8903060dc4010860f05521f6452f8e5f024622c425c85f3047e21140d581cf1c3a3e146334021801a00040c18fbb05520a8474487d9000a1b2414e8021116a248434282fa804305a46af81272919001e0388791112a2264413884f0812001c4399079184d004e602860714fd003600980011f760a4c0258791001a1cf41b78183006a0084015802f0bfe30ac611836d184d00be07c80388057004c0008fbb05420dbc00687290325004e0178001030600ac002400d800a00bc01a800103063a2c7448fbb02be053414982a1030e16540068bb315a630dc61f93c7080e354a006c5950026003402b806f18764f1c203922a80df41e44258e312701015e2ca8013001a101c44e91ff05ba30ea006caaf001a44249984013975a30c45658c3506b6004a010c0211745012e0028faf005f00041b780050e5200bc02580fb05420ad2025c035005e16540008183057600140f1804b01f60a4c1548791007217f416f8221278e0aec0b48057296e2b0460394130c3e0d6c18c405782d2223ca5b8e230c3e12ac9c882210c0e4c2c53f404b83c600140b280fb054203bc47a892a80732264449884f1c622d942a4402f800200143648039005e078c28c836f224205440b2811a8073001436480010306078c01c85190292056408d883f01aa38b201cc0050002060c0ae815102ca0d8c0c3402195822fec6038869180900365d790791759001e52e8a6920ee29ba002c00506e251ac72b800d0542124c00680fd000b012c0008183001a3eec1498e89026a51e401a80050b9202da002c00d000251e43c8804b006a3eec1498e8b000e060c07c82a11d12057c09a80051bce) (q (ReplayFast.packedGroup 6 0xa741068dec853b10043908a171d7e3bec360889907920a749ed800e854f1b3414f8a910fa2023472642918002016c0438149034a0a8c0a88001054602e414842a387921f02148ca17010e36520d2c05b026505662ef80e9028a18bc23f82c924ea1c645704133800204cc0048293034a00241498158834b2df47298677079206920ddc7c7133a09340cc40e18e7a0004a2e837b2381021e1e489b680b706ec02d831920c1016e0dd80870d4200043b587a31cba267433b872f033214ac02d85bd0bb61d0c08c888311120a4c40a877501c231ec45f405b80b6186c000810106f20afc14f8823117e1b4c03e811305620a2a03ec7110e1e1604148845105b24a5202dc0a9054e01f4233816100b50a2e0168379057e5072080ce8f020108d649185ee837700040dd86190d9a3e540a4881f20c21e8c72e85bd054612843a188bf11061b4c11a41bb80020024149829f13ce1e8c72e872f20f2212c4288e3111121d0c2de8437037508ee1e4935a810f17940008087284a10b43d18e5d018e114424f846708be365c4aa82bf053e0b5c4118359117e1b4c8da9178818f50948138afb0e221c5438c85550aa605846899410810f17943098001018e002414f82a7058e23d482d904b13ce3cbc22f81230f4639740dd812104760a2c61083b10d96021a063c5e50c2600047ca84631d26031c0bb853f0f4d05660ac8f39084247fa19dc61704ca3d3a174c61d06dd097e647800122de009425b833b04be0ba219dc0af0c3a420419d821c87271874055920885d324b426b82e9221d02963648e4d0d7e3eac052890c86eb1b2425e862b0a061c5445e81eb29190ae615c86be85670b8c38a82b286df0bd41a782fa80432f9c010419b8c2244ac0cd436da02222243ba885711062134396867720f245e49a292730db21a7c34e8fe31dbe1d8a1a7c1e9028e086a113c6c9044d0cee091943c8633126c94d42438496090c6cd430f81d225249be42fba346424c17b803285eb054c8cc42e3897a4f6216fc6eb0b9e174458342b38c3a12f40ef94cb03da3cb446942b188a2475a0d6c1ad12d90a860dc881315e903065898b0701822be212cd003266d08c620091fe812f025c6df41398272037c10280df04b21cb409c8001250608c40fe80b9260e46b2118c0012506037c12c872d0272412419b80b90b824c1c8088d9511060f0c1188d62853b289c3038b0e84b304e406f84bd04b20b8c764821308a216f430f90110832220c368884d0c7a077a12cc00101be1cb409c8a17250646b40fe9049066e17040f9857923f5094e2de9060846321343038a1522d215b41cf41f39d2a07cc4504205a0c217940cf4181854a077c3f886d10301071e177919f0396088404680ad128225e498f81be836b0bbc0d841ad85ee25e20d4cb0f0b822c6a05cc4bd0172236438a81c6833f12f436485511f2a118c109948d048a0c3a09cc0010271060e83c87bb109504e656a83c90786285430480df027200241498adf0b4251ec2de834f27c104e61fc89d0801300040048183001204e40cac3f907ea28820c1c3c9262104e61e4871f10be22946b08b2d0db204e49124181915a4a12027c2bf25a90026004804f03023eec4e6418180123eec02787450012285c1bb83f507f2274490c8195143a1cc40b58181133e171433e874308ae060a0c0c16b2436056439889d124321d1436a82df0aa20e2479c8151030244720cac04f07ea0fe40048195133e0bec1fc82f50f61065602783f507f227442e4800883072204718888310c217143108eff1cc21ffc20090851ff106064258e310b3905ae3988d56809f013c7dd8008809f013c004899d11f205ac2fe8e970266179c2a8905b08a2020c2f782bf05ae0d641e48afd160211dc8bc416b809e0f2457e8b01027b1b6408ec11d0273108c09e4097870a2df2027c04f012e000474b409780123eec04b804f079204e48fd816b0302171458b85c50e3e217c18c8b1a83030f2438f8b211e96497a0b5c16b049a1714582416b9eb22c1a0b2c7311b2904e6004809705ea1c7c44c884f10be21bc02791fb07923ca40d681a881332494019409780123eec02780090e3e47ec44c85bd109e0ac41e4935b0e7a05aa027c0091f76013a042c4550ae9013e042804f012e18243d885e7001208fc396871f0106279c15f82d706b20f240c182a1053a003c51386dd099a0b7c2ce4097810a013c8fd85bd0792268c0074085809e1cb4004871f026647ec42f889910b222944278085012e02641e4800f05662c142ce8b0a81330ddc8fd85bd0322409428484011dda187c96d86350ab6517423f816f003237b204bc009009e1c7c0998899109e02142ee833a810b1f1c09c88be809f00240c08377009e021430485510f62519c402815b0192279c17b8259075a0f92042c71f1132213c00491fb0b7a013c0c0837706da0f2482d845108ce117c92f868d121619d40b28ea6809f00240998181009e06d41bb871f07960f24158808505662a24585825b161d0216041871f0e8e1edc42f87f50b160644405945d204a093c09a87f31f9a10042188209040a04747768335010a026404b809b0462143c8638f41151211546954181801206541e4836f0c1223d42a882530f62519c74f85e711de0de40c0829d033e020c7278a270c3e169a1b7c19506da1c7c42f88a523f6) (ReplayFast.packedGroup 6 0x5a40cc87b10c064c1c11d83c9079605944d04169821a08ec0cc9011110238c41e483cb13420cb477f899b08024512086c00100b604340998169032603860c885e10a12202c13080e1058203a4317847f0c69064e0b4805b021a04cc98383c9054647ec794813d1e7505a60868149809e051e0c8873d28ba178c0a38153006608e423e85b6809f0de402741339f2a39ec10c873d1ad60022086c0010219008e29d85eb0c2a07c4254874b10fe524c1d4866909e2008c97c410d8792020c0b4813300b6043430a85eb0a7605240d48f2b04d219dc0bb884d22f211442b381f115121d2c27285a682ef1b6443781a526622a2a0a4c05b0a7617ac30a83c92022220c4448881109a1dd4718814902ee003c21d8c6d223a11440f8874b10fe19a410387c282ef14ec2f586150d9207c4228868d0cea12f406a82b923f905261e4819315124ccc9df410d82d2021c80888811c620f240a4813300b605dc0868b19001e36548d68bb505460bc436e8d73217505de0439011110238c444183c90e423e045828b0723f60a8c1058176821b04cc0b4808300b60f2404390111106213412e829304220b0436488811c6204341078451097a399c12f85350e1e140a12fc6c9097a399c29a89490dd206bc147425da0f22a3c5da947a84231b240439011110238c444183c900b60b5c086820f08a2446408288d51f8a0052107c84d22f22ed4821410d821a064a105c2b305e105de1e4885f065a26d20b9c7431106213433e9169001d05a640f8133800205dc099817700b605a40b983c904d105ce808888307920a748fd869526d105a60bb817300b60f247b0867702d206a436c81b90ace2a2458285a72662163c1d2887083731b648bc811310961494718843723f905a67b0901111062224426877522f20a84302816882e700040a4805b010e0f240b98f8111d64da20bbc1771aa205dc02d81570012184c2f38f31023a0de414082850e4e154476681b908a20f9420083a70a1237b40c3800905261a4c4258e311d720f240ddcb33001d06e60bb805b02ae002430985e71e62047413f910d050200c404185511c823b347118e4f0986187c316805b00120a4c2288693109638c496791731d1a1b4420082d1010302044cc41578c2609940ab8c0b05c905de10c81b9052605da0dcc6a1001105de2f4904b00b6055c9838e971e96394a0b1cf9500110566733800e823b184c11a411984f224c4a2940c1815a11940bb406997ca06341d88ed303b1016e034811d00b6000408c86cd015e03043e387a31cba05640cc853b02ee393412f84510956444c45f41598bfe172c891888311122134821877512fe41e2060c6cd0c3a5174405814702a6082c12e8263018200a4a2d84970601046600081191b261f1c3d18e5d133a181409e4119800206ec000945d101604d40a9820b04ba098c06088f907920464485864d11f503062f1819101821cf40b180e90f12106c09541199206172c47d40c18f9a11f43f74069823a016c000806902921f1c3d18e5d029a23ac3a18677023226744418889052621343ba821080d3047402d8001018217f410786cd015e01a4132815880d30524043874311062224426877507922ed40dc907922f217fc149845100d22c92107c0c10e8a00040a48083023a016c0b985eb04ca07640c683c91ec2083c3a188831112213442b877520f245e414982a10c0a2c0415a86d922150a8657a8b0f09aa4292107c5eb010600040d482a10a4a47f430f92550a262294236884d041e12a2150c97701060b6c9a3835f0c3e14e48fe41a590b222941544173810e05ca060c11d0182185c13281a5018217ac041811d04ca076c09a80010792052402d82690e86220c410829d11d6253c57b429d961e04f4585426983523cac09ec6d9027a083621484210de2398c91240c180020f240a4811d00b61c84043874311062224442884d0eea030436680af0372410c2288899041a3de43b38b24841b45bc29284290de906e65878b0b20f225fc8bc40c18292021c3a1888b108e220471888890eea220c41081b9018208344758af727362bf2106c1b915ea23b415041a58d9a02bc0acc53b1c9a08742f891fc82a31854a2c820d01d1029e0ac80a6823b05440d2805b00020a740ac87c70f621e8c72e86070db20fe408e41598a761b34405863104d2038416582c705820afc195808d015a0562070c08301c250dc9fd8eb505ad0a760a8858b034a016c00080a70f8e1e8c72e81990b960db2053c6cd0002202ca2e8ca717a60a4416582c706560c940538e6512722c8a148c80b010603849fd893105ad06a61e481a882a300040a4805b053a0b2c16382910f8e1ec40a6860723f605448cf8a168523000402d81a505220a7416082bf059a18540a486cd0bd614fc22880f908ca117413482a70e8619f4441884d0d1a19d41e480ef001d0a9e1e488ff14be08347af429d8002016c14e87c70f621e8c72e814d0c0e49cc21091fa853b016c0d282910a76185400081490bd6020c29f845101f2119422e826104d20a7416b835f054e1d0c33e8883109a1a3433a82b1035622fa158ceb527ee0ec47ed83c90f550a9e30a82a714ce135c10684b5064218ac52f91472936221a153c0011d6a4fdc1e488ff041a135a14ec451000205243668293054e1a4c013837b0312213c388870f0762))))) (q (q (q (ReplayFast.packedGroup 6 0x62c1c381a50ae50236600917910962f84034cbf500e241f40a48bea80c300540138c2b180e17fc06b4007984e10dc8fc4005802a000401380eb0f360fd400a808d004e03ac8db83f301060014000804f28ba202c2f1814701662f4c3f9829102320b1c19580610e9e1b2c1bb8288800b009c0028de7023a11540038068823b009c3908bbf023a2faa094c721112a2df48288847070a10bc3258e3f0b1a198a08ec6d91d0903ae013800101d603f408a9179109a21bc1fa8429164e204c581411587ea2cd2081c3f5162103f61fa8b3a81d7009c00a8de7011a000407580fd0206013ca2e880b028e178c09a80b317a60a4408c82c710363b0c195886f0d96165461481c917b9040e0138de717c2009c6f3808187b2020207ecbf5177e300429584b081d7009c6f380d78e42497c61e40c983ea489204ccb2724022c42040c72110ee22644288e7722f20202046c02700024e1400a8de701061c8404683f3236e001404c945d101604d4127812b0192096c02640c98e42198c4ae926902fd02669c280690cee4e14390889910be2df473b8177052e0e2c56090771589023600a802700024e146f38044810330049448b3480d31c8403484550a5625745f58425038101a65df8bc7042e1094958404b8096281c55d405b831a372200ac81f011a00542f386a1010601f40ad811d06f20a7c15f816305ae0d7c0d1806909ae020402d9026810315ec093878305d6316a03ec5e70c26519c2c485550aa6119c3e881651d4d005604680150bce11a40278128802b009c0468015221a056c08e82bf01060b5c1428293284a00049c285e70e4e154476684510d2621543fb807d08020e9c44e81d9049e035ca3280ea80fb44340ad811d057e020c16b82931d9a1144349884b1c6200046b5872b092e0a04a1294cd0bce0ec40c681c30cd6187c31580810da21d6200ac359011a009c886815b023a0de40a5942500024e142f387270aa23b3422880151f8a14241d783a7019219d404c85950d1a46d40754015804e0234886815b023a0afc1bc942500024e142f38613076600542ca80d701d60d6416886f100fa21bc5688a7f131e2f7200ac08d221a056c08e8379002a033617b83e4802b009c04681870b7244340ad814b020604740188481057e0ec40e180151d9a09dc0419425299a00049c285e70c2615840d083991fb6033406b40eb950218245ef40cd8c72125c07e82d10e96045407580cd027a01e43bc877f1d761ef441981fb0bae0adc70c86991c1104f668a8d3d1a62080426c8a50819b109406685d7106a20cc754877f00f234cc7f18d34819b34e46f18dd11afa0cfc6ef40998002032a046c6a1027a207c013808d262e00049338721013221dc3ba80cc8207013c36d847d00650336041802713ce3b3414f82bf08a2053a04cc5e9262e020c09a80010d9623bc04c855308be0334254844f0206130409590cf1f7d02660a5815b044a1f444a68836811b04f435085e90106075c0ed8189031a132c5e9937104e20444046845f08ce1f4404c4165857e016e7f0805a82c70a7c41b414f80020b5c1ac881b17ba003c90f8813187d04f640f813c829b407c0ef8073291a3874122890c827b009c3508001260e4c5c06b412b8e4221dc428907901362cd206bc0011d9a032e2288044811b161485e84a8808b1c84022925f159d016e15f914727ee032c12840458e424c1492f8b34804f009c02280010859009e02d8045003200a400082ad004e035c0958cfb011a1704a7c8d9302de5172046c8e9003200a4156808d01223f042f58d7e825725dc0048f9512ee0024094c08308c6008a06bc001008a251c0948cfb0b9601140008129004e006402d80d7260e05bca2e894719f617fc0b294f881af01140008947025233ec12688f90bfe187409e94f9011f064439e809301ae036c06c8091011e3e747ae812b203104f630e87310e86220c410894f026a4d52094c8f5008904363908ee8818f1c44145409b8e424bd2022c001021a016c04d8045018e04f409483c9079626340a787c7260e00244ce8293220104f63218c7f02ce00b4156816282531ec43048607133a3e543e340c780b60114983810d018e47ec0a6810d00b6011498380c723f616f402d93070e422264427812920c20022094c29320f23972063c10d008a1ec43048607133a1f1c12983c9021a0f2c4d08731008a1ec430387c70aa218244ce805b131a026c102838902e501161e583c9021a026c02280c700b626343e381290f4604f472e414fa09222fc8ea87a2825318144ce9049151a3f3ca1a88bf0f8a12ac0ee867905ba1ab443387f107b5031e3e383c9079605344d0816b133a0f2c1e4805b018e266c1469145080207ca063c40703e622fc7cd87a2808b026c30b80c718fe053c11f8643100e00c402240c780b60f24086809b0252031c2288e5d0cee45e442681770f4504a61e483cb021a268439887431106213404d80c708a245e472e409b821a06640c987b10c0609bc02d930702d21cf41e4897d01360b7c8fd409b87920f2c4c687b10c064c1c393854f1f2a00244ce92cf013604a40f1813508ce3cda0d4c6011f2a26720c9c05b079204341e589bd0332064c3e382df0bfe47ea0c9c61100b60f2c08689bd02d206647ca899d0c02475c818845108be119c0a7881b100e22fa0b4c10d00b6) (ReplayFast.packedGroup 6 0x26a400280010aa208144ce860901361ec40168379057e078481383b908a2100405ec48522f1026e30986090f6217946e0810080734f941d8942b22b202f2009c027000a00e400080130e42026c4d440e18e42217c4378893108221dc04b89a917c20c1c36993af00e2328c4ce40d7963a0f1c4f240bb8dba1cd43e284072176060c91588a505260b6416e810b0fda238c3ca8a92811f14ac02640398072009c00080051352023c390809a811f009c000800503521bfa01cc027000200144d487210072023c04dc89310be38c44378099012f27e41e38b34811f1bfc30180bb0f6100e60138001000a26a42b086ff011e1c843e288991126217c4278841108600e459a8b1d135a2f8483c85c704ae114402386630e0a1ffc292899d2222056201cc72111261fac1e383dd13ca232c4fc867717c21cec094852b0071023e0138001000a1bfc300899d0aa2180c3d885fd13521c9c3b08205189e4f1c04685950f8a101c83193db245601a4452938f02162a4c3f68794811b4a340074071932e0f1c5494045a5a6276a009c013078e005659385ff1621004e4f785ff13b500160098001000a009c1fa891a8027004c00280270002246c533893b06d217744ba86770002246c4b1873b0bd623d44ac8547012e074c0c585fd119e527c228853f127d004e002802712ea000448d8013101651746538215011d004e4b1873b0cee259c39088f512b22cf42ff80d6800b00140098001004e499c132880b004e00040098005022a03f49338617002a040c9c285eb0372114422a853f1f45004e04d8001002a00140388083010201142f58027002603ac390808d021a21dc44983f30eea38c404c40138bd6020c1bb85fd0c0e1814070811d0a7e11448bc884b1c62210484481190172004a08cc53b0bd6046208ec5fd06ee227c13281ed228a076410e83eb07560c6c77140e18bd62f6c53e80cb8a76046204dc001002a001403880830102011401387211802301c588895312ae2fac9e386d9027a41e48bc8299052a114404d8097009a00e49c890d90a96153429685270c4a102c75b409b8bd617f429f8377113e2efc0f69145037213448118401261a3012022c027013601140658022808b038404680450e4211541f9825b156d026e2f580e10c0e181408e80230a7611440959179109a21bc04d8a1326662a0204dc53b0bd6026a095c09b14f9047644f8bdf156e2f6c5819145052e08c2070cc01180e2c440a48ac08137099417882f506ea4fca046d1b7021901c600a80050bd60004013808100e2026c04680e101d7185429f8451021903860708455021902362f580010bfa181c30280e10a7614fc228808d0a8e1cdc08c8a2914fa03ac522411984ca02bc01293f30be20872070c72117be2f1c5ed8b0317324f1c2a3867706d221949c0409b8bd600043908c01180e2c445d19413278e19dc36c836909a6436408e85fd08a2135429f8bbe8103364c070407181060004040812b00e2008c228808d008a151c39b86070232026c59a81b91451026e39b8547013615a40a7867722f2058e42681a4829f2ebc567938f0b4645a2095c60508aa0112038cab717be2f6c5818071173102060408b10823b1a340c5884b0a8a38c43f581ff0eb90436390925f021a2cd2046cc1d174e3064046938082332cec5d980eb187904363908e5311320e2c4278e771bc1026e04d8acf155e03ae33b83690315026e390829722d2212c42987eb104e15cc1c389af0316043461d8675175e2f6c1b18072810330046038ac1174601c620388a280d343f4998405780ae2a4c1f88af280af0fec1f78aae8087380c3c5400786ee3fea002c001004e010c002804f028e499a002c027000e010c02b8451000a00049c2926722de045429293c70db210842694057800203f2026c6d921e1010e0038005002a000401380810b16013ca2e880b0bc6051c09a824f17a601c414882af01d6015c04d8069023204ac0218b27052e2b1a021c67708a20004390812b00860a5c1839119001d010e44c885b112a1ed4509804d0412069c4d380430d4504669c7812a8137000459d945d026a4d9404d4081802a001400384510002009c08c811d029e02045938c27182219dc2a3873b02c6025e33b809682c701c405793c922de4464255852518521b4c8d84081823202042ff8721019102062ff80270e4230641ec8080829f1144013872117ea2fac600814f265900e633b873b16fa011c14a83851b7e152c01c414f97ea01c4057916f20fa4464292886d18f6301208ec001002a0464013811d164e309c5638149852e0be209ec84b109a38c44378098823b009c00a811900d217fc390889510ee224c42387751c62026460c83d9208d01a60008b111582300414b867720f2212c0348b7c8233009c6158c07183a259408c40d78a8e035a08cc5ff0e42020206bd2fd04e9032639a86d910ee188c86c40998db20322046ceeb22f1020639b862126564ac2003c0150002009c0039267022a45e442988270292040c3a283f50132455c58e406187ea2c9a003c001002a00140308027011a001c06b808101d7013c0a380a68103009c5f0808081af000400a8027011a001c06b945d026a00043908be1271e0f8a06bc02717c21c849c783d902f5001e01385ff164e309c33b91791096214c4268e31104e001c60885470e76)) (q (ReplayFast.packedGroup 6 0x181442f88a5244a2e3a02ecae50e4a0fb432481dd0f2a1fc43a3860100ba2e02040c0810c3e18a45bb822b27de02945b5805da84a0172052c7230629026e30886c9097a0b8ca658f2d0e161c5432780a481030fd4053406987e22e4c36a82dd00d22d745c48d49015243a44318601109e026c5c0406997260b7436a83f100d22e040408b6b0bfe031a040c06917022e4c7ca8b8916ee35247528f6680d32e4c16e86d507e202045b58069171228ec06090e881032e4c16e86d507e20204063d0e91711020636a83cd060618143038b5d14760004572808100f9031639283fd10ed0306303860316d61da45c040bb8e464bb2054c297014f0004572409ba37a42b45b5845123a502063528aa1010222940348b6b0c0a2d7404d8b4d05e22e2204dc7ed06d20b74713408789562372040c61f0c524cfc3ac407d969a0fbc036860f0102229403e93ed1726412499f408186d2183c3f688610f2a389c0ee82d90bee0cf42558b93248a2e2203ec07d169a4fbc9f6875f267e187c896407d951a4cfc3ac875b0c3e100412c406d8db22e3a034c069023e2702034c1a100bb0004960404f83620d1c8f840238a2e1ba2002c0010046001448383c912e1008e0008022804f3ea40e84023804e008c00280810f25008e0118027000a01a4027806d28ba202c0a38d65163e06543d6805d049e021c2e582d280db009c034804f004600142b8945d1016051c0628d61163e021c09a824f0e5e172c81087730a8a200a034c0bb00470014011879f2526308c5978bd70c02031a02ec6db08fa0892011c027000a1e4c0278147000a009c3c9804f0ae2029c011402b87da0fd45794027800a01a4036802b010e03243cf805d01ae1b6401387ad144a170420c83f9214a187c5788d66804f00143cf80d7010e4a4c5eb8b2f0c0a009a015c06d0c26001403480230f3e0174350807d01ae056c11a829f00122f5c5978a770f3200aa043cb0917f501b602e80050f3e032405480d70db24cf40368c2280bb01a40118005010e18542f580c90a7e114423180970136359c584805d0b8248fa04dd293165e29dc9338bfb0282181c92e408780d203049a480050992035c00280c90e7602a43cf939b114a229c442809b010e1d0a04dc8210e764a4c597896f12d62fec20485ff0b7e151c04d40c1804601a43668005018a207c3cf80c901ae02a439d80c11ace021c1fc8d9481832cbc53b926717f6174c0a0852520ee2094414885d0f6e498c04a918f095612f48888c34816f151c0608621016d035e6b08c308197145c28140c99ad23052054cb1f184501b69518bd7182a30c4295862120f501a60028792804702a401180810191008e01180c9010602a42f58069000a35a43d68731019650941328b0903b617042a3860500d9032e03480050f5a0024149800500d2359c7418d650e3e04ea011c0c9010602a42f58069000a14ec6b28d691eee008c23180cb1612359c2e085471ac209948fe81d90c3e1b64a0d40238106008a065c45108c62c242e0860702bd032603480bb800a2692034c0a9000a01a459792990103013c0408613101901a600280bb1596001460a8c310e7630dc00286d900d210048a29242817700140548b2f14ee02ec9498c37018f009c61840bb8c0e18245fd876917ad02a605480bb000a2c7a062d315103e18ea060c72d0c4251f48b18772815302ec0028f770e5a46b405483c9165a2c549018b28817700146118005165e02ec0028c37000a2b2c1fd872518624a8c36c80c1009e178c0a38a770c064e4423a90d88183001494c40bb800a4a4c5978acb186e30541fd92990182180405d40c1800a4cb461840bb8bfe2f5c40f8bfa815300144d281331611026e09b8143070e455c340887881331b2c26282b90335025e2f58617019502369a4815680e3141c06291b0804f0fd406440138d920a0a002c001000a10b40138001000a004c933938507da1f14038808d004e000400289a9022a1b4c106407186ee3fec811841103561a140f488bd0fa202a40e5404da58e41e2022c61b02c2318ca5a40398d92011401c814c808b1b241138039a91a07ac08d402b90de229404c40138026009c00080050136011401c80050002009c026808d012e038401585fd0c0e26743d88557151a02ea026c0270002001404b802b20922672015c7210c0a00aa01cc09b002601340138001000a025c4d4808d0da6035c39d8677008a1c8401c837700e2402c84390d880e30ddc00280010c0a181c4ce87b103da0bc499b83eb1cde03042088413039e054201cc02700020014390804501ae025c04686d30e7619dc2a387c500e20abc01c8711018e402c86c83d11b7d031e3058097008a1814303899d01761ec2038c53110ae22a49c0404d804e000400280971352026c02280130e4201c45f0804d005611442928e67133901c600086050c0e26743d886c90a760e4c1ba901f018e066a01cc027000200143e280d70e6e023414580450e42182c01c8401284248ac16e807121b21814303899d0f62443c75a86b7048500e69fb80388137009c0028013013600042a8809707122f8204dc02700020014009809701d6009c0008005011a009c00080051352025c0098551013631144ce409b8aa2004c00280010e421824508809b0f6222940168379057e07849128401077103ae0028001004e) (q (ReplayFast.packedGroup 6 0x5345b7841c80b30b2c0c880f900de0b440c080590a5d052e07e82d505960b4439480770db202aa03bccbb198e318467681190076207403b414583220b5416582d10dc2165465d8cc718c2020408c803b00ee178c0bd8779176e3aec7f18cec81f31c24383870d0e9e0d1c1a1942f06920ecc1f293ef0b2a33b2037c0810bc606440a2808101fa0b540bd806f021e09c2037c08102f61c9c00a872924ce1d443a7813f177a03e4732806f01ae03440a580e0828b0b440c085df032605140c641938ea21d24a7a94fa83230b440c082cb0e9206240c886330bbe00241a294f5028a390a0c8c7290305062638487070e1a1d3c1a38188828b0d841af8144831b1d443a48e430069062e39480d0831350bc1d980de830f313462b869918c1060e05b80d083031d3c1948fc082f753d4a20417984e60ab20bbc37d18c905ce4af808080cf019c8ab403980722e4a097cbbd025d05be11e8bb68237046c7bf4169823620f20b3c11b1bed059608d90cc82c7046c8614159823621220a8c11b1dc9052e22a8be0824f049c18683111991049e6548309195500364b286d3001904969228db70eb1046e002812502360f2400088f2824b0f0c08dc1250776000448c40998d9607ac08d8031013104960028934816f0014092800101c205242e5801501be04e40408083024e11540a8861d202202dc06485e302b219dc055876109063daa093c001024a03840a485cb002a40b2092c0050272036e350808081b34da423c8f808123024404980d901b62b8a068c0d1024a2cba084ce7b010103be0408ecd0c1a40c4093845f11ea23bc08481270d9639ec7ca82ed123a1b1426180ee824f052c22f854f0d360c8473d85db024d052e73d85db1f2a00142438ef30296059435e816282cb117c2ed84871de6052c0b28e7b1f2a00140b4809102cd05a62ed8ef308be39ec7ca8005044a0bac0b3d39d176e1e920b2c54f0d3639ec7ca800520621d4c19481b31dfa0f7c1a6841f05d650e4019414b9176052c22f88f50fa1058e74d907f1fde24cc19141618bfa160400a415f95ba050451a415d865e09ec84d415b83d2088445e86c912f23ccc36041278aa23a4c0934071800a1f7a01bc03700e103ce0799098810b18140424159800a2b7a0a8c00515a90496002923480970494025409b81360aca06ec8f5002901bea2d806e80d3101c03440a780760374053414f92260b440e5414d836a105a0a4c00503f9051e00080aa828700140008ae907762d0a09ec265010104ee24a8005169902a60548aa0826f17a404040bf88aa19dc8bc8163017d04ce2f580e681ab0354572412b82ba0202094c7550e1a0f92054c0a91711047e0e8808080871b5430e86cd008504660d0808081630b7408c8dc68103000404040ab800a1682009c133097a1b248c78025002602ac45e817905e601ca010c0f705c200ec3e9400d8042003200dc01b06fe408c058411d80aa0022086c03d039901c67d280ed1f61012e1c791c0808719e405784530a4a01c200ac0430776010c1cc804b01be0052025c11f00960c0c086812b0086047c08e8113897a1b243a2840f02261b4434186c30c3e0b647408f0b2979047602180010251010e0028001023a0f24021411d95b617fc56b41198daa1d141eb822d0fe21bec456906280970014025811c820707b417781028097012c2ff8115800a0004941404b80961b3408680051a8a07f200ac0010029012e09b810d009604ac08a813b0c3e04641cc80df203e1c540c0413b826e1cb4086804b02560454203875d114a1fb40028313054a037a09bcac10bfe2b1a099c1eb0abe5232095c2b3077904a61dd89b4823f001408ec00116a60eec7844119800a0c4a08acaa50bfe2a9a089c7390e8a103c3ad88a50fda52f41368ef8821b0014756800107761f02085c005238d040e61091e282030bac17b82f081fb00140008f4881df01642dc832681831ce406040eb8dc20d4c71288f0809f0dc402740e1800a4a0a06bc0050615035651d814116d5034600292c48193001419b92491639031e28a8da68183462420792068117019404585051dc9029e198918a814b001409c4081800a4b0203ec00501bd01b60028f4880bb09cc14080010559010e5b585ff170100e65ca807d147600e404d805c807300e45c080430bfe118c5b5404380fa28ec1598b4d01022a841f88b89015201b45c0803908a2010c6ac8433203e229437d9034810301b401c845100fa28ec5c484bd004a14940898b8e807301f451d902b17024464055819f00da2dac2ff8043007101f65ca807d170203040368043203e020430f84511712303c5c74081a03e187c733852522aa2e3a021c5510aae2dac5bb86210b7e1e2c02188ab08a2211c8048e6680fb07dc0408715203e01f45c440818c1e1b2407780d480fb2e54390806d20924cfc060861f07f24e42034c70306c60daa02ed3ef169a0fb40008ae500ba020430f807d17021d843108b770aae501c80f84ab172601a437c8aa10bfe3b145b5408180da000457283690c220fb49f5875f05b2229445687ed0fee1e540ee833d00d22a84057910f01a2087202ecb4d00022b94392861127de0fb45ae805d0c3e02045c086010a563c3c54f82031cfa16f42ab81dd04ae17e44e084ab1ffe21d45b58455171101765ae800115ca1c941f6805d16d6) (ReplayFast.packedGroup 6 0x91c45983ab005a3e3c071401d804600d400c8f7b0e121c1c3a7870b1de616dc01088b30756007414386c0803b007400c803500061c9c3a7872900823a8433f8543020e0cac0408415077a04ba020c497003200d400187510e9e516c1358948804700d400c8f7b00061504011804704d6031a011c541001a006400187510e121d243a7866d12721b04072807d01ee165466f400d803201047bd848b0046125c62a8c5d00321d4438487070e4e1d3c3858c61030e0d4400280291c4a14ec29e945b0d82031c2d8800c80831c24383870d0e16009e28885151bfd008e394806c8043000c16b40198082011c01187490e0e00d400187510e16122c250853b01f616c43368019004e018402d8cb919ba33fc1998021044608cc117853919163254780908a8043000c66e80f700ea1df40b3808b0a1a341468891c50dc20084666405b800608dc02d8cd319de33cc07b83330a16163c08d40618006334403380f71fd1016e001823700b6336c67e80f70666142c0b3405b846e017c001805b00ea1de4400869719aa32c419980f5218a340467c91c50dc2332c010c6a50041016e00180f701863354059858f002231f2013c00318a231546298c5d18ae317c199858f00ca142c34b823700223b840a88c4301e202cc62040238082009c750802300b6314c62f875718c1016e01a84970032122c2508ea10046016c35380c300ea1de4400806701960d0407a802919e9016e38587070e121c346ff4027806a000c3a7802706560c9408384ed0d4e016c38380410dc200d4001870b0a6a122c25085b1013a018407280f701da337a030c647242638940d7891e804f13243a48041006a1d44386874f0a6a018409483e709f614f424b848b0942006401380770f420272013c70b0e0e16c40018727004e334c66a8cdb19ba337c286858f02ea027a013c0f700ea1de43bd88010f0e019c065833301ea32e407b80a118f2009c353805b1cd503d611b850f02cd018638480410a6a1d3c03085030d4e138c01a80030916128407a80f908b207bc36040f9800613ec66f842319d903d600c87090e9e1b443608e3b01da03e419a80f481f3315462b8c4b2942313207ac0c300ea1de43be880100ce03d467f8cbf0a1e058a07ac05f0a1a437c0ac8237198903b60018cd319aa32aca508cbc8187000c07b80ed18d5018602080030dc20184061834b05fe09dc24b848b013a039407b8cd319aa337c7598cbc81cb1b8401a84970916128400c80750ef2200401e80cb9a02343c67b86971a21030e37087270a4a000c1ab82c101be287c07e93ef0d75018629a82fd0a7a01043708727002a00d40238525000603a411184970916128400c809d00c200f466f409d8dc200f4630406181ee01d43bc880100ce01846578cb1196e1a5c65c406799c2338c673869719d1018607b871d0666059c0308ccb0a163332030c0f700ea1e043f0877b0f7e1de43e78305018604b413d815d05360fbc87840478ea21c2ca2c40418ea21c2ca2c8035092e006424580470082018429d807701ee01d43bc877b0ff21e1c03380f70992028404e8427193e31a427387651941027628a87510e1633846718c6f09ce33946ed858b1ba501de001807680c3018402040779eae3122033ccad084e325a030c06100523272030c029084e3382020c0030942122c01a801919a633546288cdb1932334465580290006334c086877b0ffa1e1c3bc87f910021df411480f5037a019421a87270e3a1ca4264853b22be0e8c00a868b00821a9c66b8505011622bc25791ef068216fc2e080612015010626480030ea21d3c27b8c6b008217c464640478942122c01a84970032000c49486591d4213240238cd319aa314466d806718fa03e463586e51e1a0392033c1b70139011e01a8047084632b2023c035092e006466080f700ea1dec3c389290cb23a8426484a1091602840338cfd008e31ca033c9290cb23a842648035092e006466080f700ea1dec3c380a10942108c03b8ce7008f032c0334019803231540238c4a81f3032c74e40e59252000c43d812706960b5a065c659125202bc26540678cb21a9c12785150c3e149474e80670102016c9ea945d01bd019e39380150e3a1ca40338b2f18462b2c1fd8e7c80cf1c9c394806680ef1324250803500061c9c3a78729065631c46208c77086a03dc03a877b0ffa116c05b8067a6ca0d6c0b8405b8e121d3c06586be806b0a4c39480ab021600d202cc7090e9e38943608594807b01f42ca40358a4a1ca405580d100da496483c40298e4e1ca406880e108aa035a00cc03d007632ba001c74f00060064168832880331ca4001801900520ab40c040279a22331486f8cfe80070b2c001818901f1000e040800301060b2c168872700b200d400a805b0b7a126c25080270ea21d3c39480c901a20384036806708aa035c27c8105061d009e041802701ca1ca437480770156042e36c806c804f091c01381350289016e3a8870b03b2016c12482410be9016e02c810a806b1d443a485eb0cda04cc02d80348007020404182cb05a21ca403680ab0e4e038406880590192001408787510e121d3c0b786d9017e01dc06b834900461ba400184f30a3a0c6c27a414da7de33b20a5c7290155051620087270e520324070906d029101be39492a080b30014165819101f21c340a280590296)))) (q (q (ReplayFast.packedGroup 6 0x4604e807f0002004204dce311082049203fc60901ae01fc04d855102565262008c01100e30eec03840298aa2027c20088f50bca409c6e0845108be25048bc8c0f1096187c420821309564444014800e813f0e2405e409d806a026e002809d2556026a04ec09b0c0e4a9a04dc0010022181c02f407f802a00d403f406584aa019202cc059004100c61b483670061014e034829700d9006e9648052802f007404980ad09d200cc00b81230035015e081807c80ab0eec018400f800a01541dd8001001d0026004805680b3002402c40998012500201cc0090071025e00480a8812b002409d402b801200aa046c0090f35022e0048372811300240ce4087801205fa042c00927dd020e004938480ff002498b407d8012499a03dc009122901e60048c1c80ef00245d3407580123042039c009163901be0048b5c80db002455b406980122c0a033c009178d01960048a1280c70024579406180122b9202fc009162101560048b92809300245634047801230aa01fc009173100c60048b4c805b0024550402780122b12010c009152500460048a28801b0bc400c4009803200440028081016e037c09c86cb01220024006815500620e5a004c005002204e405b808101060b9408a8097005a05ac00480c8802f1864a2d80168023029400880b6802738c4034401180221c7c0408265011a0454009802d0176115430288510d1a22643808e771a0e0212009c081000a17ac06f80210a76323c0098054804302040528049016d00460008a85260e14a439680b7000a037c0108743010216f4041826500aa00445de81d902a6063c00488bd03ce0bec78a81ac8043001406f9307150a220c04d884d004e008400283bf1505009e0009307004e02da018c901055602644a8402181b22a3a004c005001239ec01040098e5a002414980010b16006401680e1015601b49bb86d923fe093422a8f17096203fc1988089181e018c27f804680130184002813f00ce020c2f181d9031e037c004806f00620b5c5db803f032e06b201fc0050106178c03081d900de00c416b813f00ce037c5de88bd00ca017c0048e7b00ce063c04180010bc6033ca178539095247f423585ad007d01be29484028063001471280091cf6018409f806700ca020c2f181d9031e2ef406f806f00620b0c1a9889a80df11ac01984a9057a14e402f406782a60472032c0610bc6122c04181d90b5619ac02f4061800a0084132805f816e006202bc3830102015ca1280e080af02042f5805700be0204132806103da3552030c383010202ac00c80d708aa01849f9861f181e01b2030c0190706035c22a80ab0a4a12c4036405f87060204a1280e1000a4fbc1c183f500ae020400c83bb169a018430280d700be00e2030c2650c2e0e0c3908893113221dc3f58e77102e3c0c0ee8901043a355409a809501ae115404284df0a8a021a02fc3830c0a035c02180aa80b7181408980d680b3001498c405780ae0204024c5eb00b1004630b8265069e25dc7f2821b03aa076c0f2908b00fe01ec02482f102b622f417481011cda24340084059800a2a3402a40578706020413280570bd6509402c8005010217ac02a405981c200643148fcf0cd612ac292853b01ae02ec302845509b50156132861717de020c0a980e703b247f40c2908b0a7648c2023c23702d1000e001835c8083000c36f403f80060e0201dc003189d00de0018754806b04dc830402d8002035a014c0cd062d009e046808080470dc400640218272006200ec68705ee01ca00cc00101a1004613285e10cd60bd429b81ad234613ec110400da0d20202001c0810106052c001800d00320b5c149872901a201b421191fe801b00440fb800d00063364628801902321d24394808105ae0cec14980d10156052403680b70a56009c01b80d7270a02bc6354011802200340018c51003232f43c28119003a1de43ce87270e520b5c02a91c1242204846468f8319090046006800319b2314400c8cbd0f0a0464010802318fa1ca4002802d005204e4008814b02be0e741df92731651008e0018c6b003a1dec3c3877d0ea21c9c0fb821f11223ecc01b80f30606334c2648cd7087e37146858e9119ba049c28081631cda3342010c00318fa02040108023005200b6393872901c100a60148727000a1ca406a800d0006006465e803f07360b5c2a3829303a603f2014c7271a062fea011c021001a000c66c80190e921c9c38e8729067600540c5814901560b5c295829301ae01b405793850eed008600687490e52008419d818280431ca4002813901a100462e08010803300840028e250032000c3a78325001a02043a4872901a201bc09c833b016d0066010800500460062013c727002a1c74394877701a1006671280030e121d3c07586c10031008e3a78e250e1203ac36080de8043001413f87090e1a1d3c7129485058a16bc36080df00b2053200ec11900f100662ca8cdf19760c14667400d89421c24383870d0e16009c0068019006a1d44383874f0e16007465b8497091633cc0118cc306a20204014853d28b6031c2d88020804700ec0018cdb08de1de44008cfd086a1df407b805f0e0e1c2c19880a7294205941cc8d0f022e3e2c68685b10a164f340a88f9102fa322200ec48b003200d40018727004600740988b3d05ae00861a8802103b2044411e80e88043) (ReplayFast.packedGroup 6 0x1d84005803f00ee3a140018098801718e400c8721112638c4006832d0015004e1f687210e8e224c69187f100250076791800680371c8444c87e50bce519c833813508a201341c6400f80321c84021400d806a001a005c0fd000e01040338075011e01e2004c0490c42009a003c147000e002c1fa87250706004408a800d0012005c3a383bb0fd2006c04a4009801a001c0058725070600243528005077601c402c835b04ce0082006c00b001a00141dd8096801b002c392800707ea004400b885f114a00140428056801700340294009800e0454004800a801b1c8c00380010085002e008800f01161b54391885f114a007402e40098002001c00b8089022a003c0088019008a032439185470cf221dc42e885f114a1cdc71f836500fd001e002800b000e0e0c0708007070602ac0038031001a02140048725077600b40588039000e00241dd802d003e01ba010c03900dd007e30292cd0031002600680070776007c03780090ec200ea00fc037070600943928605112638c400ad38101f9003602a8007800e00340008062801b00f401783f7001a008c055801500c1001e00083cd00be018400f80070042016c035401f80c20094913885f114a00a200ac01500d100760028084803705040384017800a012c00d939d003e01b417786cb012200640088017233e0c9c1498051003a08844a080332046048c07e903f00fa15f200bc04b00364c7c00f806d002e0bbc02781bf1dce05bc5db837f038e091c73281c5023d012e00d801f00da005c17781cb122605bc5db8d7b048e0b3c025811e8037007c036814f0d96024400d82ef28e2236428e86cb0b7212f4193401b85de0f9400d88d8802f0bbc365809100e61c5c362814f002e006e05184c51281005e3658017003501ce17786cb036a3fec6bd80d3176e0d5419389130d86005e25d801680db001400781470daa01b402080190cf21c8400f8011267e0004003807d254e03144498c592722217471884ab0c3e01fc38c807280db007c036800100f901b600281470032003c33c8721003e004443b88930e8e217471887b70daa52e416c8001000e4a9c955805d08020fa40ee84250b49017685d80fc808b002c02240538002017a026c70308650116002804507064c1c00883bb0032025c2be80fc808b0004020922700850106077803500821f2c228801901fa00040418be1013a0042020c00101de020c0208135006a176c2a7804508a205840a480ab01fa0064041929310ee1dd402686d90391011600c80fd17c2042400840418bb618348174037870602aa012c02b003e020a00ac05f0c0a489c4498e310049002e0058037002a00f400c80fd0cee010414983f716f9010600f8e57010603f40058037002a00f400c872110ee05243ba80ab0afa4e2402940378016010200ac015003e0ef406e8036801700bc00680450c2e007c0f6802f001605dc0368df907ce0fac01b834d0d6a01748f285f9072a18ac2af81f9125a00cc0a993b280db07b40bb8617001600bc00f871906e20dfc2fa85f902f218ac04986b500660fa413e876f125a2bfc1354045803e1b3c017403d803e000402c400d803e1b24006403783da1544022861b03da002c0bb8d6d271500be0f685290c2200dc017808d007a05dc005806d0e32157c1f383eb00660d34206406d8c22002c0bb85f50cb6026a01ec61100da17e438c83e707d60b64200803c80db00bc0468611006e007c04f85f526c2196c10e827d01420fac036894101a612e405a40a1a3c239bc25c89331279027e017808d003e1c642ae83eb2642131c0808018811b184431585f523ca1c6425584c307ce003c200808c805f184400f83bd0142027c26191e50bf2148c01740a19e7e0fac1f48717188d027e308801f077a002c0bb8173013709f4019834f010101ee8798080803f07b400f813d003e185c10e801f01360dc403d409b803e0fac18e839100f70024003403d801e006407e803d0e6a48aa00fc04100f618440f685290ec200dc04d83e923920f9c173831f0e320dfc10e821f0bf217d49c6851b003e257c9ea80ef02d9026e03d861103da100404f82eb063e087410f823d013647942fc8f5d0aba157c050409b8136003a050d3e702a6395204fc401001e18440f683eb0e3217e404dc4ab011b4c3407e407b8c221d8400140418ec20102036c3eb07d2092c1f0404d80da014c03483fb000a01341b3806e80e718342f9406b8376028202bd22501f9010e00393070022224c718809f005302ac012d18501f9001e055800703760094014929310be2294002928500c1001e0149293004a217c45280fd0db2001c85d4025802201ac0088043003202bc25e9119004a114429284b101f9010e00880570076010c3b0405780d60042021c011001e006402b805f0c0a010c034406b80d21804302814900be015ea128080805300a4034801901fa015c007804300f9015e25e80b9142e4f2403580248053132401580fd0db20064034807b0052015c02f808d001e02fc2588c0f017a4a5429585270a5a08dc19c8168805301a400c80a500ae003c0dd80ef00e61cdc306809b01fa00a443687fb0291029603492930032183407e86d901de00a40398e850291023e300808e8143003c03180c1013f001403040078802101c9428063000e018204ec157010101fea5c908720c5)) (q (ReplayFast.packedGroup 2 0x3c14b801a8007005c001802b003a022a001c0070aa2000c03d80108007007c00180190e42224c7188013002a011a009c0070aa201ec0038551204e117c2289499002e003400c8e410d96004a00fc0030032005c00385510286409c2288be101f9002e06d80068007005c003860d001a006439080410c72) (q (ReplayFast.packedGroup 1 0x4c0038005000202ac185800f06b60aec95340078022003400380410092021c00480650c95004e001800b000e154404480110032001c040800100b2) (ReplayFast.packedGroup 0 0x1a0064390800300160044044885f1086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34686 : (runProg 6 (evenMask 217) (s34686,get4 s34686 0) p34686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h84 h94 h96 h100 h109 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z661,Z4922,Z661,Z661⟩,⟨Z1553,(R (R Z5781 u115 115) u124 124),Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z7701,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u100 Z185 100),Z3858,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z843 65),(R (R Z5054 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u115 115),Z6174,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 Z361 71),Z4286,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1075,(R Z5370 u120 120),Z1075,Z1075⟩,⟨(R u7 Z1986 7),Z6650,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z515,Z4737,Z515,Z515⟩,⟨Z1282,(R Z5492 u124 124),Z1282,Z1282⟩,⟨Z2183,Z6962,Z2183,Z2183⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z704 u94 94),(R Z4946 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5840 u114 114) u120 120),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u63 Z2407 63)⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R u84 Z892 84),(R Z5220 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6326,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R Z2636 u52 52)⟩,⟨⟨(R u65 Z415 65),Z4332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,(R Z5398 u115 115),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6733,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z546,Z4790,Z546,Z546⟩,⟨(R u28 Z1349 28),(R Z5548 u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2224,Z7141,Z2224,Z2224⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z742 71),(R Z4973 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2463⟩,⟨⟨(R u7 Z309 7),(R Z4028 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z948 84),(R Z5275 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,Z6426,Z1909,Z1909⟩,(R Z2767 u125 125)⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R u7 Z1149 7),Z5422,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2074 100),Z6855,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z566 28),(R Z4811 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5718,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2245,Z7278,Z2245,Z2245⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z791,(R Z5023 u114 114),Z791,Z791⟩,⟨Z1743,Z6026,Z1743,Z1743⟩,Z2495⟩,⟨⟨(R u71 Z329 71),(R Z4102 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,Z5323,Z1046,Z1046⟩,⟨(R Z1950 u54 54),Z6570,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,⟨⟨Z484,(R Z4615 u124 124),Z484,Z484⟩,⟨(R u84 Z1220 84),Z5466,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R Z621 u45 45),(R Z4871 u115 115),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1485,Z5754,Z1485,Z1485⟩,⟨Z2275,Z7483,Z2275,Z2275⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z678,Z4928,Z678,Z678⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5796 u114 114),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2368 62),Z7778,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1849 100),Z6218,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨(R u71 Z365 71),(R Z4294 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z5376 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6674,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z522,(R Z4745 u114 114),Z522,Z522⟩,⟨(R u28 Z1300 28),(R (R Z5497 u114 114) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2188,Z7004,Z2188,Z2188⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z713 7),(R Z4950 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5848 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u109 Z2428 109)⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R u84 Z904 84),(R Z5229 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1866 100),Z6354,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u65 Z424 65),(R Z4346 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u94 94),(R (R Z5403 u114 114) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z6755,Z2038,Z2038⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u28 Z552 28),Z4795,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1381,(R Z5566 u114 114),Z1381,Z1381⟩,⟨Z2232,Z7193,Z2232,Z2232⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z749 71),Z5005,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5970,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2477 u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4040 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),(R Z5299 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6450,Z1924,Z1924⟩,(R u126 Z2806 126)⟩,⟨⟨Z469,(R Z4566 u114 114),Z469,Z469⟩,⟨(R u71 Z1165 71),Z5427,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6869,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z577,(R Z4824 u124 124),Z577,Z577⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5732 u114 114),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2252,Z7323,Z2252,Z2252⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,(R Z5027 u124 124),Z802,Z802⟩,⟨Z1756,Z6042,Z1756,Z1756⟩,Z2501⟩,⟨⟨(R u71 Z333 71),Z4192,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,Z5333,Z1053,Z1053⟩,⟨Z1957,Z6590,Z1957,Z1957⟩,(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,⟨⟨Z488,(R (R Z4684 u114 114) u120 120),Z488,Z488⟩,⟨(R u57 Z1242 57),(R Z5470 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,Z6897,Z2149,Z2149⟩,Z3321⟩,⟨⟨Z631,(R Z4884 u115 115),Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5758 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2283 100),Z7535,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z685,(R Z4934 u120 120),Z685,Z685⟩,⟨Z1590,(R Z5800 u124 124),Z1590,Z1590⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7787,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z859,Z5204,Z859,Z859⟩,⟨(R u100 Z1853 100),Z6266,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u71 Z369 71),Z4299,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R Z5380 u124 124),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6706,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z529,Z4774,Z529,Z529⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5503 u120 120),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2196,Z7044,Z2196,Z2196⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z720 7),Z4957,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2434⟩,⟨⟨Z294,Z3986,Z294,Z294⟩,⟨Z935,Z5258,Z935,Z935⟩,⟨(R Z1895 u45 45),Z6374,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2749⟩,⟨⟨(R u65 Z431 65),(R Z4358 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z5408 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),Z6770,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z556 28),Z4802,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1388 u92 92),(R Z5582 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2236,Z7223,Z2236,Z2236⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z768 32),(R Z5010 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,Z2485⟩,⟨⟨(R u71 Z320 71),(R Z4044 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5308 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1929,Z6498,Z1929,Z1929⟩,Z2825⟩,⟨⟨Z476,(R Z4578 u120 120),Z476,Z476⟩,⟨(R u71 Z1172 71),Z5455,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6884,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z593 u92 92),Z4859,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1458,(R (R Z5738 u114 114) u115 115),Z1458,Z1458⟩,⟨Z2261,Z7419,Z2261,Z2261⟩,Z3519⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z808 u96 96),(R (R Z5042 u114 114) u115 115),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1787 u36 36),Z6070,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2505⟩,⟨⟨(R u7 Z337 7),Z4254,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,(R Z5337 u120 120),Z1060,Z1060⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z492,(R (R Z4688 u114 114) u124 124),Z492,Z492⟩,⟨(R u121 Z1268 121),(R Z5476 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z6909,Z2159,Z2159⟩,Z3327⟩,⟨⟨(R u109 Z641 109),(R (R Z4889 u114 114) u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u62 Z1509 62),Z5770,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2336 109),Z7601,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z699 u94 94),Z4941,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5809 u115 115) u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2391 126),Z7793,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z265,Z3876,Z265,Z265⟩,⟨Z884,Z5213,Z884,Z884⟩,⟨(R u100 Z1857 100),Z6306,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2632⟩,⟨⟨(R u1 Z389 1),(R Z4307 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,Z5386,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z541,Z4784,Z541,Z541⟩,⟨Z1341,(R Z5540 u124 124),Z1341,Z1341⟩,⟨Z2210,Z7073,Z2210,Z2210⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z733 71),(R Z4963 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R (R Z5863 u115 115) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2454⟩,⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z942 u20 20),Z5268,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1902 109),Z6390,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2758⟩,⟨⟨Z452,(R Z4414 u124 124),Z452,Z452⟩,⟨(R u7 Z1143 7),(R Z5413 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2061 100),Z6789,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u28 Z562 28),(R Z4807 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1392 u92 92),(R Z5711 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,Z7261,Z2240,Z2240⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z778 32),(R Z5016 u115 115),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1734 u36 36),Z6006,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2489⟩,⟨⟨(R u71 Z325 71),Z4082,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,Z5318,Z1023,Z1023⟩,⟨Z1939,Z6514,Z1939,Z1939⟩,(R u63 Z2830 63)⟩,⟨⟨Z480,(R Z4584 u124 124),Z480,Z480⟩,⟨Z1182,Z5460,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6888,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z597 u92 92),(R Z4865 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1470 u61 61),(R Z5743 u115 115),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2269,Z7457,Z2269,Z2269⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3835,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z814 1),(R Z5047 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6090,Z1791,Z1791⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z341 7),Z4272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1070,Z5366,Z1070,Z1070⟩,⟨Z1976,Z6630,Z1976,Z1976⟩,(R u57 Z2935 57)⟩,⟨⟨Z503,(R (R Z4722 u120 120) u124 124),Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5488 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6935,Z2166,Z2166⟩,Z3351⟩,⟨⟨Z653,(R (R Z4896 u115 115) u124 124),Z653,Z653⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5776 u114 114) u120 120),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7639,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z663,Z4923,Z663,Z663⟩,⟨(R u32 Z1554 32),(R Z5783 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2364 62),Z7714,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3859,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z845 65),Z5193,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1845 100),Z6178,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u71 Z362 71),Z4288,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,(R Z5371 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z517,Z4740,Z517,Z517⟩,⟨Z1288,(R (R Z5494 u114 114) u115 115),Z1288,Z1288⟩,⟨Z2185,Z6978,Z2185,Z2185⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z705,(R Z4947 u115 115),Z705,Z705⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5841 u114 114) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u63 Z2411 63)⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z895,Z5224,Z895,Z895⟩,⟨(R u100 Z1862 100),Z6330,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),Z5399,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z6744,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z547,Z4792,Z547,Z547⟩,⟨Z1358,(R Z5549 u124 124),Z1358,Z1358⟩,⟨Z2226,Z7144,Z2226,Z2226⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z745 71),(R Z4974 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2465⟩,⟨⟨(R u7 Z312 7),(R Z4030 u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z969 u115 115),Z5278,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u109 Z1911 109),Z6434,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R Z2769 u125 125)⟩,⟨⟨Z460,Z4556,Z460,Z460⟩,⟨(R u71 Z1158 71),Z5424,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6857,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z573,Z4816,Z573,Z573⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5719 u114 114),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2246,Z7289,Z2246,Z2246⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z795,(R Z5024 u115 115),Z795,Z795⟩,⟨(R u100 Z1749 100),Z6029,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2497⟩,⟨⟨(R u71 Z330 71),(R Z4110 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1049,(R Z5324 u120 120),Z1049,Z1049⟩,⟨Z1951,Z6574,Z1951,Z1951⟩,(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,⟨⟨Z485,(R Z4616 u124 124),Z485,Z485⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5467 u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2138,Z6894,Z2138,Z2138⟩,Z3317⟩,⟨⟨(R Z625 u45 45),(R Z4873 u120 120),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1487,(R Z5755 u114 114),Z1487,Z1487⟩,⟨(R u100 Z2277 100),Z7485,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z679,(R Z4931 u114 114),Z679,Z679⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5797 u115 115),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7781,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6222,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2570⟩,⟨⟨(R u71 Z366 71),(R Z4296 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1081,(R Z5377 u115 115),Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z6686,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z523,(R Z4749 u124 124),Z523,Z523⟩,⟨(R u28 Z1302 28),(R Z5499 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,Z7005,Z2189,Z2189⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z714 7),Z4952,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5850 u120 120) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R u109 Z2429 109)⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z907,(R Z5230 u115 115),Z907,Z907⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u65 Z427 65),(R Z4348 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1128 u94 94),(R Z5404 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z6756,Z2044,Z2044⟩,Z3018⟩,⟨⟨Z553,(R Z4796 u120 120),Z553,Z553⟩,⟨Z1384,(R (R Z5572 u114 114) u115 115),Z1384,Z1384⟩,⟨Z2233,Z7198,Z2233,Z2233⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z751 71),(R Z5006 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2478 u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4041 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5301 u114 114) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,Z6466,Z1925,Z1925⟩,(R u126 Z2807 126)⟩,⟨⟨Z470,(R Z4568 u114 114),Z470,Z470⟩,⟨(R u71 Z1167 71),(R Z5428 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z6870,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z579,Z4849,Z579,Z579⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5733 u115 115),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2254,Z7366,Z2254,Z2254⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z805 u96 96),(R Z5036 u114 114),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1763 u114 114),Z6058,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2502⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨Z1054,(R Z5334 u114 114),Z1054,Z1054⟩,⟨Z1960,Z6597,Z1960,Z1960⟩,(R (R Z2877 u115 115) u127 127)⟩,⟨⟨Z489,(R (R Z4685 u114 114) u124 124),Z489,Z489⟩,⟨(R u57 Z1244 57),(R Z5471 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6898,Z2151,Z2151⟩,Z3322⟩,⟨⟨(R u109 Z632 109),Z4885,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5759 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2286 100),Z7538,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z689,(R Z4935 u124 124),Z689,Z689⟩,⟨Z1591,(R (R Z5804 u114 114) u120 120),Z1591,Z1591⟩,⟨(R u126 Z2386 126),Z7788,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,(R Z5206 u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6274,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R Z2586 u52 52) u54 54)⟩,⟨⟨(R u71 Z370 71),Z4300,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1098 u54 54),Z5383,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2010 71),Z6713,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z535,Z4775,Z535,Z535⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5504 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,Z7049,Z2198,Z2198⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z722 7),Z4959,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5857 u114 114) u120 120),Z1659,Z1659⟩,(R u109 Z2438 109)⟩,⟨⟨Z295,Z3988,Z295,Z295⟩,⟨(R Z938 u20 20),Z5261,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u45 45),Z6378,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2751⟩,⟨⟨Z436,(R Z4362 u124 124),Z436,Z436⟩,⟨(R u7 Z1137 7),(R (R Z5409 u115 115) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),Z6779,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z558 28),Z4803,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1389 u92 92),(R (R Z5584 u120 120) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2237,Z7237,Z2237,Z2237⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z770 32),Z5012,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1720,Z5994,Z1720,Z1720⟩,Z2486⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5310 u120 120) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,Z2826⟩,⟨⟨Z477,(R Z4581 u124 124),Z477,Z477⟩,⟨(R u71 Z1174 71),Z5457,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6885,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z594,Z4861,Z594,Z594⟩,⟨Z1461,(R Z5739 u114 114),Z1461,Z1461⟩,⟨(R Z2264 u36 36),Z7420,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3521⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z809 u96 96),(R Z5043 u114 114),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1788 u36 36),Z6074,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2506⟩,⟨⟨(R u7 Z338 7),Z4255,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1062,(R Z5338 u124 124),Z1062,Z1062⟩,⟨Z1973,Z6614,Z1973,Z1973⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z493,(R (R Z4702 u115 115) u124 124),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5477,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,Z6911,Z2160,Z2160⟩,Z3333⟩,⟨⟨(R u109 Z644 109),(R (R Z4891 u114 114) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u62 Z1510 62),(R Z5771 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7602,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z701 u94 94),Z4942,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5812 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z7795,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨(R Z885 u20 20),Z5215,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6313,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2633⟩,⟨⟨(R u1 Z392 1),(R Z4308 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,(R Z5387 u120 120),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z543,Z4785,Z543,Z543⟩,⟨(R u28 Z1343 28),Z5542,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2212,Z7078,Z2212,Z2212⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z736 71),(R Z4964 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),(R (R Z5864 u115 115) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2455⟩,⟨⟨(R u7 Z305 7),Z4014,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨Z1903,Z6398,Z1903,Z1903⟩,Z2761⟩,⟨⟨Z453,(R Z4416 u124 124),Z453,Z453⟩,⟨(R u7 Z1145 7),(R (R Z5415 u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z6828,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z563 28),(R Z4808 u115 115),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5712 u115 115),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2241,Z7264,Z2241,Z2241⟩,Z3471⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,⟨Z780,(R Z5018 u120 120),Z780,Z780⟩,⟨(R Z1735 u36 36),Z6010,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2490⟩,⟨⟨(R u71 Z326 71),Z4086,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1025,Z5320,Z1025,Z1025⟩,⟨(R Z1945 u54 54),Z6518,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2831⟩,⟨⟨Z481,Z4594,Z481,Z481⟩,⟨(R u32 Z1197 32),(R Z5461 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2125 121),Z6889,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z598 u92 92),(R Z4866 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1471 u61 61),(R (R Z5745 u115 115) u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 Z2270 100),Z7458,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3531⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3837,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z817 1),(R (R Z5048 u115 115) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1792 100),Z6098,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2515 57)⟩,⟨⟨(R u7 Z342 7),Z4276,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,(R Z5367 u114 114),Z1072,Z1072⟩,⟨Z1977,Z6634,Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨Z506,Z4734,Z506,Z506⟩,⟨(R u121 Z1277 121),(R Z5489 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6937,Z2171,Z2171⟩,Z3352⟩,⟨⟨Z654,(R Z4899 u124 124),Z654,Z654⟩,⟨(R u62 Z1518 62),(R (R Z5777 u114 114) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7656,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z675,Z4926,Z675,Z675⟩,⟨(R u32 Z1556 32),(R Z5784 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u62 Z2365 62),Z7771,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z5194,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1846 100),Z6190,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z363 71),(R Z4290 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5373,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6662,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z518,Z4741,Z518,Z518⟩,⟨(R u28 Z1290 28),(R Z5495 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2186,Z6987,Z2186,Z2186⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z707 7),Z4948,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5843 u115 115),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u63 Z2420 63)⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,⟨(R u84 Z901 84),Z5225,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6334,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2719⟩,⟨⟨(R u65 Z421 65),Z4342,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u94 94),(R Z5400 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,Z6749,Z2030,Z2030⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z549 28),(R Z4793 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1378,(R Z5554 u115 115),Z1378,Z1378⟩,⟨Z2228,Z7158,Z2228,Z2228⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z746 71),(R Z4977 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5962,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2472⟩,⟨⟨(R u7 Z314 7),(R Z4032 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z997 84),(R Z5283 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u109 Z1914 109),Z6438,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R Z2770 u125 125)⟩,⟨⟨Z461,Z4562,Z461,Z461⟩,⟨(R u71 Z1161 71),(R Z5425 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6858,Z2083,Z2083⟩,(R u62 Z3193 62)⟩,⟨⟨Z574,Z4817,Z574,Z574⟩,⟨(R u28 Z1404 28),(R Z5720 u115 115),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2248,Z7296,Z2248,Z2248⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z797,Z5025,Z797,Z797⟩,⟨(R u100 Z1751 100),Z6030,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2499⟩,⟨⟨(R u71 Z331 71),(R Z4114 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1050,(R Z5325 u124 124),Z1050,Z1050⟩,⟨Z1953,Z6578,Z1953,Z1953⟩,(R (R Z2874 u115 115) u120 120)⟩,⟨⟨Z486,(R Z4666 u124 124),Z486,Z486⟩,⟨Z1235,(R Z5468 u115 115),Z1235,Z1235⟩,⟨Z2145,Z6895,Z2145,Z2145⟩,Z3318⟩,⟨⟨Z628,(R Z4874 u124 124),Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5756 u115 115),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z7508,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z680,(R Z4932 u115 115),Z680,Z680⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5798,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7783,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z854 65),(R Z5202 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1851 100),Z6250,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u71 Z367 71),Z4297,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6690,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z525,Z4768,Z525,Z525⟩,⟨Z1313,(R (R Z5500 u115 115) u120 120),Z1313,Z1313⟩,⟨Z2190,Z7008,Z2190,Z2190⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z716 7),Z4955,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1620 32),(R (R Z5853 u114 114) u115 115),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u109 Z2431 109)⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R Z915 u114 114),(R Z5232 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1893 u45 45),Z6366,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u65 Z428 65),(R Z4350 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R (R Z5405 u114 114) u120 120),Z1129,Z1129⟩,⟨Z2046,Z6757,Z2046,Z2046⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u28 Z554 28),(R Z4797 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1385,(R (R Z5575 u114 114) u124 124),Z1385,Z1385⟩,⟨Z2234,Z7218,Z2234,Z2234⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z754,(R Z5007 u115 115),Z754,Z754⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2480 u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4042 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5303 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1926,Z6482,Z1926,Z1926⟩,(R u126 Z2818 126)⟩,⟨⟨Z472,(R Z4570 u115 115),Z472,Z472⟩,⟨(R u71 Z1169 71),(R Z5429 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z6874,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z581,Z4852,Z581,Z581⟩,⟨Z1447,(R Z5735 u120 120),Z1447,Z1447⟩,⟨Z2255,Z7369,Z2255,Z2255⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z806,(R Z5037 u115 115),Z806,Z806⟩,⟨Z1765,Z6065,Z1765,Z1765⟩,Z2503⟩,⟨⟨(R u7 Z335 7),(R Z4246 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,(R Z5335 u115 115),Z1056,Z1056⟩,⟨Z1963,Z6598,Z1963,Z1963⟩,Z2888⟩,⟨⟨Z490,(R (R Z4686 u114 114) u124 124),Z490,Z490⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z6900,Z2154,Z2154⟩,Z3323⟩,⟨⟨(R u109 Z635 109),(R Z4886 u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5768 u114 114),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2291 u124 124),Z7598,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z691,Z4937,Z691,Z691⟩,⟨(R Z1600 u96 96),(R (R Z5805 u114 114) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2388 126),Z7790,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z873,Z5208,Z873,Z873⟩,⟨(R u100 Z1855 100),Z6282,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2629⟩,⟨⟨Z386,(R Z4305 u124 124),Z386,Z386⟩,⟨(R Z1101 u54 54),(R Z5384 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2012 71),Z6722,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z538,Z4777,Z538,Z538⟩,⟨(R Z1339 u94 94),(R (R Z5506 u120 120) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2200,Z7059,Z2200,Z2200⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3730,Z35,Z35⟩,⟨(R u7 Z723 7),(R Z4960 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R (R Z5858 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u109 Z2440 109)⟩,⟨⟨Z296,Z3990,Z296,Z296⟩,⟨(R Z940 u20 20),(R Z5262 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u109 Z1899 109),Z6382,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2755⟩,⟨⟨Z440,(R Z4363 u124 124),Z440,Z440⟩,⟨(R u7 Z1139 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),Z6780,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u28 Z560 28),Z4804,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1390 u92 92),Z5708,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,Z7258,Z2238,Z2238⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z774 32),Z5014,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1729,Z5998,Z1729,Z1729⟩,Z2487⟩,⟨⟨(R u71 Z322 71),Z4062,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5316,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1935,Z6506,Z1935,Z1935⟩,(R u63 Z2827 63)⟩,⟨⟨Z478,(R Z4582 u124 124),Z478,Z478⟩,⟨(R u71 Z1175 71),(R Z5458 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6886,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z595 u92 92),(R Z4862 u114 114),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1464,(R (R Z5740 u114 114) u120 120),Z1464,Z1464⟩,⟨(R Z2267 u36 36),Z7440,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z810 u96 96),(R (R Z5044 u114 114) u120 120),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1789 u36 36),Z6082,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2507⟩,⟨⟨(R u7 Z339 7),Z4256,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,Z5363,Z1064,Z1064⟩,⟨Z1974,Z6618,Z1974,Z1974⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z499,(R (R Z4704 u115 115) u124 124),Z499,Z499⟩,⟨(R u121 Z1271 121),(R Z5478 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,Z6912,Z2161,Z2161⟩,Z3335⟩,⟨⟨Z646,(R (R Z4892 u114 114) u124 124),Z646,Z646⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5772 u124 124),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7604,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z702 u94 94),Z4943,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5814 u120 120) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z7823,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨(R Z887 u20 20),(R Z5216 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1859 100),Z6318,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u1 Z398 1),Z4316,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,(R Z5388 u124 124),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2965⟩,⟨⟨Z544,Z4788,Z544,Z544⟩,⟨(R u28 Z1346 28),(R Z5545 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z7139,Z2220,Z2220⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z739 71),Z4968,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459⟩,⟨⟨(R u7 Z306 7),Z4022,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z944 84),(R Z5271 u114 114),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u109 Z1905 109),Z6406,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2764⟩,⟨⟨Z456,(R Z4546 u124 124),Z456,Z456⟩,⟨(R u7 Z1146 7),Z5420,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z6851,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z564,Z4809,Z564,Z564⟩,⟨(R u28 Z1397 28),(R Z5714 u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2242,Z7266,Z2242,Z2242⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z785,(R Z5019 u124 124),Z785,Z785⟩,⟨(R u100 Z1739 100),Z6014,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2491⟩,⟨⟨(R u71 Z327 71),Z4088,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,(R Z5321 u114 114),Z1032,Z1032⟩,⟨(R Z1948 u54 54),Z6522,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u63 Z2836 63)⟩,⟨⟨Z482,Z4596,Z482,Z482⟩,⟨(R Z1205 u20 20),(R Z5462 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6890,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z599,Z4869,Z599,Z599⟩,⟨(R Z1472 u61 61),(R Z5748 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2272,Z7460,Z2272,Z2272⟩,Z3534⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3839,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u1 Z823 1),(R (R Z5049 u115 115) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z6126,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z2516 57)⟩,⟨⟨(R u7 Z343 7),Z4278,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1073,(R Z5368 u115 115),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z6638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z512,Z4735,Z512,Z512⟩,⟨(R u121 Z1279 121),Z5490,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6942,Z2175,Z2175⟩,Z3353⟩,⟨⟨Z655,(R (R Z4901 u120 120) u124 124),Z655,Z655⟩,⟨(R u62 Z1519 62),(R Z5779 u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2348,Z7659,Z2348,Z2348⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z677,Z4927,Z677,Z677⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z5786 u120 120) u124 124),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2367 62),Z7775,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z5197,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6202,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z364 71),(R Z4292 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1078,Z5375,Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z6670,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z519,Z4744,Z519,Z519⟩,⟨(R u28 Z1291 28),(R (R Z5496 u114 114) u120 120),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2187,Z6988,Z2187,Z2187⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z710 7),(R Z4949 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1614 32),(R (R Z5845 u115 115) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2423 u45 45)⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u84 Z902 84),Z5228,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6350,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2735⟩,⟨⟨(R u65 Z422 65),Z4344,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u94 94),(R Z5401 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2033,Z6751,Z2033,Z2033⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z551,(R Z4794 u115 115),Z551,Z551⟩,⟨Z1379,(R Z5557 u124 124),Z1379,Z1379⟩,⟨Z2230,Z7167,Z2230,Z2230⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z748 71),Z5002,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z5966,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2475 u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4038 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5296 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1920,Z6446,Z1920,Z1920⟩,(R Z2771 u125 125)⟩,⟨⟨Z467,Z4564,Z467,Z467⟩,⟨(R u71 Z1163 71),(R Z5426 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z576,Z4819,Z576,Z576⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5723 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2249,Z7298,Z2249,Z2249⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z799,(R Z5026 u120 120),Z799,Z799⟩,⟨(R u100 Z1753 100),Z6041,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2500⟩,⟨⟨(R u71 Z332 71),(R Z4116 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,Z5330,Z1051,Z1051⟩,⟨Z1954,Z6586,Z1954,Z1954⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨Z487,(R Z4668 u124 124),Z487,Z487⟩,⟨(R u57 Z1239 57),Z5469,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2147,Z6896,Z2147,Z2147⟩,Z3319⟩,⟨⟨(R u109 Z629 109),(R Z4883 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5757,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2281,Z7518,Z2281,Z2281⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z683,Z4933,Z683,Z683⟩,⟨(R u63 Z1566 63),(R Z5799 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7786,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z856 65),(R Z5203 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6257,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R Z2582 u52 52) u54 54)⟩,⟨⟨(R u71 Z368 71),Z4298,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1087,(R Z5379 u120 120),Z1087,Z1087⟩,⟨(R u7 Z1997 7),Z6698,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z526,Z4769,Z526,Z526⟩,⟨Z1322,(R (R Z5501 u115 115) u124 124),Z1322,Z1322⟩,⟨Z2194,Z7038,Z2194,Z2194⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2432⟩,⟨⟨Z293,(R Z3967 u124 124),Z293,Z293⟩,⟨Z917,(R Z5233 u124 124),Z917,Z917⟩,⟨Z1894,Z6370,Z1894,Z1894⟩,Z2746⟩,⟨⟨(R u65 Z430 65),Z4356,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),Z6760,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z555,Z4799,Z555,Z555⟩,⟨Z1386,(R (R Z5579 u115 115) u124 124),Z1386,Z1386⟩,⟨Z2235,Z7221,Z2235,Z2235⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,(R Z5009 u120 120),Z758,Z758⟩,⟨Z1706,Z5982,Z1706,Z1706⟩,Z2482⟩,⟨⟨(R u71 Z319 71),(R Z4043 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),(R (R Z5305 u115 115) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z6490,Z1928,Z1928⟩,(R (R Z2821 u114 114) u120 120)⟩,⟨⟨Z473,(R Z4572 u115 115),Z473,Z473⟩,⟨(R u71 Z1171 71),Z5454,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6880,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z585,(R Z4857 u124 124),Z585,Z585⟩,⟨Z1455,(R Z5736 u124 124),Z1455,Z1455⟩,⟨Z2258,Z7414,Z2258,Z2258⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z807 u96 96),(R Z5040 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1779,Z6066,Z1779,Z1779⟩,Z2504⟩,⟨⟨(R u7 Z336 7),(R Z4248 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,Z5336,Z1058,Z1058⟩,⟨Z1971,Z6602,Z1971,Z1971⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z491,(R (R Z4687 u114 114) u124 124),Z491,Z491⟩,⟨(R u121 Z1265 121),(R Z5475 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2157,Z6908,Z2157,Z2157⟩,Z3326⟩,⟨⟨Z637,(R Z4887 u124 124),Z637,Z637⟩,⟨(R u62 Z1507 62),(R Z5769 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2334 109),Z7599,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z696,Z4938,Z696,Z696⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5807 u115 115),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2390 126),Z7791,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z882,Z5212,Z882,Z882⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6294,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2630⟩,⟨⟨Z387,(R Z4306 u124 124),Z387,Z387⟩,⟨(R Z1102 u54 54),(R Z5385 u115 115),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2013 71),Z6723,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z540,(R Z4782 u124 124),Z540,Z540⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5536 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2207,Z7071,Z2207,Z2207⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z725 7),Z4962,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2452 u127 127)⟩,⟨⟨Z298,Z3992,Z298,Z298⟩,⟨(R Z941 u20 20),(R Z5266 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1900,Z6386,Z1900,Z1900⟩,Z2757⟩,⟨⟨Z450,(R Z4364 u124 124),Z450,Z450⟩,⟨(R u7 Z1141 7),(R Z5412 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6784,Z2058,Z2058⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z561,Z4806,Z561,Z561⟩,⟨(R Z1391 u92 92),Z5710,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2239,Z7259,Z2239,Z2239⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z777 32),(R Z5015 u114 114),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1731,Z6002,Z1731,Z1731⟩,Z2488⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5317,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1937,Z6510,Z1937,Z1937⟩,Z2828⟩,⟨⟨Z479,(R Z4583 u124 124),Z479,Z479⟩,⟨Z1177,(R Z5459 u115 115),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6887,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z596 u92 92),(R Z4863 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1469 u61 61),(R (R Z5741 u114 114) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2268 u36 36),Z7456,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3833,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z811,(R (R Z5045 u114 114) u124 124),Z811,Z811⟩,⟨(R Z1790 u36 36),Z6086,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z340 7),Z4270,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,Z5364,Z1067,Z1067⟩,⟨Z1975,Z6626,Z1975,Z1975⟩,(R u57 Z2933 57)⟩,⟨⟨Z500,(R Z4716 u124 124),Z500,Z500⟩,⟨(R u121 Z1274 121),(R Z5479 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2162,Z6923,Z2162,Z2162⟩,Z3341⟩,⟨⟨Z652,(R Z4894 u115 115),Z652,Z652⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5774 u114 114) u115 115),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7627,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z703 u94 94),Z4945,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1605 u127 127),(R Z5839 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2401,Z7827,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨(R u84 Z891 84),Z5218,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6322,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u1 Z402 1),Z4330,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1112,(R Z5397 u114 114),Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z6731,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z545,Z4789,Z545,Z545⟩,⟨(R u28 Z1347 28),(R Z5546 u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2222,Z7140,Z2222,Z2222⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z740 71),Z4969,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R (R Z5869 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2461⟩,⟨⟨(R u7 Z308 7),(R Z4026 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z945 84),(R Z5272 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u109 Z1908 109),Z6422,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2766 u125 125)⟩,⟨⟨Z458,(R Z4548 u124 124),Z458,Z458⟩,⟨(R u7 Z1148 7),Z5421,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6852,Z2071,Z2071⟩,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨(R u28 Z565 28),(R Z4810 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1398 28),(R Z5715 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2243,Z7267,Z2243,Z2243⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z788,Z5022,Z788,Z788⟩,⟨(R u100 Z1740 100),Z6018,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2493⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,(R Z5322 u115 115),Z1044,Z1044⟩,⟨(R Z1949 u54 54),Z6530,(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z2848⟩,⟨⟨Z483,(R Z4614 u124 124),Z483,Z483⟩,⟨(R u84 Z1209 84),Z5464,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6892,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z620,(R Z4870 u114 114),Z620,Z620⟩,⟨Z1484,(R (R Z5750 u120 120) u124 124),Z1484,Z1484⟩,⟨(R u100 Z2273 100),Z7470,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3854,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z840 65),(R Z5052 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1796 100),Z6133,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z344 7),Z4280,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1074,Z5369,Z1074,Z1074⟩,⟨(R u7 Z1984 7),Z6642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z514,Z4736,Z514,Z514⟩,⟨(R u121 Z1280 121),(R Z5491 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,Z3355⟩,⟨⟨Z657,Z4921,Z657,Z657⟩,⟨(R u62 Z1520 62),(R (R Z5780 u115 115) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),Z7674,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34686 ok34686)
