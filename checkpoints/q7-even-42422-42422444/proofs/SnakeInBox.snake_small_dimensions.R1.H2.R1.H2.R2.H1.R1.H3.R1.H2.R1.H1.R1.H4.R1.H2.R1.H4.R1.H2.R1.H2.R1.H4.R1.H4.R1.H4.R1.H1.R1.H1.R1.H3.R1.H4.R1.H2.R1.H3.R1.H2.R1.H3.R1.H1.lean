import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s39625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 7305793463174249873470) (lf 57349)) (node (lf 3422871587) (lf 8634085116382599184408) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1103490770289606676) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7453376395475658784780) (lf 15772475619) (lf 15772475619))) (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 1035926877187407924) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906513093) (lf 134703463465030) (lf 15906513093) (lf 15906513093)) (node (lf 1071986469458493610) (lf 101165136347158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 774702707851493400) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 117660629778496) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 7969669054559328321544) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 936845484885409824) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 15704342539) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 131957099724906) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 999900281473581064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138821) (lf 3309887) (lf 8781623064364780814404) (lf 1138821)) (node (lf 55528894275589) (lf 100067101294636) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1103489671180615706) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 7674539170375017906196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8412697181293080428596) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1103496271203270726) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929839) (lf 7231916392896497319958) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 1482931) (lf 8855491103254022799424) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 909801896485847048) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 936857579513495584) (lf 8121147479) (lf 8121147479))) (node (node (lf 1270031589404983306) (lf 1080983766665396314) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819259563) (lf 8634112174264247173210) (lf 12819259563) (lf 12819259563)) (node (lf 6376087583) (lf 7969885227341442498568) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 936849888971980842) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 128654404042796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1103490771363348516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7305658332095684329492) (lf 16040911047) (lf 16040911047))) (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 12214403126) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 6493884492663606050824) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994799) (lf 7453376400973216923670) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810731505810817156) (lf 105557948629003) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 1080983764853276744) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 6272640657369000624136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307161176) (lf 936849888569327652) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846491) (lf 94568200896536) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 1103472077786349576) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1004422578034032798) (lf 7305577262904345001996) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 7453376415266868084784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 134702523826218) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7969876226739257507860) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 9150548930943806783542) (lf 16040452267) (lf 16040452267)) (node (lf 16174948497) (lf 7231790284410349322248) (lf 16174948497) (lf 16174948497)) (node (lf 16175194289) (lf 7453376403172240179226) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782145171) (lf 117656804573256) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 126458467762266) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043033) (lf 8191120055436793167880) (lf 136903762043033) (lf 136903762043033)) (node (lf 7449862207) (lf 8781623046772594769956) (lf 7449862207) (lf 7449862207))) (node (node (lf 35736342749209) (lf 1116976278525247512) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 1103478675124649996) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 8781388846397831544844) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 972885284000301124) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3309873) (lf 8191246185913173721150) (lf 548869)) (node (lf 15235063971) (lf 8634103130781108699160) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 134700240994326) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8781623033578455236620) (lf 15772442787) (lf 15772442787))) (node (node (lf 9740205143287027277830) (lf 3490145) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994736874783047434250) (lf 119858847760436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129756332376260) (lf 134705074077790) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941739) (lf 972859988789952534) (lf 1941739) (lf 1941739))) (node (node (lf 14027202705) (lf 963853892201398296) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 126456722931776) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 828747002958528520) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 114361557975072) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507029) (lf 16107044875) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614297241) (lf 8412697199984778100822) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410617757850) (lf 7453340364479616499720) (lf 120410617757850) (lf 120410617757850)) (node (lf 3449251) (lf 7674737338654227218470) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3440961) (lf 8191327255104513048646) (lf 1138823)) (node (lf 11611185315) (lf 864785691287486508) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 16443179040) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 101165002129428) (lf 1892455) (lf 1892455))) (node (node (lf 1206988890464952330) (lf 3506539) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1351104630041640972) (lf 8634085131775761973300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 1103496271471706186) (lf 14027448523) (lf 14027448523)) (node (lf 7584210991) (lf 855785094336987158) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 15033172040) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1071931485487104008) (lf 119311441649815) (lf 119311441649815)) (node (lf 974903) (lf 972888576092618784) (lf 974903) (lf 974903))) (node (node (lf 14698143899) (lf 1080987064931844192) (lf 14698143899) (lf 14698143899)) (node (lf 12752142506) (lf 9150666044325327929434) (lf 12752142506) (lf 12752142506)) (node (lf 123710025195735) (lf 7969903241739952013320) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 7969885246033140170794) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8265105209906579554348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1103503965503078436) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 7674611227969055965204) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1116992771199664182) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 7453115184498247565320) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913600174) (lf 7674755344256643710998) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 12886040640) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1080992560946430024) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 7231871349203642138632) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 7305793448880598712356) (lf 16712130777) (lf 16712130777))) (node (node (lf 2080595991) (lf 7084369463003828371480) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 134702523547656) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338081) (lf 7305586270103599759372) (lf 6510338081) (lf 6510338081)) (node (lf 3195163) (lf 7969903263730184568880) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 1368229) (lf 9150666019036560490540) (lf 1368229) (lf 1368229)) (node (lf 15772278987) (lf 1103503965905731626) (lf 15772278987) (lf 15772278987)) (node (lf 1630363545428901930) (lf 7969885233938512265236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8855419040162426601526) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7969660047360073564168) (lf 6107619411) (lf 6107619411)) (node (lf 16175177937) (lf 792723697592205344) (lf 16175177937) (lf 16175177937))) (node (node (lf 7896026202252887867526) (lf 123154362794056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 125359358771296) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006220952) (lf 7305703361494888349704) (lf 136354006220952) (lf 136354006220952)) (node (lf 210014103650366) (lf 7969786164642314584102) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 53330676293649) (lf 125354526933016) (lf 53330676293649) (lf 53330676293649)) (node (lf 140750441922736) (lf 1103490769752735756) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668560) (lf 8191102043237306908684) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 7453376426261984362564) (lf 155659)) (node (lf 15235113123) (lf 810742495758942252) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 6493929535256949604372) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 106507) (lf 3424613) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 128654940913716) (lf 15772000427) (lf 15772000427)) (node (lf 129756332327052) (lf 1103496270666399806) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177901) (lf 7969732112650693017622) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 1080947482513244184) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 8412697187890150195264) (lf 16174817457) (lf 16174817457)) (node (lf 65426780905495) (lf 7674539163777948139528) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 891817184522125344) (lf 1728691) (lf 1728691))) (node (node (lf 119309428007061) (lf 16644137080) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 8486511197877514797142) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 7969903258232626429990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8191327260602071187536) (lf 1204363)) (node (lf 125905692565667) (lf 11543314476) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 134704133701664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 972858889278324756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611021453) (lf 3342703) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 8634103146174271488052) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1103500669920936016) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 972878684648833046) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243006692703223812) (lf 12080021515) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1482805) (lf 16107044936) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 828752500516749320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 1080989262411497479) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 9150639029324633423974) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 8191291192222633558024) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 936849889374634032) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 8486484153190006341676) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1103486373450989606) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 7674638249566820237332) (lf 1892581) (lf 1892581))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 5534689829625983565832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856716849) (lf 8191327228716233981974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 123159664394326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882073) (lf 7969741112153366380552) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018041) (lf 7453376408669798318116) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375596055) (lf 8486322012608304431128) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1103492968507588616) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 747674506507845644) (lf 6510288977) (lf 6510288977)) (node (lf 3178785) (lf 8781650074967428808752) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3178841) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 8412535051706494795828) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 1103490772168654896) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245291) (lf 7969903248337021779988) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 1105931) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 9150620988537844842550) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586579) (lf 6051207670890045292552) (lf 6107586579) (lf 6107586579)) (node (lf 141303419117745) (lf 792724797103849504) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 136354475212896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087635) (lf 8191147077034557440008) (lf 6376087635) (lf 6376087635)) (node (lf 17248952545) (lf 891813892429758502) (lf 17248952545) (lf 17248952545))) (node (node (lf 87046201075363972919787536) (lf 136349643374616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 1103512759985618956) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 891813890684928012) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 936859785516154954) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 7969903274725300846660) (lf 548883)) (node (lf 55528894275619) (lf 8412526040109193527340) (lf 55528894275619) (lf 55528894275619)) (node (lf 1459221259480481796) (lf 1103500666028621846) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 195719848296484) (lf 7674521155976508391444) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 3408231) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 8265105214304626065460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 1103500669115629636) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 810742494416699403) (lf 3422740499) (lf 3422740499)) (node (lf 1466419) (lf 8634103152771341254720) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 101164196823048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007221) (lf 936856480001851424) (lf 2007221) (lf 2007221))) (node (node (lf 7969822186296669536392) (lf 1117010364392734806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 8486529214475047567450) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 8191237149027105013768) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 8781623047872106397734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 1103478676735262756) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 7674584206371291693076) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1417357) (lf 3457393) (lf 1417357) (lf 1417357)) (node (lf 1062946280693907596) (lf 8855491096656953032756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 5460866824533992112136) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 7305793441184017317910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 1080962874132037643) (lf 10268876933) (lf 10268876933)) (node (lf 169328347742228) (lf 1035945568885194824) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798002144061571270) (lf 7674584199774221926408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 7969786163542802956324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261708) (lf 1080992560946429963) (lf 1261708) (lf 1261708)) (node (lf 4362592303) (lf 1103463281693196296) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 5534689831825006821388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277077) (lf 7674728336952530599984) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8486511174787770613804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1103496269055787046) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974501) (lf 7305766418486741418004) (lf 1974501) (lf 1974501))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (node (lf 16174948559) (lf 6124985639985762959368) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792661942320) (lf 828753601236353050) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100615582834835) (lf 1105992) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 131955757547606) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 7231889363602151653384) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105589) (lf 7969903257133114802212) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 8486367048604578218008) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 1103512759717183496) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 936825693675978764) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326241) (lf 972881985465417790) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 1351817) (lf 8412580087702768582708) (lf 1351817) (lf 1351817)) (node (lf 15906513099) (lf 1103503966308384816) (lf 15906513099) (lf 15906513099)) (node (lf 131407411765419) (lf 8191327227616722354196) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 126452897726475) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 1035933474257174592) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 7010438362724686807048) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 936839987327189024) (lf 811059) (lf 811059))) (node (node (lf 48930482233367) (lf 15301959780) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639157) (lf 136354743648356) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 8855401009271242670104) (lf 2885984291) (lf 2885984291)) (node (lf 6644359235) (lf 1103478675661520916) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1071957875780075532) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 999913478834339920) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 7453376422963449479230) (lf 90117)) (node (lf 6644097059) (lf 8855446045267516456984) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 1103496267847827476) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7969885229540465754124) (lf 15504007363) (lf 15504007363))) (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1053941275965325364) (lf 1400875) (lf 1400875)) (node (lf 14027366541) (lf 134703731900490) (lf 14027366541) (lf 14027366541)) (node (lf 1062978719843958954) (lf 882787994900365334) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940557) (lf 864774700399067160) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 119859653066816) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 8191029983444245594120) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 972874282441244704) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 15704612970) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 136355146301546) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 1071957875511640072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3318163) (lf 8191237165519779430438) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204357) (lf 3350935) (lf 7969903275824812474438) (lf 1204357)) (node (lf 10773132750418740527108) (lf 8043600165833586163756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47833655337027) (lf 134701180551200) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676933) (lf 738671705165398036) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652990688889487364) (lf 3391851) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 8486484157588052852788) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1103500669249847366) (lf 6375989319) (lf 6375989319)) (node (lf 7584211047) (lf 7305703369191469744150) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 963864887317676076) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 9150666030031676768320) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 936823494652723208) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 972886377069330464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1270064574955216906) (lf 1117012563684425818) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 12819259547) (lf 8855473103149164445786) (lf 12819259547) (lf 12819259547)) (node (lf 6376054863) (lf 8191246156226359771144) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 7305793452179133595690) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 131952938975276) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 1103492970386636836) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 7674593213570546450452) (lf 16040911015) (lf 16040911015))) (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 963870381587365942) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 828739306377019400) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 7674737329858134196246) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 12885426183) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1117018059967332424) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924214) (lf 972878685588357156) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214846487) (lf 8412490000317058220056) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 1103473177297993736) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7674737344151785357360) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 8855473077860397006892) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1103490771766001706) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076604459) (lf 8191237155624174780436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 7305577260705321746440) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 7969885237237047148570) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782210711) (lf 117653516124171) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 128657491050586) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 828759097586614280) (lf 136904298930329) (lf 136904298930329)) (node (lf 210014640652382) (lf 828755801064947750) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53330676293663) (lf 117657945423896) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115624272048) (lf 134702523580428) (lf 106115624272048) (lf 106115624272048)) (node (lf 1153045214564909264) (lf 828753600296828940) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 999906881764573252) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 7969903271426765963326) (lf 155655)) (node (lf 11476983971) (lf 8855464059666025971736) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1103472078725873686) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 675621310113693716) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 114362766885004) (lf 134706147819630) (lf 114362766885004) (lf 114362766885004)) (node (lf 15906726061) (lf 7231862349700968775702) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248239752) (lf 1008889888475185176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16174686381) (lf 128655746220096) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 7231817306008113594376) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 118759604551712) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507017) (lf 16643981319) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526453) (lf 8634058128869695373398) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 7674701293364533772296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 7969885243834116915238) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3473729) (lf 8781623065464292442182) (lf 1204359)) (node (lf 12148056227) (lf 105564659515436) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 134703328296992) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365639) (lf 882786895388737556) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9731940485) (lf 3539307) (lf 9731940485) (lf 9731940485)) (node (lf 1351106279510409228) (lf 8855446060660679245876) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448519) (lf 1103500669518282826) (lf 14027448519) (lf 14027448519)) (node (lf 7449960551) (lf 882806692101259286) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 15301640264) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 6125057697579801018376) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 972891874627551264) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269907) (lf 1117015860944044039) (lf 1269907) (lf 1269907)) (node (lf 12752142490) (lf 8634103170363527299168) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195727) (lf 8191264170624869285896) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 7969903260431649685546) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8634040091381441675308) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103512761596231716) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 7231916391796985692180) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 3375481) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 117659958689846) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 7969624018563054534664) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317645164718) (lf 7969903249436533407766) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47830836387863) (lf 963875882433953856) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 1117021358502264904) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 7305658325498614562824) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130745) (lf 7674728330355460833316) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 1103486371437723656) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 7674521151578461880332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 1450151) (lf 100067638165556) (lf 1450151) (lf 1450151)) (node (lf 14698504387) (lf 134702523875376) (lf 14698504387) (lf 14698504387)) (node (lf 1630361895557480490) (lf 8191246162823429537812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 9150566945342316298294) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151171) (lf 8191020976244990836744) (lf 5839151171) (lf 5839151171)) (node (lf 132507057660081) (lf 882795691481792544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551489900678) (lf 136348502523976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570648) (lf 7453277314084833198088) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17249018097) (lf 8191147093527231856678) (lf 17249018097) (lf 17249018097))) (node (node (lf 10625612834976808763408) (lf 126454038577176) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140750441873584) (lf 1103496267310956556) (lf 140750441873584) (lf 140750441873584)) (node (lf 140752589619408) (lf 828755799320117260) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326247) (lf 972886383511928902) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 7674737355146901635140) (lf 286731)) (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1103489670912180246) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542244) (lf 828744804740546580) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 221195) (lf 3457381) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 131953475846196) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1103500668712976446) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733))) (node (node (lf 3422724115) (lf 1116976279532273688) (lf 3422724115) (lf 3422724115)) (node (lf 16174686353) (lf 8486484164185122619456) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 738665108095631368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019663920054450) (lf 936853181466918944) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 828746454143238280) (lf 1008923973335646294) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 8855464093750886432854) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 7453367386077380771848) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 8781559997477323096102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8781623070961850581072) (lf 1335435)) (node (lf 125906229436579) (lf 963864884029227052) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 134704670638112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 6125057704176870785044) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11610988677) (lf 3375473) (lf 11610988677) (lf 11610988677)) (node (lf 130303739125901) (lf 8855464075059188760628) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1103503968992739416) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 999900282413105174) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268876947) (lf 963869285364187188) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 16643981384) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 7010501413119470108680) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 7305658340891777351716) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094669) (lf 1080989262411497483) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211759) (lf 9150666050922397696102) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099727) (lf 8781587002582412951560) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326223) (lf 972878686393663536) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 8634058105779951190060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 1103489671985922086) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081639) (lf 882806691967041556) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078771728) (lf 5682263782215928414216) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 202317723713616) (lf 8781623039076013375510) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517438318590189256710) (lf 1080969472745799744) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 125358687682646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 8191102041038283653128) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956054201) (lf 7674737337554715590692) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 1103496267042521096) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510288929) (lf 792710503452639244) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 882809992917844030) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3227993) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 864790089333997620) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 1103492971191943216) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 7969930269934786052116) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 117656804573195) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 9150666024534118629430) (lf 62125695672337) (lf 62125695672337)) (node (lf 12470404365078690807826) (lf 6124994647185017716744) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445818464107209818288) (lf 101166210138144) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13745439023113) (lf 15301640199) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087627) (lf 8781442887394336833544) (lf 6376087627) (lf 6376087627)) (node (lf 17248952513) (lf 909828290939273254) (lf 17248952513) (lf 17248952513))) (node (node (lf 10625756967207516176400) (lf 8265105198911463276568) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 5570601027) (lf 1103464382010146836) (lf 5570601027) (lf 5570601027)) (node (lf 6778806339) (lf 936849886958714892) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 972888582535184458) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3473719) (lf 7969930296323065118788) (lf 548899)) (node (lf 29140078338053) (lf 8486313016404165951532) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 1103503964563554326) (lf 15369543875) (lf 15369543875)) (node (lf 15906676963) (lf 7969669061156398088212) (lf 15906676963) (lf 15906676963))) (node (node (lf 1269899) (lf 3424615) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8634040095779488186420) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1103503967650562116) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 7969741119849947774998) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570224147) (lf 819749699241558060) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 8855464081656258527296) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 855758700152094728) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 972885277557686304) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 1026940568519524359) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136902151184537) (lf 8634103167064992415834) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376087639) (lf 8781532959386884407304) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 7305703380186586021930) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 123156845821996) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 134702523777060) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911075) (lf 6494001592850987663380) (lf 16040911075) (lf 16040911075))) (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 864791188845625398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 5534653800828964536328) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 7674728322658879438870) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147957909) (lf 12214919222) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 1053959967663112264) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 7969732104954111623176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 8781442902787499622436) (lf 16577650871) (lf 16577650871))) (node (node (lf 10335977612) (lf 1117021359509012586) (lf 10335977612) (lf 10335977612)) (node (lf 4362592287) (lf 1103464381204840456) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926708973726) (lf 666609712812425228) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 8634085127377715462188) (lf 11745419427) (lf 11745419427)) (node (lf 12101460473106039095364) (lf 1103500667102363686) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040037) (lf 7674701299961603538964) (lf 2040037) (lf 2040037))) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 8043744286519220420662) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 6493920521460625080328) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723467824) (lf 882806692369694746) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 118207768879251) (lf 589835) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 136353804124246) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438467608) (lf 7305676339897124077576) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105581) (lf 7969930278730879074340) (lf 2105581) (lf 2105581))) (node (node (lf 12819095703) (lf 10201137176) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 134699569905676) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 972854491231813644) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 891820490707484740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 1515697) (lf 12080185396) (lf 1515697) (lf 1515697)) (node (lf 14027415693) (lf 1103512762401538096) (lf 14027415693) (lf 14027415693)) (node (lf 129207851638955) (lf 6125012669280108625942) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 128651921014795) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 1053947873035092032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 7231799291609604079624) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 972868784883023904) (lf 679987) (lf 679987))) (node (node (lf 48929945346057) (lf 15436144742) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 128658296356966) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765570287405265141786) (lf 909828288926007304) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 3422855203) (lf 8265123213309972791320) (lf 3422855203) (lf 3422855203)) (node (lf 5570650179) (lf 134702523645972) (lf 5570650179) (lf 5570650179)) (node (lf 15772459235) (lf 7305793435686459179020) (lf 15772459235) (lf 15772459235)) (node (lf 3440941) (lf 1071971072872398928) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 7674737351848366751806) (lf 155653)) (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1103500665894404116) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7969903243938975268876) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 1116991671688036404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906513037) (lf 134704134553680) (lf 15906513037) (lf 15906513037)) (node (lf 16175177963) (lf 891795194289324054) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 83571943997464) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 8781325793804024987656) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 107764488110112) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 16107044871) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 136355548954736) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 7231979435594699227144) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326211) (lf 8781532975879558823974) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335429) (lf 3375425) (lf 7969930297422576746566) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8264961094718503436332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 134701314785312) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369543845) (lf 747678904554356756) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206973497100812292) (lf 3441003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1351106279510458404) (lf 8855419039062914973748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 1103503967784779846) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 7674638250666331865110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 981879282806915079) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 14362001480) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 972852292208558088) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 999907975236206624) (lf 974951) (lf 974951))) (node (node (lf 10404368998033136959498) (lf 1026943867054456839) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819194011) (lf 8855491117547673960538) (lf 12819194011) (lf 12819194011)) (node (lf 6376054815) (lf 8781541966586139164680) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 7969876238833885413418) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1103496268921569316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 8781397857995132813332) (lf 16577781959) (lf 16577781959))) (node (node (lf 647199) (lf 3506547) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1008906378532159542) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 7969885235038023893014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 30238247673875) (lf 12886007872) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296204436) (lf 1053968763756265544) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 1071957877390688292) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228128799) (lf 8486276976612030644248) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 1103475376321282056) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 7674512144379207122956) (lf 6510338137) (lf 6510338137)) (node (lf 3326231) (lf 7969885249331675054128) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 9150620983040286703660) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 1103496269324222506) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630363545429098570) (lf 7453376399873705295892) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8412697182392592056374) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898670224) (lf 7453151213295266594824) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419363505) (lf 7969903251635556663322) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6715326495144419672198) (lf 119852807815179) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007638) (lf 7010555456314998652936) (lf 136354476007638) (lf 136354476007638)) (node (lf 210014640652350) (lf 828759099599880230) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 35736342700049) (lf 119856968712216) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231119024) (lf 1103486371706159116) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709958062288) (lf 7305658327697637818380) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 1071964475802632260) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 7969930293024530235454) (lf 286727)) (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1103473178237517846) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 6051207677487115059220) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 3375461) (lf 10268844169) (lf 10268844169)) (node (lf 11611234467) (lf 125356405981236) (lf 11611234467) (lf 11611234467)) (node (lf 129756332376204) (lf 1103489673596534846) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177957) (lf 7305649325995941199894) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 1035911486239457304) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 131954281152576) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 7305604282303086018568) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 122058139484192) (lf 1859795) (lf 1859795))) (node (node (lf 119309428007063) (lf 16644104312) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 8855419057754612645974) (lf 106115288703129) (lf 106115288703129)) (node (lf 794715) (lf 7969849198544423469064) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3522881) (lf 8781650087062056714310) (lf 1335431)) (node (lf 15369281699) (lf 8043645201829859950636) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 134703462531104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365607) (lf 891794094777696276) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11611021453) (lf 3285391) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1103503968053215306) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 891813891356016662) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 15435874376) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 6272631650169745866760) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 999913472794427424) (lf 7986798647) (lf 7986798647))) (node (node (lf 1794203) (lf 1117015861950873696) (lf 1794203) (lf 1794203)) (node (lf 12752076954) (lf 8855473106447699329120) (lf 12752076954) (lf 12752076954)) (node (lf 123710025195679) (lf 8781559980984648679432) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 882806693846089776) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 8265123224305089069100) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 1103478676869480486) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 119858981978166) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 8190984947447971807240) (lf 62128917192721) (lf 62128917192721)) (node (lf 1076488969238724782) (lf 7969930271034297679894) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447000599) (lf 981890281211904064) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 1117024657037197384) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 7453232278088559411208) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 8191237164420267802660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375596059) (lf 8264961083723387158552) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 1103489669972656136) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 7969669056758351577100) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 7896026217641687826484) (lf 1515687) (lf 1515687)) (node (lf 15772246211) (lf 1103486374122078256) (lf 15772246211) (lf 15772246211)) (node (lf 131407546245347) (lf 8781541973183208931348) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 83571943604235) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 8634103147273783115830) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 8781316786604770230280) (lf 5839151123) (lf 5839151123)) (node (lf 17248952529) (lf 936838887815544864) (lf 17248952529) (lf 17248952529))) (node (node (lf 7896026205551422750854) (lf 136347495497739) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 128657893703776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007576) (lf 7674638242969750470664) (lf 136354476007576) (lf 136354476007576)) (node (lf 17249018081) (lf 855785095410728998) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756950164884619280) (lf 128653061865496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1597507) (lf 1103500665357533196) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 828759097855049740) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 7969885260326791331908) (lf 548875)) (node (lf 1351717) (lf 8043591158634331406380) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 1103490770423824406) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1603336999258325028) (lf 7231799298206673846292) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3539301) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 136351522422836) (lf 15772016811) (lf 15772016811)) (node (lf 5436465227) (lf 1103490773510832196) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 7231871356900223533078) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 810742494416699399) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607889) (lf 8634058116775067467840) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151126) (lf 747672307484590088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 891820483057057824) (lf 2040053) (lf 2040053))) (node (node (lf 972861642219094152) (lf 1035945571099918422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136901614280857) (lf 8412724223781565628506) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510338139) (lf 7674728314962298044424) (lf 6510338139) (lf 6510338139)) (node (lf 3227913) (lf 7969930279830390702118) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 1116987273641525292) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 134705073340448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 6493992585651732906004) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 792728653582860428) (lf 8634112153373526245428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1103512765085892696) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 1071957876451164182) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516071190675) (lf 981883684142137396) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 1008923970718318664) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 7231862342004387381256) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 8781397866791225835556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10335977612) (lf 1117018060974129252) (lf 10335977612) (lf 10335977612)) (node (lf 35738356211743) (lf 9150666053121420951658) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245099679) (lf 8191327221019652587528) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195157) (lf 1071957878195994672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8855419034664868462636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 1103490771497566246) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974503) (lf 891813891221798932) (lf 1974503) (lf 1974503))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 666607513789169672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 202317723713584) (lf 747682203089240090) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279848181766) (lf 1116998269764829248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 126458199326806) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287234073) (lf 8781397851398063046664) (lf 53332287234073) (lf 53332287234073)) (node (lf 16711884985) (lf 7969885242734605287460) (lf 16711884985) (lf 16711884985))) (node (node (lf 10671579287) (lf 8265006119719660945432) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 1103500665089097736) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510223393) (lf 882782497342226444) (lf 6510223393) (lf 6510223393)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 105565196386356) (lf 1450149) (lf 1450149)) (node (lf 8634058124478159274122) (lf 1103496269726875696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 8191291198819703324692) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 123154362793995) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446929) (lf 12885491776) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698602707) (lf 6493929528659879837704) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 882796790993436704) (lf 974947) (lf 974947))) (node (node (lf 48929945346069) (lf 15301927012) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 128658162139236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586635) (lf 855785093397463048) (lf 6107586635) (lf 6107586635)) (node (lf 17248821441) (lf 936849888703545382) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 8412679151501408124952) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 972878683977744396) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 1071967774337515594) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 8191291225207982391364) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 8855247897879028072492) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1103473178505953306) (lf 15369543813) (lf 15369543813)) (node (lf 15369789637) (lf 8191029990041315360788) (lf 15369789637) (lf 15369789637))) (node (node (lf 1400971) (lf 3457383) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 8855401024664405458996) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1103512763743715396) (lf 5302214727) (lf 5302214727)) (node (lf 7584211051) (lf 7674611229068567592982) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 11543085063) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 9150611986836148224064) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 882780298318970888) (lf 119311441748167) (lf 119311441748167)) (node (lf 991351) (lf 999906875724562464) (lf 991351) (lf 991351))) (node (node (lf 972878684850651272) (lf 1026940571136852058) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16711622809) (lf 8855464095949909688410) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938719) (lf 7453376393276635529224) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178765) (lf 8191147095726255112234) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 125355869110316) (lf 15369412773) (lf 15369412773)) (node (lf 963883583311200390) (lf 1103486373316771876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007367) (lf 828753600833699860) (lf 15504007367) (lf 15504007367))) (node (node (lf 385041) (lf 3539313) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 105565330604086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 630578716770140168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 7969876227838769135638) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516071190661) (lf 105557948628999) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1080981565829988424) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 8191093033839028895752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 882806693040783396) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1212556) (lf 1117024658043895920) (lf 1212556) (lf 1212556)) (node (lf 4228309039) (lf 1103466580228128776) (lf 4228309039) (lf 4228309039)) (node (lf 1008928926708908190) (lf 6124985642184786214924) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 8191237171017337569328) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 8855446056262632734764) (lf 12282290339) (lf 12282290339)) (node (lf 12101460469257547055112) (lf 1103503965637296166) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040049) (lf 7305793440084505690132) (lf 2040049) (lf 2040049))) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8265105215404137693238) (lf 11745452199) (lf 11745452199)) (node (lf 16175079633) (lf 828743704423596040) (lf 16175079633) (lf 16175079633)) (node (lf 17248952559) (lf 891813891624452122) (lf 17248952559) (lf 17248952559))) (node (node (lf 118208171548823) (lf 1138760) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 123159932829786) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930391) (lf 7453250292487068925960) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007277) (lf 8191291207615796346916) (lf 2007277) (lf 2007277))) (node (node (lf 14966579351) (lf 1008889885857742872) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744825) (lf 1103472078054785036) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 6125057699778824273932) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 909834889216999492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209157) (lf 3195229) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450121) (lf 963869282075738164) (lf 1450121) (lf 1450121)) (node (lf 13624713357) (lf 134702926594110) (lf 13624713357) (lf 13624713357)) (node (lf 1071986469458690250) (lf 7305604289999667413014) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436219409) (lf 131950455947275) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 1080969471201968192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 882802288551657504) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 15704342535) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 131956831289446) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066955) (lf 936849886690279432) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 7305793449980110340134) (lf 3227907) (lf 3227907))) (node (node (lf 6644080675) (lf 8412697165899917639704) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 1103486372243030036) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 7969876222341210996748) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 999917876880851032) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 7969885257028256448574) (lf 286725)) (node (lf 12013838499) (lf 8486529178191163850776) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1103503964429336596) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8191327223218675843084) (lf 15772442819) (lf 15772442819))) (node (node (lf 9740205143286557491204) (lf 3342687) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 117659824472116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 134704671424600) (lf 15906414733) (lf 15906414733)) (node (lf 15906726117) (lf 936831191234117654) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 10201653272) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 125357211287616) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 6493947543058389352456) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 108863999754272) (lf 2023651) (lf 2023651))) (node (node (lf 101715094462613) (lf 16107233392) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 8265123247394833252438) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 7305766411889671651336) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 7453376409769309945894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 3408193) (lf 8781587036667273412678) (lf 1597573)) (node (lf 10773348927598900822020) (lf 8412535047308448284716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 134701985955872) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 792714901499150356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652990688889487364) (lf 3457387) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 9150566944242804670516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1103512763877933126) (lf 7449862223) (lf 7449862223)) (node (lf 7584211023) (lf 7969786155846221561878) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 1008900883591462956) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 14630469704) (lf 1499315) (lf 1499315)) (node (lf 135804250415303) (lf 999873890375434248) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 936859778536783904) (lf 974935) (lf 974935))) (node (node (lf 1302683) (lf 1080987063388209159) (lf 1302683) (lf 1302683)) (node (lf 12013887643) (lf 9150639022727563657306) (lf 12013887643) (lf 12013887643)) (node (lf 105784551419033653416149022) (lf 7674755336560062316552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326221) (lf 7453376411968333201450) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 8043744281021662281772) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1103500666968145956) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7305676346494193844244) (lf 16577781927) (lf 16577781927))) (node (node (lf 647215) (lf 3539315) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1035927976699035702) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 7305541231908302716936) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 8191246163922941165590) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830433718291) (lf 12885426187) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 1080990361923141704) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 7010510420318724866056) (lf 53332287348809) (lf 53332287348809)) (node (lf 25233924184) (lf 7674701308757696561188) (lf 25233924184) (lf 25233924184))) (node (node (lf 6375612447) (lf 98966247473176) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 1103478674856214536) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 7231799293808627335180) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 8191246178216592326704) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 9150638997438796218412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1103500667370799146) (lf 14698537163) (lf 14698537163)) (node (lf 1630363545429098538) (lf 7674737328758622568468) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 3473791) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 8634058111277509328950) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 7674512142180183867400) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 747687700647411744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7895918115861830975622) (lf 123151745351687) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 136354072559706) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687640) (lf 7231916385199915925512) (lf 123159866687640) (lf 123159866687640)) (node (lf 210014640521278) (lf 7305703377987562766374) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922744) (lf 1103489670241091596) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668568) (lf 7453232280287582666764) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 8191327250706466537534) (lf 548871)) (node (lf 12013887651) (lf 6715425585324827770924) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 55531981545509) (lf 6124994653782087483412) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 684626317392527492) (lf 3391845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (node (lf 129755929673868) (lf 1103490773108179006) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974509) (lf 7674584207470803320854) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 1053925884748972056) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 136352327729216) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 130854232637472) (lf 1859763) (lf 1859763))) (node (node (lf 119307280490633) (lf 16643981323) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184565) (lf 9150566962934502342742) (lf 136902151184565) (lf 136902151184565)) (node (lf 23354671194) (lf 8191210127429340741640) (lf 23354671194) (lf 23354671194)) (node (lf 3383707) (lf 8781541983078813581350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8191291228506517274698) (lf 1597575)) (node (lf 99517413499043) (lf 8855301941074556616748) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 134703730999328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 936830091722489876) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187981) (lf 3309935) (lf 1187981) (lf 1187981)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1103512764146368586) (lf 16040730831) (lf 16040730831)) (node (lf 7449960495) (lf 936849887629803542) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 15704342600) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 6493992579054663139336) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 999917870841004064) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698143899) (lf 1053967664244621323) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 9150666049822886068324) (lf 11946770586) (lf 11946770586)) (node (lf 123710025162959) (lf 7969930263337716285448) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260687) (lf 891813893100847152) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137507) (lf 8412697176895033917484) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 134702523793446) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999717) (lf 7453277320681902964756) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 8781280757807751200776) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1974385) (lf 8191291199919214952470) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 1008911878707740736) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 119861129461846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106505241) (lf 7674593206973476683784) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018073) (lf 8781532974780047196196) (lf 17249018073) (lf 17249018073))) (node (node (lf 4228112407) (lf 8412535036313332006936) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 1103490769484300296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 738667307118886924) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 8781623053369664536624) (lf 3326235) (lf 3326235)))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 8043600170231632674868) (lf 1368201) (lf 1368201)) (node (lf 15772377291) (lf 1103489672657010736) (lf 15772377291) (lf 15772377291)) (node (lf 131407546245323) (lf 7674755343157132083220) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 105562176487435) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 8855473083357955145782) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586627) (lf 675614713043927048) (lf 6107586627) (lf 6107586627)) (node (lf 16174948529) (lf 972867685371379744) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 7969786148149640167432) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 882806693175001126) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625756967207516225552) (lf 131951596797976) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 1103503963892465676) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 8191147079233580695564) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 1071965575314260038) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 8781541999571487998020) (lf 286739)) (node (lf 55528357404707) (lf 8264952087519248678956) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940559313576148996) (lf 1103496267982045206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1603336999258325028) (lf 7305586274501646270484) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3359079) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 8043744285419708792884) (lf 15771984035) (lf 15771984035)) (node (lf 5436465223) (lf 1103496271069052996) (lf 5436465223) (lf 5436465223)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 810742499986800684) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 9150566950839874437184) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511405016791359471638) (lf 792708304429383688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007269) (lf 909834881834975264) (lf 2007269) (lf 2007269))) (node (node (lf 972878684850667668) (lf 1080981567373705302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526425) (lf 8855446081551400173658) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 7969876220142187741192) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 8191327237512327004198) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 117659287601196) (lf 11611185285) (lf 11611185285)) (node (lf 118211393151171) (lf 1103473179177041956) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 7305649324896429572116) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11610988677) (lf 3441009) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693907620) (lf 8855473082258443518004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 1103512765488545886) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 7305766419586253045782) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147925139) (lf 1080962874132037639) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 1026938369496236104) (lf 169328347856916) (lf 169328347856916)) (node (lf 135804653068439) (lf 7305649318299359805448) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 7305676355290286866468) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261716) (lf 1117019160485757030) (lf 1261716) (lf 1261716)) (node (lf 4362592311) (lf 1103458883646619656) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926708973774) (lf 8781623031379431981064) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227925) (lf 7305793455477668479024) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 9150566939844758159404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 1103492970520854566) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040039) (lf 936849887495585812) (lf 2040039) (lf 2040039))) (node (node (lf 1433739) (lf 3539321) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 6051198663690790535176) (lf 15101206735) (lf 15101206735)) (node (lf 1657386792661942320) (lf 891797393312579610) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 589831) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 128657222615126) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 6494019600652427411464) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812229816) (lf 8191246171619522560036) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 1103503963624030216) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 909804095509102604) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 936853188446388286) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 8043645206227906461748) (lf 1515685) (lf 1515685)) (node (lf 14027415749) (lf 1103500667773452336) (lf 14027415749) (lf 14027415749)) (node (lf 131407411962027) (lf 8781587009179482718228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 125353386082315) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 963875879145504832) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 828744803935240200) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 891803990382395424) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 15301640203) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 131956697071716) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905995) (lf 882806691161735176) (lf 52232909905995) (lf 52232909905995)) (node (lf 1157561459784024256) (lf 972878685722574886) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2617548835) (lf 8634040080386325397528) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 1103473178103300116) (lf 5570617411) (lf 5570617411)) (node (lf 7181459491) (lf 999900281742016524) (lf 7181459491) (lf 7181459491)) (node (lf 3375405) (lf 972891881070067792) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 8191327254005001420868) (lf 1106053)) (node (lf 55528357404677) (lf 819749695013699628) (lf 55528357404677) (lf 55528357404677)) (node (lf 125357547602052) (lf 1103478676064174106) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369789605) (lf 7305604288900155785236) (lf 15369789605) (lf 15369789605))) (node (node (lf 1663115) (lf 3539303) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 8265123228703135580212) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1103492972668338246) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 828759098526138390) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 9150620994035402981440) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 891787497707929608) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 909835981346619424) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1080983764853276679) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433594008) (lf 9150612001129799385178) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6376087631) (lf 7674737322161552801800) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 891813892698193962) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 126455380754476) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1103489671851704356) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577847527) (lf 7231871355800711905300) (lf 16577847527) (lf 16577847527))) (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 8412580088802280210486) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 6124949611188743929864) (lf 1712209) (lf 1712209)) (node (lf 131407411994831) (lf 8191237156723686408214) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12147925125) (lf 105562176553024) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296319140) (lf 1117010363385823304) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 8781388844198808289288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 891813892295540772) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 134699301470216) (lf 4228309023) (lf 4228309023)) (node (lf 1008928926440472734) (lf 6493920523659648335884) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 8781532981377116962864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 8634103141776224976940) (lf 15503515811) (lf 15503515811)) (node (lf 12101460473106039078920) (lf 1103512761730449446) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549855972) (lf 7674728321559367811092) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1695879) (lf 3359103) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 8412679167994082541622) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 7010429355525432049672) (lf 15101206673) (lf 15101206673)) (node (lf 16175194321) (lf 936849887898239002) (lf 16175194321) (lf 16175194321))) (node (node (lf 118209782161559) (lf 117653516124167) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 7674611221371986198536) (lf 123709622509721) (lf 123709622509721)) (node (lf 17181868268) (lf 8191327236412815376420) (lf 17181868268) (lf 17181868268))) (node (node (lf 14966841503) (lf 1026904284635660312) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744817) (lf 1103473177566429196) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 828752500785184780) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 936856486981271620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3277149) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515657) (lf 981883680853655604) (lf 1515657) (lf 1515657)) (node (lf 15906463885) (lf 134703329247300) (lf 15906463885) (lf 15906463885)) (node (lf 1071986469458690218) (lf 747680004065984534) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9731940489) (lf 136348502523915) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1116998268757803072) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 7674521149379438624776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 891809487940616224) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233365) (lf 15704580202) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 136354877866086) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 972878683709308936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7674728331454972461094) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 8855419023669752184856) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1103489670777962516) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 8191237151226128269324) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 1071975470918910040) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p39625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff2884c0f52211468e34b82b6a3430b1407c83d305ed111603c8444a18b16f42df882189ea162240fc88510411f96167806f03960f0486287e51192207a8cfc597148d215641188548f8f23643e3512d812203bc151804b01451fa600e912d0fd14676087817102a1466e01c8023083d46661fe841ea0a7016c829519785c21b328cac4b70c99464e15180ef2185464687c825580de09523d7c073232103263d780c8a323157c047518f82220682880c0ed2201463608484ab01cd462e08484ad01cd462618080e6a30f0c0c07347b9915a1ee28acc3d303d51ea606491590f51461641c8790a1fb01ac04b90fd22c5460e45e882f105a0f628c0c7c9107545d61c2836c8347024c0d147ab819245d43d550e9a1d203228bfc2c9218945f60c181eca2f704040dc51799076213e46d884ea2ef027416a80e6a2eb236c4278462a2e7039c04c81b88f771eec46c90dca1d70324875815288eb027c23a517190ae133a8b7c455099d0226044911103e1459e0e5809322cd45b636884d0a2d712b42e0516986961f0a8b3c1170696443a8afd15f08e9458e24a806b07ea458a8b2c06b22c7113c2175161a1fe028a8afc02f01cd1ece3d980c8a2bb03243d488d90f2202128adc06b02ee054a89cc5cf2271456646c885709a1455e3ca885aa2ab1ea4064515386220fa28a8d0c704a9230646e88c10df9452e035914aa29f03cc8a6c06b0111452e0228080a2930104051514782ee03cc16187c2a28b01ac86a43b3876607aa879c3d305f943662e784d48f8701ac3e188850fd2094c00b800721b11f0e03587990f8643ca874d0e904ad450e2c981eca1b7032486d81f0a2831efc3e550df803a032486f877a8fe722143f9513f80ea07742928166906b232441a513d823a445a421c823108543fe87f80c8a2771eac06450e1819243840d04541819215042675139819213542a0c5410f5144de88881eaa26b1e543d04285812a0a12899c7bf0fa944c643088230f4d44be46788288f0f1e1c430512d910a1e0243bc8dd10ed233e46888ce8f631ec4064512b90de222c474512982e20cda83dc6550d991fb63f6907b05ed449e05c82bca24b09ec1b650afa15e0cd2891c4dd0de5448639385970ecd447e38e8742a23b02840de48df91c2237c85947b58f6a236c3c9511b895e039a88cc4bb0b79445e03a81db06b605923f7c2870192437c3f7511591b21fb2889c8c90fc944463ea879591921e52884c06f2211443e03680c921d6055a886c3ff0921029e04882a3014d442e8578742a213010c04050b1a1621d0a3cfc8db0f3d430686082f8a20f40f444650f7812a01bc0ff90f7050e1f8c882c8db0fdd43a687487e4a20701bc87b51018382032405290ff8f5223643ce4a638d3a298a87ec8430f0f03243c387b28f5b1eb406450fb819210bc3d6883d919220f287cc7e9110a210287bc1ff04a943d61fa850f086943ce040800502a143c605182f710071e7c46d8802a1df027c25480e6a1db43ac0644809901203223dfc8c90f7d43ae3df90e991921eb2404c7af20ea05423c1c7831011439e46c87baa1cb01b402280f302ee435604090bf819242fc3c847cd915a1f323f0d0d50fc1438e46c87e08f93236c3e4483991b220e2870c7c921bf236c3d550dd8fa207b286dd0bf0fa11f063e088ad0fcd43660a8808121af1eec86ac8d90f21434e3e990d191b61ed2867c099219b026c0dc506b813e41aa865c7830fd1432647188a391ba228a863c7e901921e0c3d850c583fe094a861c2f72183032440090bf91b21ea245cc27507d51e2e3c588b8a17b1c743c78764a17708f483e5041896e170240ec71d20811e363c6881c8f1f1e3c46f50b982be0dc285bc0af092142d638f8740a1671c743b350b1866e42be466880d91ba2032854c71921511e26467878910520f523c7c78f11961d12856c2e907a942ae395842b0a2542a618f8340a14f1cd438a876f07061d5a852c71d0e89428e103803ca1431ca43b3439582760e5284fc825102b238440a43958e2a0c841ca8340a13b237c470880aa1370c6c19b50278d4610ac813502b8a8e10ac8155099829a0d42461c8c30df9425e3c4881906a121a64708868901f0eac1d6832d05310c56468880e860b0c5418280e6a12b00dc01c860aa12708441708298a12302bc0dc508f829a1452846c7010ebd422e17a81e507b1422616e8298906313c420a801d106223643bc50878d1211bc24450858ec61b4c46f88e11165420e39483b7069d42061d583af013a081416f8298a0ff027c258840508e941f638c838b067d41ee46c8800a0f301e421f8737087941de41f9075915a1f02839c43f20e318f43228712a0df0c8419f420981b2037c01e4207840e0824389506d80f212c421e506b896611d2834c4bb01cd419e09184fea0cb1c1c386853ca0c712542695061895a139282fc4cf20bb20e42a0c8d910ad14ee2a087090a75416e2ef875ea0b312ac2ddc07907fa10fa2dbc5bb01c616da82bc4ab09c9415625685bca0a701cc083808ea0a312ac21e504f848e08cc01e504d8e86184c825c8cd111f23744475049816a1d6c26f8491208f01940de50458b3e15ec2508762825b048c09681b6a0871c74326869920831d0c3b2903f919640f647088dea0771c8c3a2503985e21b6a81bc20b05ba099a81ac2f10549) (ReplayFast.packedGroup 6 0xeba2bdc59b0af54ab6048809525154aae1908342a5531dc43af52a786360edc1a852a5835a4a8e2378588a5431644859529f8e76057c1b7529d85220eba334c69d0cd14a6e2fd867ca5331dd41f3529788de160a94ac1ad0b094a4e3b9831107d546b638b91aca5231dcc3af528f8bfe17f401e528da25e0f5a945c2f1054d4a263ff82a8a50f0a4433f5285832206da941c29107514a06170927f840a0a6293ec097012a49c293dc8cf114949e618383e4a4ef233c3a25275895a49ce27180e6a4e317c4335484180de210441e90cb24df1eb40098254a4db025c250884ca2e742448b9526b87fa10f2886d10d08e949a63cf883aa4cf180433e5265808e112c2179263a30a020a930d25f1f8a115c7db525f889611447dd525d8b6613d42c1525b8d2e123a904c0a3241207b292cc1d5030e059292bc3d3038a44da92ac1cf06960542929c4f50b52160a928c16502da14940ce51f587fa14d48fa524f81e2013405151ff8d0e47fa3f4c7e904a9491e2948169248e4142926c0b90371492e0228084a35318248d4524985b20c5a923c35706c2491620484070e25438604a82cb21c1490e255843ea48307dc8a587e104a548fe18f833e888b12dc222523d8932213291dc52920a148e603a81db01cd48de0208455246b43f4041523383ba0592372c2db062e1a3c372875ea4631a24341522fa44a0f3a916d0cb22fd1bc602091f08dd71bc4375875ea45703ac913c04101010a2616587c7222a489c00b8288a4531d542b6522783960682912c327075d488e1e380e6a3170b640ef918aa4431a3c3af521f83be41a290ec6cb0d92486e3008682a433175c267521787de10b290ac6b901cd484e08e816ca35f076c03a91aea42318a421f520f82ce00e421e520d83da482e05292098f3e1f4a903d18d083d481625d91daa4070da41b28712a0d30b9c8345201896e14d422151ff8bf61a0a8fec7b70f4147ee3428682a3f3455c26751f78c4a46628fac4b7087947ce3db8130a33b03e4024919ca3e343f4040519d853e46728f7c335101a209c1ea51ed8bae07b28f5c15320ea1dfa8f4c6ed0dd21d7a8f3c4590bae45348f2c79723c71f5c0f651e18eaa15a2899c1ed2266054a8efc0370491477609b822b0079437642690dca3b70b9c365514182a645040d251d982621ee63dc877ea3af1a0c2fd86090491475607a829f1159474e1038248a3a31e5404251cf897216ea8e6c7190e2a0e7a8e5c87b101547261f7842ea38f076c8e2c11d02c9470e02480a2a3831a243af51bf8c4a107a43ec86f10f946f600391bb8f2a02028dcc1c1008644da8dbc68b05711fb604a829d03f21fb28dad0d70101467614387f30f4a028a8c9c82d07ad463620184010e2545be0e6884ca2cf0b9c1e75165902a202a8b0c2c322b703bc02582a321e145568798166a2a31e7c0535149867a451e0318140a1fb1e4c87bc79f014943d63cf80a2a1e71cec1b64373a226094a1b5c36b0e160dca044c06b01111fb616087eca1e3024487850e98122464a872c09122c143660379150a0e701bc874483189de20c2470c07920e5237624e90fc91b7070c87248d981ee45ba468c49921b1232616290f2918f0b3c8b348c5893e43d2461c1c3233922fe03c918c9177070c8ad48b18386451a457c49722c922b60489148914f0b2487b408580d60212040c06b0101021e0358086810701ac04141a181260682129c06f04a50a1e04a8286834b024c0d2443180e210c2217c071085d028e04880a288cb025c232442d80e210b221ac071086910ce038843284b301bc12c425780de095a0abc06d02ad054e036815282ab01b40aa415180da0542231c09708c5029604880a4815302440544289812a0a2244dc8d111852246468889a90db2344436484791a2211a40cc8d11031222e46888908ff323743fc477d91921df2439c8c910e51f7e46487de8f6f23243db484d91b245523bcc8d90ef120be46c884c905b20bc4164813905e204a3ffc82f0ffd2226445888890f3222c43c486f911621ba425c88b1095228645d88a6913b22ec44e484991762122449c8bb112521ee470887a912f2384450482391c2225a279c82309e5221e41188b0910b208c44348619046218241bc823106d220e44288ae90cf22b44334863915a218a43fc8ad110521d645688748faf22b43eb486591b621923c2c8db0f091dee46d877a9067236c41947dd91b61f7237ec8c70df921f646286fc90f722fc37e458f90f6163a433c87f0b1d219643e858e89e7219c279486390ca13ca3c2c86309e500763c2801c8f031e0400e477f8efe00723bec77d00391dee3bd801c8ef31de400e513781e601ac89b51b380d6070407a817d008644da8bfc06f22fd463e0e0918ea12702748495089813a4222828c07920a1415e083905686871c641a1426780ee099a14cc09d053110fe03c843e82cb01d40b2416b80ea05aa0b6c07502d9023e039808e82d301d40b4416780ea059a313c7170c4d0d0638c8340868b1c641a2433f8e320cfa3abc7150ead110603c8440888701e4221443d80f210f289ec187227941be38c906ea0db1014836503780ee40da8d8c4850ebd46be173911a8fdb1fb414351ad8d261d7a8d5c11d028144de89b8080a31f024c8c740898bae116404451a98c0e00f28d3c7770ebd469640887fd9176)) (q (ReplayFast.packedGroup 6 0x113c762941382ee3c8a49fd42512c201d4039802b003e2414a098399072624fc7448d2502e60504718542592c20e74a0b8ffca803452c3c8825110992586486942500f201d41ce94170a762584a0e845912b125864b0844d2801509e39a837d27e547be18d91eea4cb0fbc932541f80f201dc039844d08b2352aa0cd1cb06692436a0c839d12194ade95b92dea7e301e40398db70c623682819c0db00f201d47669025069618c48069167206524369f8941f2832037c066807900ee01d4039827b04ee195c32e84e5284a36bc7668f95204a3d6c7958fcb02ee24fc16188ed121a10a446d5425a84a241aa0ac0df01b601e403a85bf282a16f2777ce911a7605dc7774efb80ee01d40398d511d3605dc77d4969a84e25a44c9855512c125a62a5854f12d1509e48589050a8e2422a12c9710aaa2562a11c0df019a194c272542190661052a0fc3992831507603c807500e636d468185071b4550669f88073282e36049f894172831506e39286a32109506603a80790a763ff47f68eb308a2141c4b0541781be036c03c80750b7e16f4399941589ea14faa09c075281e504c0bd81831d01504ea07807528233ac40bb8f0aa81f38a403a8073281b35fc0bc8cf6a813384ca048cdd00ea01cca05c17119ed502603a8e131c5301cc68c4e139c5205dc0be8e129c5338a40b98e80a80f09643e08156a62f4c5c0d2540582ee3c329bec0df019a4df2a01d1e909c9363e03a80731a060d2c6c7540180f23fb29ffc3b721424ff61ea93fb905a23aa9fcc1ad036d4fc63aa93f0927f25a448281e7127d4fde0bb817d1c314fd603c807500e63ab46bc81771e0d4ad695a833ea7e701dc03a831f06e14fc6017801f0cba196c20f80df019a139403c80731fd235f47ef844b12b14fbe03a80731d5e35f40bb8f08a7db196c20f538181be03349c053eb8f2e20fc227842d0012020a9f4d0d702a94f9e1618840a7cb0b0c86c53e3864e0eaa9f0c1d527bf14a40c58166a7bb07dc9edc2d104a9474626791d110b54f6602a80ff011d214624a8463082a20d442853d7897210fa9eacef7089e3be29e9c0d301a21b329e8c3ef08fa36529e7c2c701de1eb29e6c57903494f2e04a80931abe0e9468853c980da07443d853c789ee4f162068712a787033406583ff00ca00f292ec46724b945060e4811702e24502443c0970cc607fc86c8255114e1fac17988870d694f069468746a77f0dfc1f353bd912e202a9ddc4df0bd14ee63b893b789ba17aa9dac07500e606529d9c07502ce00c407353b18e761c4a9d7c7750ebd4eb639a93ab870e1d5a9d4c5f10c210dee1bd90a8a74f1bdc3a153a58cca43243b153a388de123a958d2b1066d4e863ad846909194afe34e85f1257e19929cfc69d265a17c444688970cc94e7634d85f50cc94e6e34b80b905714e661db83d6a437027c04e921aa72f0f9417486d4a72b3f946c1844b1fdd4e4e6a28f6f08963dc29c8cf631ee6198c7bd538f911622da9c6c5f10c264ade95b8894a7170c5419a53898132027434a824305754e1e04f809b0b0d4e161fa90dea707053475953818dbe13929bfc48f26fb1ba4272537b8aba4d5a9bcd03d0ec94dce04f809d23fe026401a80210d124dca9bbc68d0ebd4dd634c8764a6cf1a3c9b35373883e123a9b8c72320994dbe309936d912620429b5c0d901aa027c04d935d0b7e161a9b4c21d20994d9e04f809909ba123284cc72f21314d9631d8712a6c70e749ab53618be2184a84bd09711c94d7e272848ca6bb027c04d8820a6b71c643af53598132026c0da53578e661d5a9aac89b11c94d4e39985610ede1d5a9a8c20f04221c4a9a7c71304220eba9a6c09505821ec29a5c06f03ee1de29a4c4a107ea18c421a5347822e43aa968d2d108e94d1604b849f10994d0e16781d30f594d0607780f91979088e0fb8222a67f198414c533d8e4a1d9299dcfe108aa3fda99cc4b908854cde02c808ea66b237c46553338c324cc682587428a6713dc29984090e254c7e03a931ea65f13d494a532d8be2185a995d30d01ce026c1d75329a4f6199a993c6d5264b1e2c4695323a51a40ea990c6930cbd498e931842ca63f01e429d4e4585860b1c722531d8af2118a98dc2d9079d4c663318464a62f1f3498ac7a3014906860e4811703414c4e07886d11007012c4015311a36a054a987c05102614c3604e82df01cd4c2e83f93098d1219fa983c0f501011ed622b80830f6a04c2982c77b0f254c0e04087930f3e22b2980c043010143ae03690eaa5ff019c01e52fd8c061ce438952fb81a6034436452f98d26189a143c2c103f20a7414348038546028c40182f885fb1b4417e52f783aa04940b652f58a424bce25b8442a58312c49604e1d9c3638742908e16a1db070c8768154a5e31cd41be8756a5df199c976c3b105060ea2975c3c325d30c9c1d452e78b3e1ab43b152e5817206f2970d2e107d54b8e2639084a5c3462c2f552df8bde184a96ec63725b7208c44652d98ac6179a96bc13b06814b5611a833ea5a71dbc3af52d189ea1612967c69d0ec94b361c783b107cd4b2e4508668a5930b7c1e752c78e2a1dac91052c58d0a1d7a961c4bb0d954b06202843ea57f184495ec88b11494aee37c8616a57322ac3ff9034a56f204c19a52b58e1e189a929c46f24a54ace466911ea5631be430852af8642) (q (ReplayFast.packedGroup 6 0x24342648e1f28721762444c0932201176626484c128a2112c2288eb70e8e233446a88d7111e2034444882d0bb2163413b94531eb64e043778f391d96311c8f44ecb81e601dc03a8069008a3b2c7c08f991d363bec23b82c7038602047c8926d0f213b2e1138ebd1da611dc25286311d964f741fa8463109e1f8a113c1f7058601140798177116202041a487910f260cdc87187dd044e50d412a4f3980ee01d47b48fbb1f9e3a9c79c8477094a0b447e4809711b53d6e079807700ea3b347ca8f5b02ee070c02281f7010244dc3c883d121c640cc1ea9455859e45a2a29c0f301be033403b807509ca3b347ca8f5b02ee070c02281f7010244dc3c883d121c640cca1bc27b1f9540ce03b8f9500ea3b3416188b104aa0d1c8194eb7a8a2114426484c1121a037c06680771d6e13947ca82771eb601140fb827b1f9603d41619021122602049208397070a1e4481990e304a9408603a8ecd02ee3caa75bd45108a2112c260890d005e007c32a89b71d6e50dc80d938120413ade22880770c62316c7ca937d1d6d5146486944b0982037c0668079204a139403c9025288b328c8f45425921a50e2710c80d0671387e26484c1121a037c06680791c42399c27293811cda512c70f80791cce1bbc72680f5131a011403b80791c820b4403a8e171cce01a43a388d5111217640bb81c322961e443c9926d0f3e39940528e7788f6370270fc0791c3d388626484c11c4138e613b8e389cb701dc72182c301ea07dc03a8e1901b638bc9fb81c31162452c8b483470f22396c871916704aa18c473b4e4984f63942710c45108962ffc9f38e731cbe01dc72180751c322434017801f0ada159420f8f1102de1404717860d1c7203cc0e18045229607dc3c8879321ce1f7413d815511760894728834b022e0a7472d8e21074a39225ffc02f003e1c5c20f8bfea7cf037c06694029dab070c76a53b580824352980c90d289513264868075099205bc2aa856d282146fe75581771e091326260890d01be033403c807700ea01cc264819b1226154c7f58eb11eee3fdc785844b038613940798fe10e8e1b7c377847711963ffc7d98ff3207a1294168863107ea45a49f39121086913262649141921a1592814c07900ee01d4034844b008e3dc47568f0705a203cc0e180810f221e4c936879f1fce11ec0528df09dc73fa46efc44b1fbd1326260807700ea00bc00f85010992112c6ef8c851ff23dd47578f091fbe148c28d80f30386107c788861d1e821c4c8a5879121ce22ec0aa811706963b7c1d18fd69bbf112c06f80cd09ca4df46ef8ee29e2300bc00f91be9dc7037c06684e508961404017801f286e037c06684e500ee01d40348f6f1d563c149c086ef01e6070c7f28fad0102129416886310f2a1eb476bd3e7002a10d26efc041008a377c63f8eb78dda1d7a6efc02f003e107c24186251bbd132603c8fe901be03342728079190247a2260c90d00f201dc03a8073005e007c2649141098232046bc8f711d5a3fb422c942b1fd615b42b2841f02de1404291851b1e0e187431281c30e263cfc8a5879121ce22ec0aa811706963b741d18fd49cfb3e7c14f8fae9c3f09dc71b44c1a88a1304486856508b2037c06d8e1e9cb31bec37b85129c3f16fc81444c1a88a116448684c11c3e50e4a124e4782ee3c5270fc4c102de511422c9141121a01e403a8e1f02e615b47624e1fa2825114260845902de243403c856d1cd1387603c80751d0a05cc71644c18a02511422a914109821324263807900ea00bc00f8ee3120e387420f8e1e9c3b3874280845500f201d470fd42f1d72010c0878e1f1e29387622c850100f201dc03a93b51c3a3a5c77b8e410086043c70fd1b511753876312861d0e2e01e403a8e1f1c3a3a147638e8d0a46146c8a587130f221e643e387831c8e3adc1d1918f1cf9391e03c8075119209ec7514e1f8e2e140476b80791c3e1e448a593011c6d387e03c806921ce054c0aa8011021e045c1a5884d1c3e396416483a51c8d3b5e03c81cf0392070c7888ed71e4a148c28d83a30e25513e38e8762a89b11bc33e4ee3a88a115422c9141098213247718906a1db0d2c16790ec9dc7140403c802f003e064480a8f23083e01d403c8ec5038601dc7c586251eaa452c3c890e71176055400881170696236c771900705920e947d4544b8aa62632a24c5010ac9511e2c085bca88b01e48a080730baa347aa21c697017212428a0c4c72282261aa20c65f04f609dc3148d671a6a50f60fb93e4a87306442b64d8f81ba036c1a383cf1b1d4506223844f0982243403994391aee3664039844700ea113c67d844d1b2e15b42b2816f0322140468e942f0386043c0a987bd109e50f42b791411a1616046c9943f87ea118aa1ec0df01b616f2a1dc1c9268d50e6017801f286f196420f54358bde1842a18c34b10114fb610e8618a3fb02948fe8130927f01cc0488097198611f46bd490d921a24fc3aa895900f201cc017801f286235e49f6942aa86301cc017801f089e111ca185433a85635e2a18d3ed1aed50be03c942f089e115472e542f80f201cc671844719c1502603a8073281150b632e8996828b05240a290dea857113c22a8fdaa8531e4441c842ca82f49a40524623805e007c311841e92c31a543af493f92c2243449f9417205301e40398db5089e40a2a12c07900ea) (ReplayFast.packedGroup 6 0x368c06e8069005a11e434b8689090a36ac14c8ccd093a358402682b3853e43920abc6f10402046403b807500e601a46ff82b31b6236046a98d03088e125c0c887551b32188c13b85691d6e34f4280877503ee363c69381c301f609ec6b882c304a61f9c88990750f5a00440ab42b3823208043788dff00e617743058447056606445e485d91aed0ace039802f003e221c1598e6b1aed221e03b8073005e007c7358d488ce7188c75b42b380ea01cc75b862319f634740e180fb0eaa125c03982b31ab20254349868f28810ace06e8073005a0acc14c86850d0e19cca2080971b250ace34a8691056651040488cc48c17080408c86f11bfe01cc3058d7c8c3706b49f1460b80ea01cc67f8d2303861d540c88bd30bba00ac00f81410ad21d7c19d85a90a46146c389861b00ee01cc6a780df01ba00bc01686970d121a3c23a860b05321b246d386291abe36cc13d849d0592221c6b64e4783223ada6ffc6f100e601e46bc8755131a37fc378807300f2368c08c80771a9601d467e85451c8e0d341a58e75a66a1d02723c07300f235e40c880dd01b600ac00f8e471b0e05041bc838b079d391e03980791af20ec40c880df01b601dc03a802b003e1704291814106760dd449d4dff80e61bc403c81191af206441008da30eaa16a42b446f18402046426486f108961154208807900ea37fc2ed8fed1d8e3c940c88177120d37fe03c80750056007c7718ec303220504790833d01e605dc0e18cd31ea51bc61008119099201e4017801f0de2176c2ee8dff0322391c20f86230e2e1d7a734c0f300f201d42278ead03863c446698f3e9bff080426481190de217742ed8079005e007c6ff8e6b1c8f50ac7ef4dff8232080426486f10bb617746ff8e4701e601e403a802b003e050438c833d0ebe188c739844f1d7239a47a44e7381e601d475d8f4b1cd3070c6694dff80f200bc00f8e631cd2107c0c88dfe9cd33c242278f069cc73c542278f188de301e4017801f0de2398c78e8e691cd737fc20f4e6983223c32731c5e11cc537fe3498eb68de3391c03c80750056007c07986f11fda3b1c0c881c302820cf46698f568de3391c2278e690bc21bc26fbc27b1f791bc606e802b003e00b43788c9b1fc606440a0875f067a121434b86891e9a37fc480829904f60a8c1508f9c8de303cc017801f083e1a4c2418eb703221bc46fb4e6981e601d480e8ecf03863c446698f5c9c8f01e403a802f003e391c20f87170d261d7c2f085dd1cc605dc763844f1d9d398e796844f1e49391e03c80751cc6113c7238eb89cc7398c75d81771e31398e2ed8ebf02ee3c72730c0f90289396e87690bc9c5f19642724ceb80f201dc7c5941f1f11337e7aa84591ea5046608c807900e6338c66f8e6701ee50bc03a8e17099238b40e181771e22334c71b4cdf80e601e408c8ce31cd608042ed8e6908ae26d472e4201899225c208cc119089613241008cdf17fe4f9a66fc44f00ea386472b8cdf121605dc7174cdf9c720e5c13d8e5b1ca1080608c844b08a2113c1004cd3a3ca452a4dac48303792356328841e84032ffc1008e791cea398c2f085d884032ffc1008e5f1ce615ae31183f98bba1d7a100cbff0bbe176c2ec8e60823301cc6758119040224342ae8ce9089a112467383f919c10806264807319d6046410088d511ea05bc280807719b201d46688bb919ba01a4017801f0c5e15ac673942f092e1134674841f0a36148c66a861d0e26070c07d90ed268e337c1d18cd291ab01d4039855f032915ae0b7850100e6391466a420180e60804226844919ce33841fc890b0ab226b21fcc0731772177c2ec420180e62ee467488d500e615b4674411980e633ac7698119121a25a42b58ce8823301cc03b8cd900ea334466e8cd503863ce467485db19ce50bc24b844701f61d5408c842b0a1a1444100862f07f218ce0488097197211f4672462f80e601dc66c82c30c2b09ec66d420180e633a466e875500ee33640fb82030402335c44688cb0c4a18543a089b487f3070c86c42018406080443d411980e601dc66c807519a201a4479899907ee2074167834b0f5a443c41e80190232046c21a86330c5e3da21fbc63105a21eb441e843500320fe41fb910f069a0d247b4c7411eb721ec4654f3982f2141c4844ed380e633ac03a8bb9032a450446ac5db0bba339ca1785d98c461d7a264c0730b861304264890d11aa1764674856d19aa15940b7807319ce170c2808e4580ea01cc66881c301be0334272807719b201e467180690dde4e0466d8ced1c8a03e42528631107e10d400a801921d520fe41f883d20ea1eb400881528bb323542e1890d099201e403985d91af250e46d048d58b864c022ecc90d289613242ec88d51da624342b680730056452469d4efb84ee34e2769c8d5121a1324039856d1afd235626084c901be033403b80731da635f46a284e5270223546c14ed383221764264807304ee34ea70fc70d0e0e14fa2ecc0df019a13242ec84e5121a1bbc70f9439042a01dc03982809d970a8c8724eb78056007c9ad81409c3f037c06684c90bb213949c0890d289601dc0398db71aa22356318865512f5212e3a3845f109623522ecc4c1121a01cc2ec944b1b5d176603984c1284a35f20a2c2c300d244ec3d893e50ef6432c319862f0232046c129887b028a232c3a089128993)))) (q (q (ReplayFast.packedGroup 6 0x1cc48b88450232164498f875112de26542818dfc932b01e403a80731ae125be2c8931f00f201d40398d6f1b42340425181d10a1e23cc03980771aa201d468080791b4201a49c08db727e234944ca80f928460fdc4cc4751908a04642c8807900ea01cc4b78d6f1b42340425181d10a1e1d443ad85e68ea34c7c0398bd523d2265c47980771aa201d468080791b4201a43af8dfb0ea2252c692899905ea0f4c735c3f7217925be08c88450b224c7c03c807500e625bc6b48cfd0a0a179c06e80db00f201cc3a887751332252c68f855907a639ac484496f8b224c7c281896e924712fc378848104ee120c15e89230ebe1d443ba8999129640e4992911e9bfb037c06684e513261b3c2a9942d133137ee3ba85e69bcb17346914d7199fa347c28285cd1325211608c8591263e01e403a807304f6211448bcd7919ee35fc0cd8f391a3121162c8931f00f201d403985df1fd6182e756850502f6066c48445df8b224c7c03a807308a23ac4287819b28222422159c079122e0acc228844f1fed0ace7f584591fd1080665084551929055e2c8931f00ea01cc6928daf1a02173c2878992823308040ab860b0232113c22882b30bbe09ec7fb45df889611442ec85df1ae209ec7f042b38402055c30582b3023113268f280808567112c22885d90bbe0acc26445d98de23262159c4510896037403b807500d200b43af84811d7a3e0492f847901ea0b0c78d901903861a5c3448485093a0a646fe82b31f491326228844b089e32c42ec901a823308040ab860b0bbe04642f542278592440a08cc60b02ae01d403c81191d8a3c8c0bb80f30992089c80a8047010201d403c8ec51e46070c0bb80f323c9089e0ab807500f20464762860b1e4601dc7c58feb097e104413b845b1eaa2114447880d04f6089c7e24119840204640ab860b0bbe01e403a807308ae37947ed819b0ce5379630584570402055c2ef84c900f2379478a8dfb04f649826fdc07900ea3ae40e1817701e6325403b8f7d11620d1c1a590011da20f440f8875f0faa12143ca92271bf53b4603c80771efa0b0c64a80dd01b601a40169167202e1d7c23c86970d12121480882991bf612847d182b380820aca6f2c20102ae182c2ef86f11ae312043af495581ea01e403b8f331bca01144a9c2a32605177e03c89531ae2255476885df04f63f1a768c07904f63f0c22c8fc49ae3113c2288d710bbe50dc7fb4d719ffa09ec7e6495380ee01d403480f512a6113c22584511ae23b4c7fe901f20623b4413b8f5f1e5e120c02281c31a5a381a769c77501ba036c03a85df1e563b34458834706960f3c8064d719f2e177c7ca495380f201dc4aa89531f1a177c67549559fd63fb422c85df1fd1254e4a982c31ae203d403c895504ee3d524aac17b08b225546c7c1cf22d125563b6877501ba036c03c8955079e246c1c2891292a70b0c6b880f50eda1dd406e80db00f2254c6c78f2302f61164920834706960f3c4aa4d8f83ee0b0c07a88b11bfe236c47f911f207e42826b8c07900ea3b1476384590bbe3b0a4a9c2c301ea1db43b88775018a35c47698d8f12a53b4e3ba80dd01b601e47698f2302f645a49208955068e0f3a769c07900ea3a126c7c2c301ea1dd406e80db00f201d41e98955079e0d1c458924103063b124aad0050bbe40224a9c95312aa447c38e86a7207e1d8a6b8c76d0ee21dd403c84590936130c4a989bd1e460f4c40e460b82ae080403c807500e6182c48b8d8f1b4233ac6cf8cfd04ee34dc0fb85eb0eea1dc43b6827b1a3e35a40bc80fb1ae23b4c1e98dff0986254a769c07300f2037406d8e6b9b0e0e141e74d8f922e01cc6c78daf092e09dc69d85eb00ee01cc6a881f700ea340406e80db00d21dd43b8876d04f634946b781c301f60b0c6ff8d8d079e0d1c12991130f5a23fc47e86d1217937fe16181c300d20d2c1e9825311de431a6c7c91700e6037406d807700ea11346a78cff0a0e17ac3ba876d04f6348c6b681791ae2363c4aa83d3070a0f3c6c54d8f81f201a438e911f119640f43b18767094a0f4c47790ec9ae3240c48983d312374cd488f491780f201cc6bc8d7f089a35f2305c15700ea01cc305819b281e241a480c6910ebd182e10081570c1601d4039891b04ee363c4808d011a4a34ec6cb81c300a609ec6b780f9122e416a696c2c303ee0a8c87280a308521e848898254922f01dc0398d51058601e46d080dd00d200b423c86970d1212146d48299199612746b849018402055c305891b1b1e09dc2ef80dd00f201d4039802d1bfe33f468f817904f635a43af86970d12121414c8cc71a5a24041c889169bff01d4039844919f634740e1827b1ace03e482d807300ee35241618d3501ba01a401684790d2e1a242428d930532331424e8d2d009643926c7c07900e62f545e78449179935c669690e49a8301dc03982c30582350248dc6f1090208040ab905b0c15245e48b839d070a24ac48d87231ac3442c84d4d3d805e007c20f4d2d853e0a8c6964887932e252c17889228de300bc00f8717083d182e03c80731b6a36046d1931f283a11342248db11b3209dc2f3875b0eea1dc413d894b132e35c424182f1057a248a0abc201023201cc37881570bb617846c08d2700e6182c13d8d708c1701d40398d03038603e40c8807317ae19cc6cc875f00e601dc6a982c300f2) (ReplayFast.packedGroup 6 0x1dc03980690c5e074428786331dc63dbc36c84e527021bbc9ca8fad0c6203d476b89168db301dc7b7850f03a2128c2a2806909ba241c782855f0ac603cc4cb88f312de26641fb8747264a1b62319c11902ae0acc225844f0c5e01dc48381911c7e18cc2af827b12de392a22fc45f1cbd18ce5ff93e71cbd18be03a8eab1c2a0644483445f889e112c15980751d763f7c015801f0b86050419e8f1902ee39ca1a6c2c30c6223e486c42b38566055c1a6845e8c2b01d403981c703a233ba305c07700e6353c07d8d148bb30744696445f823217640ab82b30c2a18bc25184110a8a01cc3aa87c319ce18cc22f848309ba212465c8cd511a603b43a389bd0c163c4466b47c382ae0acc3aa81190bb2185449d850f03a2128c2a2807704f61f0c4a2848308fa390c7288e6f012e0fd449f494580ee01a46e28dbd1b7e11dc6e18dbb012e05dc48b47c3894624ec0e8827b0a1e01dc034809101d61f0c23b827712f638ec7138e35128a05dc8a5940127d125ee0758041012201dc034897b02ee245c0408e3322a21e4a4bdc07700d238946968e22928b01a47138e4f1c6a05dc462918522951f0e3e18e50927701d470c84831b72382c0e3893b04f6384249dc07500e63344075804100ee383c0348d2d04ee3832317c6150bb21bc408c80750c5e143c9f38e188c5f185408c85d909460acc37881570a8a01dc03a862f0eaa4f9c70c8e4303a224ec6e2847d1cde0fd413d8e51012e24fe16180f500d2245c3d6816f00fa20f40a28435002e093c887493b8de24f9c3e18e4887c30f843af47c381d6010403b8e4300d234b471c462f80e6128c03a8ce719a218cc23b848303a2339465c80df019a1394039807719b201a49c086ef19da336c9a4883d279d185608c85d909460acc039844f1a7a18542e78cd48c2b01cc319862519ae18bc03a8cd103a201a43e1878701fa18523c3c78709a51f0e265860b80e601dc66c81f70c5e01d466881d121b21b3c06f80dd00e618a435186cb19d917661598157023201e42ec860b1cce1f0c2e78e2c8f8701e40398ce3108a1d5403a8e1703a2126407b80771c8201a43e187ad0f66444c430893b09a61b3c32f862904ee09540fb8e369277189471b88db1c5924ce46d8e36924707dc129484580ee01e472082c304f639323e1c0790122025c6e0847d1cc91d4635186348ce701e403a870d0e0e150a305c15705660d360c886730ea626340ab82b3005e007c1a681910ce61dc43ba802b0282107c38e87431196261c4a2903d0ca20de44bd893b0bbf1a8c1db933c8bb30acc0ab81190bb217842ef81910ce5177e03c8e2d00e601e467180751c2e05dc07981d10b86120c6e080412419176603c82b302ae046403a8477069a385c73281d1093e01e41a684831b821d54039807919c6024403a8e1700ee390406f80cd09ca01a42b6856502de140448b86ef1c990d360c894390ea619ca159c2b3005e007c20f8157069a037c0668e2e869b120437883498bc21d7a159c073023201dc03a80690692128c1598d7d1d5e3dd40e8850f1e223d049f78f09008a03cc04087911072439c0aa88bb00220064a008434856704641a484a3003e01cc0ab859100f201dc03a802b089e33746a28cf7127e3c440e8850f1a3203ec2e7834d0bd21d3c2ec81410ad20acc19f45d98a8a01a40b7855f21da39ac4cc434d80e6346403a8cf70a1e074449f80771a8a128c2a2806913260d34339816f0ac243b473589ac869b01cc03a8cf700ee35142a280690e9e15b44d6816f07ee396a1a4c11900f23fa478385cf00e601e46bc93f51cd23c1a159c7110e16150a0abc1190b224c7c03b807500e621141a482b3069a176425185df1ade36bc6808d5101fa0b0c28788f304ee4f2469d90cb03ee094c1a3834b1b1a055c4ca85e28bbf17642c8931f00e6113428185e51bca264a2ecc07900e6164498f80751b3e368467e85cb0a0a17944c9434d8566164498f807900ea0d342ec84591d8605ec2828909073a26642f285531325176603c8ceb0b2201d48128fc51d8a1264161827719be179479185cf11ea236a1a6c591263e01dc03a8451089e3e547668fcb204225ba1a4c845023201d403487510bbe182c1a4844b08a20d342ec8ea71d7a03d413b8e911d12011424181c71a5a37322ecc119069221143a885df0c16112c228834d0a1e114422585d90b224c7c8f489971246497c4b781771e350d362ec8591263e01dc03a8e9b1f02143c1a64349823221143a885df0c16164498f807900ee01d41a48f8b1d2e315422b85051efa0d368f4834c8693046442287510bbe01e403a806906923b14751845701ea0b0c75c82771d1a3a1423b80450306071c7608081268a1e421a4c119108a1d442ef860b0b224c7c03c834924c23f1463884810a0a1d7c376834d9246265a1a4c75100f20d240bd941286930b0c3a880f5023207442ef860b0b224c7c3e19169068e0d341a48d710a0a24241ce8391133242c44994d7180f2401c2f3899581ba036c3ba83ce8c17164498f80df019a01e4272860b288a164498f860b01be0334272844b0bb247a24b7c4a300d2074428788f3122f03d4161884d21d61e4400280808c1725a46fe85470a9a0e744d645df8ea201e408c860b0bbe3faa305c0790232164498f807500e6114430547518232164498f807900ea)) (q (ReplayFast.packedGroup 6 0x55e2a3854d121a26b20a2c50100f201cc4b485671b41046603c80730232055c22d81450566221c4a288fb19c5251603a80730eaa23ec6688cd50a1e39140b7856c910f037c0a280cd0566139422d8073179247a2159c45b056601e403988871af235dc2238d7c910f0acc22d8887028a23ec0ab493380f201cc47ccd1d1a46111c68f46e9888e353a319cd67088e35b20a2c45b0566055c08c807900e61ba40a286331a3e01cc68e807311f209ec68b48f991f21d542f08933127f1d7c47bc2c300e601d4677861509461644034848511ee11e49a086291a42210446248f9888e01cc6914633828a116c71441458dd2116c1598157023201e40398145179235e46bb844707de35f431988f907ee330a47cc7a701da0134052463380e601e46bc807519ee143c25180df01ba210c21a86290c6223e46c141458dd2116c1598157023201e40398933028a338c03c80731b2218cc663804d01da071c2c8893f0bc209c43af493f8bd224ee3ad84908c6701cc03c807519fa16441fb85e91b3e1dd424c80fb04ee09ec69b8d6903ee0b0c6ff8d87132a0d1c12987e30f9206cc0d08d0c87ef17848d8427181ba01e40398069005a1a5c3448479053236746ad849f0592439414f82a11ad209c469b41458232164422d83f70eb617a40398633090a051465c463382ae0644319850123c118ce08c85910566116c1fb875b0bd201cc3198485028a3312319c1570322116c08c86e90eaa00ac00f8141067616441fb875b0bd2128c0e3854501ba033401683ef09ba1a5c3498689090a18cc14c83a911e2247c1ed8316923f01cc034891f0f664d040768cc0923f0b0c48f48f18946164442184350c5223da1fbc11902ae0acc22d89330ebe1784463850f07ed231e03a807319f619ce2238cfe87ef0fdc08c85910ce60acc22d815712661ba43af85e1110e00ac0c8801f02820cf431387710eea1d4c25181c70a8a03740668073092223c42449443062e231c6ca93d11a7235b40fb80531cc1231e22380fb28810fde159845b02ae24cc08c86e90ebe178444387710eea1d4c25181c713320fdc248488780e650bc67343f7929623cc2a280dd019a01cc0348191121207941fb9443036642f418b8887118e341a499c0730056007c38c8bb903220502481d3250da505160ab875501da02440ab82b308b61ba408c81c7108a128c2a28073120633840c8827704f634d46b381f700964f942128144920704640ab82b308b61ba413b844701da02440e388450a1e128c2c880dd00e600b413d8903178e35b469785e103ee1d7c47b86970d1218a414c90d9123f0b246ab490387de111c07680910946071c2c880df01ba01cc03482c30f66210c21a86290c6223dc15e891f054634e469f88f98dbe1b2a47bc75b0eba17a48f49320908b01d4039806919f632ec02680ed04ee09ec6788d2d19e91ba622d82b302ae046403c807700ea01cc6a58d4519e6352425181d1088e353c2f08d1508bf01cc03b8bc301ba01a4016875f04ee09ec34b8689090a34ac6a18299197e014c07c8d411d95116e0ab807900ee01d422f845b08aa1ba47b88e411d2e3e2462a81912452178477b81770ebe09dc13d848512aa3d9a374c45b008e117c0ab81190dd223dc42285c30bc223e40e3890300ea01e4756890b81e62122481c0f30bc2170c03c80751c8e212470b48f980f230b43af484588be055c42288f900f238b447dc191245123e622f80791e0d211647b86e908b6011c22f8157023201e442293f5270240a47f74845838e03cc03c807500d223e470b8177108a4e0473684a701021e449a2884d1cca024473b48f9832250e43a98eb691ef116c22a845f02ae04642c8807900ea3fa47338ec3032207443aa827b1f8615b416180f500ea01e476180dd01b63c842f4817711621dd48b48347079e4012424c17709911ba622d845508be046442488f70dd207fc0fb80dd00f200b413b86970d120a6479b48f780f201d470b8e6708f221147328e2d012e127c13b89329093116c023845508be0acc08c80dd00f201d4034802d1dc63ab423c81d11fce4fd478386970d12025c24f80f305323e7c16490d48dd3055c3aa819108b6011c22f85450232037403c8075005a09dc13d88490dd211e434b86930d12121414c865f0c6618a447b8ea31dfe3e6c7e081d101e60b2424f90d891ef01e403a80f5058609543f190e321961e7c3c8808111ee3a340538dc891ef4f240bb849f1e3d21263ad85910f8717a42b6463391fe23dc3a388cd0d12228c93e88fa88b7117c1598157023201e47ed8e5d08b618cc78a80791fb61d548098e5d032201d475c85450b2205dc48985e90eea1dc413d890312223edc36cc6d107a642f2319c0792026064403a8eb91cc6173c0bb890a88b70acc22f807900ea3ae40ab8f1502ee12fc7ed8e5d0322151422d87551092244c317c8d30e8d117e1598075089618bc8df86330c5e05bc227844b0566117c317844b056601d436c8e1502ee38aa36cc1570c661784317807f00fa05bc22582b302321b6475b815708960acc31781770eaa01dc77a81190a1e0744251854508f23c5c04b83f504f624fc77e46d980ee01d40348e951d06071c75b84851b8e09dc13d8e8b1a5a3a82319c62f02de112c1598157245201d48df462f889e112c08c84a30566055c06f80cd00f2) (q (ReplayFast.packedGroup 6 0x7b2670c2850fe64d3266cc1c3021e01cc0348945012a024c6ac83a51a1532ee49983d3084a0b0c07c8755038605bc087807300d2362c65d894503da170c4a94cbb80e64f2a4a9c10f289243aa1aac07317a6037c06e80db094a128c6d98db12586459c31f863b06aa16fc28d8712928b1f543e887bf109a1ba62138152884b01dc03986e91a9107ee4768cd502de051408c844b128a07ec212848312a609ec77e495380ee120c77a8c2b021e037c06691090f22439c6688f1d0bb6500a212c1fb0232010c66a816f00ee10946e8827701d63b9c13d89531de1109666a827b03f6251466a81450232336421280eb01ea374a212c47702de32ec021810f00d2374c21282771dd132ee021810f22121e4465d8dd704ee025c1fa934b1b9d32ee8848cbb0f2533660fd8145089604640218cd502de043c0348dd501d6109413b8eea83f725140a2844b023205bc4768cd500d207ec6708cd901e6010c8da810f19a222ec486944899b3070c079804302de043c2e185db19b248346728cd104f637ba66cc0f3090646d46688df683f703cc4a2814508960464021816f11da043c66a807719b2176c2af856303f6339466884831f05339607991b483f723b42ed85c303860464087814500ee07ec7c187bb19a107ee47685db0b86070c2a28119021e051403b806908ee338c788920d1bce37a46ee849d07ea143c66889990f7a1f143a3884f0ef6210c466846303fa07ec46285770e3e2302671c091012e379a5ffc2c7109925160a2811911da33540b7894519b22ffa670c1c301e6043c88482c30f221e5487390e3117610ac213926e99b31d540798043021e02043c890e7289222ea212c09108492ffe225844f0086043c03c807700d2398c77c8bff1bb2024407582771dda10960fb84252296108c9824bff97fe09dc7764bff80ee3be4021806903ee11f413d8f271e02025c1fa9305221110960fb809101d6452c3c890e721c64d2c0a98425018609524a2c5c3089e251413d804312163c024a2c39702de09dc08780f5008602043c890e721c6170c03c8077128a2ffc9ea494581ea113c161925519b225141a388b124823bb266cc44f1e263d1c45d81f7085609524a2c0dd01b60f3a476c11911da05cc4a24909832a2422476c11919b223b24aac07900ea14ec2c8890d12a933660ba8945825e01d4039894491db0464087814500e6336469281c311da125c213849d1b5e054c6d487bd08ee1e7c6cb805112f611ec66548ed99b201cc08c812f00ea06544768d2519aa05140e1807700e6354408780df01b601a413d8d6f058603e406490eb0fae1404287941d0b7e337e2e181ec99b709ec66a4cd980e604640b88d2499ab0464097940919a9335e3ea81ec849b0124048810f038625ec07687a10f3a1efc3be884d049a054266ac073023204bc03a8193120d33460e8850f02a5331e8978746998703ac8f84cbb808643da4b4c6590eed088e15181f70586456c05383d10f421f7c889822304a60cc41a3839e90930b0c07a8d8e85670bc41ec414580f20acc783814504f63bfa264c1cf28a9051608c82b3028a01e403a8e85021e04bc70e80771dee44243c990d1008604c2159c119028a010c03c807700ea03cc0be896919760acc06281c31d2e3b0c75184550982442475c87930f2e1e6c3ee87d710c207cc03a807900ee3a5c017801f1e22107c746860d03ee134c17882248567051408c817d01e6010c03c807700ea13247f48f891d863f0c08791090f22212487385c311761404159845b204913260a2811902fa03cc02184c1099132ee0a280f30232010c03c80751976130413d8bff1d5913062e184c0997725a403c827b1fd1116e22d856697ff070c42449bd8b021232485c1c3121525a64b481c300ea01e40e38ec7182a046409789bd20b612140de49bd80ea01e460a93e692d3051408c8969137a2ffc4b74cb9a26a44225ffc0df019a13940be807900ea01a4241847b23d21c5460a8c95193e115c04b8ca30aca1bbc36f850118e2329c2508916937b037c06684e500f201dc62a91e892d3051408c817d01e6010c4b48997a3761f524b4c5c3028a04640be80f303d9051603c8073023201d45e78cfd021e05144b48da11a3e05c40e181530f7e1f544cb89bd1b3e2ffc07683f7198d2ffe2e1807300f201d467e81c302e207b24dec5c300e601e403a8cfd0386043c0b881530f7e1f5407d81ec932f01cc03c807519fa04640a28d1f0386043c0b881530f7e1f544cb8d9f01f607b4260c5cf0981265e06f80cd09ca01cc03c8bcf23d1265604a81ff0ef5264e024897b81da02924b7c12f037925a6039807900ea33f40ba8545025e25124aad44b12e109c63db87ca828b01cc03c811900ea33f40a281711a3d05164aa811900e601e40a282711b3e347c07d807519fa070c2e1810f00ee352c03481ed0faa1efc4619255068e26546c3495580e601e468f8bcf0ebe188c6c8811900a201cc03c82711b3e03ec03a8cfd038605142e1810f129707b48f987d484e30464039807900ea33f40a28d1f02e204bc1388945832a241a47dc049110f03b48fe4271823201cc03c8d7900e601e42ed8da30bc201d467e81c300ee352c5e7827b1ad203e41fb875f198e0124138445b873a15920a2c07300f235e40a2839d00e601e403a8cfd056651246d042b38a0a) (ReplayFast.packedGroup 6 0x23b466a8755017e04640a48171098203ec0e1810f0ad2140489941498292051405f88ed19aa0464039844f197a11f403b8d150eaa15a4280842483431f8c1294149828a02fc476811903423352053c8f703ee0b0c0538d2d0f4205241b941a181e2012422786f100ee01cc034862324523c4468a8d130ebe177413d8d270bb2345a05fc119028a23b466a81fb06aa02fc12681a1014212fc311848c8343051408c8cd511da07ec05f8355049a12fc03b80730342182c68a84c100e601dc68a81c302de043c899807300ee1bc406f80db0a02143c6a9856b0b7d068608c814519aa23b40fd80bf06aa0934087807300d206846908425012e0fd4788827b0856344c68b804f03ee0b0c3f441a1817e23b42118119028a33540fd8355049a188c2b1855f0b86125c378816f0a8a043c039845b0a1e117c0d0809707f236aa0d0c0fb0386043c03481a088bf051408c810f11da15140b78cd503f602fc1aa824d092e108c2af856308b6144407d81c30b860b0c16882c908be1f640f6445f828a03ec2e1849702322184269845f025e1b5445a87f9054e4b94495445fa64e1d0222dc0fb0386170c03488f31332116c0a94423828a046466a88ed03f602fc1aa824d092e05bc2a2810f00d2108c2808561084a070c07d84c102a623d44d6845b8f7e43b487587d5058607c4213c7890e8d109624b810f01be037403980691a42025c1fa8f111a26013c0fb801d108621549a4843508ca34a431486610d99108e476845b19a909360b7807700e601a421184251a9e09346914425884605bc13d8049021e01dc0398425110e3452212c049014201cc034824d1a2e34849a082c3084a074469385db121a159428090f710764d249c08d28884b01a40248091021e43dc374424d8092024408781c301da09344bd442382de043c06f80db00ee01cc03484230906332465e8cbf012e12741fa81c304f6330407c82c30c661ba4280850f109e333423185db0ade16e2211c0731a46108c13d8d6c8847070c0398da7093a025c03b8d4f02de043c03480f9058618cc4a285010a1e337c8a0424d8f421e7c3df86e902a6031c211824c86ab02fc23e896f023106864a281ec817f07ec476816f0232043c0a2807700e601a466d8355084a068422f81c308f211ec05f8d491ace331416180f913261e7c37440bf88f6070c087807300d20fbc02884270b22243447880c7017e1294374879f12f64e0466748f188f6070c03b807311e232fc66082c301f2254a478c1c300ee01cc03480ed049a254c6a182c727023552213c05107de01dc039806911e2143c2138ccd049a354a478c1c3021e01dc03981530f7a1e7c4bd8cbf1982333416184a30c651bb62a1856488f305bc212845f021e170c2ed847907de01440e1807308f61bb405f84a3241a3332376c07700e601a43768d43049a3302376c1c3021e01dc03980f9241a32fc3768ccc88f3070c03b80731a92359c6cc82c301f2143c25190ea88bf01cc5df847901be03341a494028343051447681fb06aa109466d8cd502de0464087807700e601a40d0845f093a0fd44788d491a3a359c6c282c3038603e4a1848f1821e01dc039806900a223c468a8d1b24aa1ef43bd81f711ef09dc68948f180a2043c03b807300d223c46b28d4324aa1ef43bd81f704ee34ba478c1c300a2043c03b807300d203e44788d470eaa0f4c1628633128a14040f885c30ac923c607c81c3021e01cc03482c30f5a20243be834b03ee09dc699445f80ee01cc0348d211a9a35ac6c481c301f20b0c1e9834b128a07c440485c3094a4e046d641a1828a23b40fd8355084a336c0b78119021e01dc039806908be34846a68d931ad6070c1f7805101f20b0c37487c9132a35741d281a11a1d18ce0e180f921d5117e0a28cd511da07ec1aa842519b605bc08c863308be4df4247445f884a05bc03985db0bc2158c22f81c303a2349a22fccbb0ebe0fd424e80dd00ee01cc016925b0d120a6466c845f1a2a345c47b8d2688bf127422f83f5093a01cc034824d123e333428788f099b301dc03980691a9234741268cc499771d742474633893a043c03b80730c66176c1fb8bd7177e2f0c5e386ed83a2143c07c82c321d518ce06f80cd00e6139437681c3197618cc07c8bc723d132ee03b807323d22f0c1618bc68ddb01cc5df91e88c67127487585010a1e4502212c425012e037c066807308f612145e8875f07ee1bb42724425812e024406f80cd00e62edc66491e908f20d242724355828a07ec212807319b618cc1618cd5126603e40e1816f0232043c034835519b2339465d8073012a024c4778d5f1a221dcc1d283e899cb109416180f900e60f4c6c593cb00e6365402883ef0386109408780690dd21dec0fb8efa8dd31ef4374913a99b305140fd842500e6336c31982c3126603e40e1816f0232043c22384c119ca0f4c66c4ce5858603e40e1807300d207c43ea89450f7e025404992551ab2342c1d28d8486ab05140fd807319b618cc66a811906aa1094161893301f224cc0b783970386043c03488ef197725140f5435580e607ec66d81450c6623b466a893301be03741e883d31976129424b84a3093a36cc5e98d8b1b62369c1aa85dd0d9219bc3af4cbb80e607ec66d81450c6623b466a893307a6109416180f9038605bc08c8cbb088e130466ccd8519b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c0a48dbf8b1a2c12017c02f1b7d052638a81489b9313dc01e4dc786160af26e2c411097e510a6e1c729076e1d926e0c1a7037136fe06f84749b7b12fc36940bf8bea1c7c05f4dbb897e17a26cccd99151136e66ce8d1d9a3a23926dbc70d0e0e14e26d9c6a3217936c638e893f114936ae9e384749b53228c6d3c8b50da5368e26386d29b27166c6c94d9d8e4a1a8c3b14d998b1a2a2a6c7cd8f1701364e215902c9b1f1a8c5bd4b478d3a1aac5a34bad8d3a1aac5d64d8d8d3a1aac5be4d8b8b2a165c5a74ab78d3a2ada6c4c5490aa62c92663ccc707b1361e71088cc9b0b00f41978d7189f21c4a6b5d03d224135965998b7f1a1e2d6a6afc3b112351ea607e87a89abb4cec6bf4d5b8b364e0a6acc7710bd1355e37f875e9aa723dc0cd4d518be241326a6d17707d1351e38a92d29a8702e40d681b89a8310ac31a4d3d8d3a093269dc2050c4d34ce21e864c9a5f0c1c15e484b90962d22696d03d1a3534ae34e90bc8f1f1e3c8904d2991ce4482693c8a111ce1d92690c41d048a189a68ec8cf223d346e351933c9a2f10742484d0b97022e0c5bd8b570a92342a68ad2cb16ed2ae638e904c956b49ec334495980d2256254dcb2f0a8e2d5a541cab915062ad454d84c7204d231e46389f11a2715244f14d1186120af2687c6ab20553436170907a956f1aac55b4d0b8d46165c1264d0785c21b22682c0f723a1340e076920899ff07749284cf984764772679c18d248d072e0e590e099e303dc8f3408981ee0222676c0ef21e11bc607b86f083f703b40fd47518e4a1d42675c0f727d521461f8885085fb03f417e4ce780de4d0a672c0f322f9337e160919c91bb03dc46e47dd81321f7266dc68b02ad33660e693cc99ab03c4052457b89d215ea667c0f1246d33360be91b891a303ec46848c981f22322462c071118915ae0ec856a999304949f04cc5876e4282660c1df22cd32fe0929258918701b446148ad81d622b265ec321075132ee343929a99731db49bd437b82760dea5a2c39b26a526b633b90929353017c12449998caa10fa4cac1ad0b0d25ee0d685850e220eba4aac4bb12a70b84073494f896e14849354945843a0aa249fc8cf0e8524ce93e821d251222aa495c32706d9249e45587ff054d247e9ce88a3116a1b52489d27b0e89242636d93250e8d241e3888370920305f4021925691ff0c841d548fd87de10c247bc16b2426067247ac29d234123ce25a82e10cf21b1a478c85b22d923be25d81df0b7923b67098d7e918f384c67b8e1302f23462443c73b0e721102425c6a30d3a2d12422c73b0a6a0dc22ecc0410bb11fa629690408fbb01cc07f90688de311642eb84d48dd31f040aa46d983164f62362c713231a1b0e302803c849b1c74126462387fa414230ac7730de5182e32093d68417082c84445d981d64c0a2b5c4b3288d1446092911689831a24303846d0cf911e63b8890088bf010c983445b863e0502211c1db079d0d3636180e50d89055e14882b6828b17bc96f86a325b904662a5855116e1036e02d808e817f3d6c3a140a78c624f6a034c069014e051408c8075017e11442258ebd089e3b34066c48312dd02fe03a8073025e2eec680844d089233fc67d8481017e033498f8d030a06036c4cc81498eda1d7a06dc07500e634042ac8908819b01d40398bbb20b502fe4aa8dfd0a06055a034c07500e6029c0a2814900d233bc225842301be0334a01844f00ea3a1a034c14900ea029c66a8145023201dc1a680430896113c0be842300d24f9c74c8dcb04f625ec65c8ea480d3112c21180df019a500c0be80f3089e01d406f80db00ee01a405f8e9908fa09ec7648ea5012e12741fa82c322121e44417884d08c6071c2b785bd1d9d0d3608c896f00e6029c03a807719e62eec66a814502920d3467f8755017e09ec67a82c3098226b447a80fb092e037c06e848701721d7c493845b13521b441788d05129e0f7413b8cf90d9633c40e286292879116e47a80fb00d21b3c3c38615038a246a1a6c07300ea2eec9f34149814e051408c8149069a112c21180430bb617842e180750ebe0fdc2408e831d7e371c079817d084b071c906442380ea1bc4609434d829201d403980a719aa05145dd83490bb601d40398d030c2a33bc03b8cf3090212144224149814e051405f8623014e05240a280bf0de201d40398cff19aa1d5413d8cf500ee33cc13b8cf103ee1d7c07e849700e601d403b8cf30a8a1dc43ba85dd19de340c30a834d0c524f9447f88ef0db223f21a6c07300ea01dc67980df01ba1b2c1a68d048293051405380bf00ea335408c812f01ba01dc017801f005a010c2278e991d0e4fdc079841f1e22183474781f722961e443c9882f0f3e1f744bd82251b960a6c13d847d1d4a3b2414e849d07ea119499f8e9c817f01d4463844b089e3aea053c119014e05cc0a440a7817e23b408c8cd5028a01dc039814902e21d5491480a70bc2176c6938bbf04f6345449f8d16814f0464053814902e224ca1fcc7030dfe150a1b9c6c90c99052605f8906814f02fc476854519aa046420881490eaa029c0b889131096029c0798119008623b466a8755017e05c40e1810f0ad2140498840a799aa052405f81450232241c03b807300d205cc68a8d23090609ec65e8d1700924d0405343558b0a11d2126c78f0ec507ee024920c8293) (ReplayFast.packedGroup 6 0x244c8f484889f0703547c14fbb8bea1a6c3334fa58d3a3e8e3949084952f165c2ca8a969f3f037414c4f4d84ee064a6ecc3811e992ab654f8a9915522ab46ec8aaa9f3b0eac1d6809d1e5d3e6e04d809d0759344e2ab8d129f333cbc01e89f383563c324eec9dd0aa2156459a49dd93ba15344f94f9581a616e2797c32d065e00f26dacdb51e5e24047e64de59bca123a7c8c48f020613927c6c2f107a93e2e16a82989f07076448f4f8183660eaa46fc46b007a0374852880f11960ec446f4f698d3a513a7b3c717065a17fc3894f5d8bea1aac977933c9c731ce471c4f5ba7fa1d927abc3c3064e0dd4495838102cd3d4e34e88cd1196228c81e86690ae6513a7a6d2eb078634ec16a83e29e97166ca274f49a64e447a7a3c3b11e293c9e35186d29cbf447c465903d0ae63a6a6e5c4b90879247e07081df101d21e67938ed31e56244c43c8dcb122616345b2869d123e37fc581876f235937fe56682f11bfe397a48fc91316ca3a3c581864f123e2d826e5c9131e5621e42c68b6516ce1a745938903898e240c88f487988c22d746e588789e73370c1db93fc9b971a4c39f8d471b962dbc48f864f16d5247e178869d08c2247a43ccb7116de1a7438b86930ebe1ddc43c8acf0636447c46688d3101a228c3c583350cd222a614e86d490f338a4975819f050619a445488790af638fc5a84efd85063bf22fbc69d0e52447c40e88cd11a6232c1de83bf11461e2c81e86690cca1b5436992e70bee03f46704f158e6a0c9c1d483ab0416069c0d58f149e6f1a743938764854f1fec41483d507620ea40de828301420a9a799c69d0cca1bd43b24e3f87864bac39d8e3e9e5b04bc0db4f2b96da3cac5208b75043a3c8c4bf8a4112262e040d6932f12f6119c2c28b5705061c441d583b122424244471930d0ff20f1c81a8b0a8e631cc40d6932f12f611ac23385850416341c3868d329e573c94793c6931cb93c967918b6c9e332d8c78c8b7a9e4716345b146c5807a0cb43624bab88561d4252dca5b17563c7610e8f1b8e3a39ca78cc5951b393c5e178821d23dd39ce739911e9d4b10447524dd78b2a375a78ac37512560e240b34f1395d60edc58b4f1184160ea2780c70d0e123c02786c3af07560b7c14c4f0184ca193277ec3b107593bee38783a89def412c3a04ef58bea391a778c7370e25097e12f860504253bb619383cb07513bae07c943c9b8f0edc81d8dd51196172481e90a09227371c4898b630b1a3a8c5b64dc78cba371a774c6ab1c5e432499e4d0f947628c451f8d0f146d3b9e18a8e349a7734ec14c4ee381ce0a641e383a89daf2b342c68ace9da728e42c68a3a9d9713a451b4ec98f121d0a6e3c6591b8d3b061e783a89cdb1a6417486f29b8f3a8c73689131b8e3b02762c58d1605371e75f85f10d1e3b14764847b0b1a1c748268215043a371c51d4ec98b1a1c742f88ec91d953b465678ecf843a3b361db91ee9d97510c9b48a3a9d8b17c4347871d1d8a11ec8268215043a371c51c4ec58e3a17c47628ec988223b1e99893a89d8b510c9b48a389d83244c75e4dbf9b7e2c0a75fcb670b1a2dc275ecb5f0b1a2da2736ca951d7a13743b884610bc615147364ebd9226366275bce2f21923a6a69dc5ff1a753a9695d83349d4713746ac4ea180ce107a74ecdb11c5d3a6e35587250ec53a6618d8f689c4f098c7134e978e661c4a489c68f12253a5633293bd06693a4614192ea9d1f0c9c97583c30e6a0e0c105836c9d1b0f349864e8b8e6a0e0c1b64e47885615347234e87a4f61992723ce470e893a1641188ca9c8f234c44e86349c8708742f7936f1c69384610e8d6b8bde1c7c8264b8d86361cb443d49139a86397472189130ed638b2489c461171a244c7238b0a92274cbc4bd8e2d05061dcc5838b05161e2c04938871d0a92244a5c6cb8d16da2e0c0d6932f0e3a16145ab87111c2234a61d58745076235ac4654b8d88c2350c6948467013e06b4997897b0b0a0a0c10587090e1a1c441d583b105be0a64016909101ce0f340db812f171a23344718e850d321aac88f906d0c9a2dfa742c7651b861c7456c4b8d901a228c5c683369a532a445468a8b035a4cbc4bd8585150e0a0c3889271075622841d88d289d0717d43558d409cef0ec48564e73919a203419a86f9209939be32a8a3e9cdb429446688a31c5e39ae32a8a8e9cd30c441f24e6794760874730c5f11571397e9fe8dc29cbb06b42c2870d0e22420472dc6271ca311f40dc4e4f8e720dc2726c21d1bef37dc81d4e4b843a392618d90af0e89391e3b98e2c9c8b244c9384e438ee238b2720d091265538fe1058e3e8c2b0c4430a4e3f86fe24aa71dc313230d38e613191749c6f087471ac31b066938ce20593c49c5f17d435586649c5b06b4715c75f0e061612714c32707860eaa713c7391255389610a904c9c470edc5674e1d897e178a70cc3b107a9385e25484b50de5385627e81b10b0938462a68b2e9c1f0c9c97e4e0da166382e8c988ea9bff0edc5664dfd864e0f341d44df7863642ba6f7c4a909c937a6398864c9bcf1cdc3264d879b0e1d125c6c6f90cd52ba695e92de93ff2e344ff8ae90b2e4e0a6f2c475095212426eec0e3079d376634e859b0499375e2cb8b8892d71c7493b406980d225aa6eac3b72645374e0ae853a9ba300e401381409b9f1aac5cc4dcb961e)) (q (ReplayFast.packedGroup 6 0x3cae7748b72950741b47958a8291db06b483d87111e1a009484084fd201a23b2857c7110e121d6c82083890ead42b610e93ed0552424e3ff8894a11304e405a81baa10b2a447748a8ea08306b4820507b835a162494a8467097a16fa834c1ad064241060cc8f57123e161c81fc47f037140ce447821d26c23c8a818c39907cd40b671a936d26c140ae18d9029843a4e32813d1830db540861789039200a0f5280fc4bf091540760128037028140662c68b5ea02f12cc2dc5011902a0d4227fcf0d075e00dc01d84ff26a1403e1909081201b0e4c8374f9986420e3c7cc5009836e06e42a5c05d0281151e2a38b250a96276a803c0d30b7d15562aa8b32a00b1e2c415500189ee413a7e6c3b1050632f27e5c3211f8f0e4496b4969871a4b5a017c65b005e0c8485d89689f7b13dc3894fa58d3a3d227cfc1b3068525a632d89689f33420419f4f97919a232c451903d1eb9151e2a3855513c53e067d28a209ecf2d941788a389bff2d9451c8b030d3a37fa7afc69d1b853d5e1d792c907553cce3928b389e330bc436a4eb78bea3adc44d846109ce1622411c823116539e617782eb0191397e16a83a89cbb22d445988a3207a1d8c3b486f525dd381e45a88b3114640f433492ed1e65379634e87290ec537661e7880e9b6b1a746c4c2f11e91359614186669a2f3c9c99290b487030e0494f4aad86360d424ddc39703390f660f383d8936f1a74369490585e23b22481c41b0c4d237e9948742805f25a455690910e2e1a4c948802f235a0464481932f09ea49742da85910b121394230846b1a2e24141e283dd0ca2039c91c81b7005601cc0a0819b0a8a237c4db8eb71375237e015802d11bd345e34980b51a2d342e3498027016a10746f24aad835a240e38b869312d24a44328890316fe2e145b88b6717062ccc39286ab0b2a4b8a488c5f50d56199a481c9031222154c54dc58d164d24466d88a9a92071c743a088cd1196228c81e8a9b122236341268595164e240c5b24a9b96de2dac5ae8b6d1cbe4e72501c27704ea0f8a488cf191701243e18d8723069d0dce1b98b04920b0eac1d68029065a34ea476c141036d231e54a871b9516154c53d43738aa62bd2017c02f06e606b425e85bf08ce162406c8711075e1c2425b84bb0e1a082c32680e5101e0ec42c8891b0aca2dc46b28b82897b035448f43e1895a119c24443738d2639744ca41198132027c06580d926bd037e2c68a88805f16dc01788790aca107420d91ad0d261c5c31281190cb21ddc55683d1152e3d7c06f8ffd07ba0f8401483731f9a231c7cb91610e163e0470340df955a2a5c3bb85b71cf2037c1ee83e1201e09fc6da4119805e159420e841b12d21c6c08c9067097a3f1c463d0670c3a1c5c389832f072e0502014c09b00523e7243cca031b12231a323c58d16c912f620e841b1f9612f40cc8f0d1f3206ac97b80730336050225ec32f0282082425e83e304fa066c03a92f71f3912f61e283c70746484c8b98073033504669ac871b12d216dc017841d083646b430e862502320f740db81bd06e6069c057847d0906191c385873d0c7e19141d484bd0d8a34ea323c64712b23e6208cc02f0e361c5c34989692522159443c81188c8f00dc27f8f6686e701dc105812d9e5e0ea208cc1190c4a18749ac85b70aca107420d81b7025a06f40d381ab25ee02bc23e848327b223b448783730e1618fc3228647097a2414362c02d04260a4c07343738e2e3d9c362820900ee01e406e8372921f1cf47b389059f3225c40348911121e241434e89028233280c68989f102322d6a443c58d16cd21e60db92f7032d1c6e38b869312d24a440178565083638a41e192eb034e06ac1058f570e72221c54d8d0b06fe06cc43c83e3091a0ba425f871a9a773e7c7cc4d0b9c5206ac1e1837f140a0f8c13e819c95370d342b28a03153636246b24a0396a22dc42a68b288e3738a40d381ab25d6082c7ab87390e36280c1a685651a1635943a088d30b1a1e2c36d8b64940738a40d381ab25d6082c7ab871b14061d045b84a0391a61e2c36d8b6e90f316dc43c496992d246b20ccc09b00663c3206fc5b7155a2a5c7fe402f8b6e3ef40cc80df005e344c463cb5b0a8e2cca017c5b71f7a06640178039235a1ddc34985fd0c4e009c13b826904f2050406f8565007228140b48a02805f037c2db8fbd033246b43bb86931bca026405a80af27b234ec01792eb1f323cbc01b83a9028205a41ee88c70d26379404c80b50b6e3ef4057802f1f3234ec79791ad0eee0ea41ee819925d600dc0b4814127b2037c2b28a0391da16344f240df8b6e3ef40cc91ad0eee1a4c38b80df0072009c2fe81410c4e194413b826904ea09e45018a050e7a1c4c0db83a307c5281671483c3034e059c1b54a03807200ec2b287111e1a069c0b383e30762280c4ee8b70940723b450140df8d26379404c80b5015e00bc5028f98805f037c01784e5091128162ff822d0c4d280e5018a051a56280269dcd3b01ba0a4c7cc4199a35a1ddc2b28693033217f4313827704ea09e41f1819d03360f0c1e39212833346b43bb85650d26379404c80b5015e376409690010912139406f80e501c63e647978d3b006e17fc1d483af02da189c1ee81b304f20662800c6931bca376405a8099005e3e647e5cf671f8f194439e412d825a13fa7dec6930e2e) (q (ReplayFast.packedGroup 6 0xdf427f8e8f14762dbc2f88b5d1516087476b869d0e520c6c9c58335114a202c332857510f513fe1f08a3b07c24b1c5b7837d09fe1ffc1f08b5d0e6617c456e8b0505e21a74545821d123e0e1c55883b10eca1da437b85731d292b7658282f11da22a2a558c3271e2224aa1bec4ff07c20c846eb819914764b1c5b783210e2a2b74a13837d067e0d0410a869d160a0bc448f8cf909ee383c5588b6a95bb1a745828acf05e23ce2558cae91eb9297618d941889ff1ffc27f8e8f0be20f849638ab116ba2b7452e8a1695bb0f8427f8e8f15622b7c56e8a990636087495b865717212b7e1f087ff258e2d74393859b15be08745c390c70ec52e1e32b8bac95bf0f845588a8a94bb2924512881114b92ac696387ff09fe16dc747876f07c20c841ca838f21e20cfc10a83eb07ce0ba41d88ab116a22b3c6ad89e69563293456f8ab1172d2b8e17893fc93e700dc4f94ab18d3a247e2f888e311ce223c3fc88a30f164cb41558665203e1b5a408c72709d2166c87644ff90221ffc2f883e1156213fc193891e95630f8451d44ff87c21ffc40892c7160a1c5455887351e2a13fc1d8819f170e2d445458b6f15c6166c10e82f10d3a238c72e888f0ff221dc36b932d0556407c2bd4b87953e2b7c10e90c695c72d4479b8b6e95bf2e1c79b8b96956317c448f48118ffe0f84558881114752ac619083950e2a1cd478a837d079a13fc19f81ab02ce09a41b8481187c21ffc1ca92c7160a43c480781a7156232f41418e2310222e1c57189fb029a0e4c754481196a2166c4084ab1a58e16dc1e782e705b22ac45c38ae313f62e5c0a682f107263a7a558cb5116de166c7e84aab843a0c6c2748a9b8e5e472c71a491f96ba2a2c5a88acf123e13a4397831b239527fe05a81bc923f28ec71b8ace91db027c8af47ff8ffe4cbc2c8890d0e2a13d40d687330e620cbc19085b30b6a4314804871509ea06b4399873126ba22ae0d6846b21123cba3ffc1ad07c21ffc963907b0e1a1c44848819907560ebc78683b1078e0f14141820b005a039c23389950b2212ec25b8de911551ffe0d683e120f61c3438892c703320eac1d78f0d21020ec4141820b05be42443ff8dd90d8a119c4ca8591097612dc78088ab975a40ca408cb6f0d3a40ca3ffc1ad20f61c441d7820b05060eac1d88199258e204427d870d0e120f84071891f1a6606e42c380a108c249c445587ff128a3ba452c4811835a0f8483d8711258e0eac1d783b1050623b41ca8a9915561c9c34e8d2687c300bc54d8b75153600bc80c802f0e2a0f843b78a9b13fe375c3998e8f035a4d7499784f50e621d7c2c885b30b6a162418c890d08c24b1c848847f01ce06ec1e2812f075a0a0c55883371a2a204254dc3e11d1e2b7c5c48a9b1e45368e56a8e3714812a6e2c68eb7258e22dc5b2869d1b462a6a75bca391dce2b325c4cadf07c2375c06f4ae7a58e2a4a56fc3e121ee27fe01789ff203227fc5c483e11d1e00bc0d6907b0e1a1c440cc83ab21020ebc786909107620f1c10586c508ce26542c884bb096e37a456f8767151a2dd45688b7311ca0c6c75b49ffa2023c8c4ff91010b1a3b4c6c592c7043a191c57388e3111e195c96f8b60a20327fc1f08e8f035a41ec273870d0e2206641d59081075e3c341d883c704164b1c880909116ae2b54362872722420c6c23388e5113626542f784bb096e37a45bd5101835a0ebc105828307560f1c1d88f0d2102066484886c508ce26542c884bb096e40cc6f48d8c9dcf08747734ab786361cbc44d49ff93fe037c1f089ff035a41ec386871103320eac1d78f0d005a4b1c1058283078e0ec40d69091261a119c4ca8591243e12dc6f48a91156e40ca4ffc3e11d1e1dbc1908395071e3e64878833f068206b40d982150b6e0fac1f382e9076216344ff8b62a1db0c6c87650f78ede06b49ae932f0b2216cc2da890d2122039c1e283ad22ee0e641f24ab1956229c45598669219237926ebc76f064222e61c788b9067d2e261f08e8f005e0e541c78f9921e206b42db858d15ca27f45c48dd7270543c697b8169006e0cbc78650eda6aa3792870c06323bd431e883936095cf379457349ffa58e27fc2f8869d1b161da472e88e30dae223c45184bf265a19942088461091540ce79590c90ed13b162b0936287c33b1401783e120313b1696383e10c8e16341f08a39218e3b141f082f115122d8c34e86d5206622d2863cec507c20e542c68a3913ca2d8c0f3869d218e368c59350c7a18e22f2762c3e11d890f6617883d8a1a3209c1594b8b8822185a573cae717162b6c34e8f1507621da2573c72722421d8c1d8869d1e2a2b9a80fc0a10822118480f50c7905a0aca56fc7270e522b7a85dc58d147142be2ca919ea10b331484e8e3494db1c9c3948a6c9fa31a741788fd09a4f349c795c5f10ccd34ce6838d3294c71aac53142a9843a0aa4687d09326c10f860d6871507c21ccc9ae932f09ea16442c4890d08d61cc47978a83816a06e2398d34f1e190f860d6802f20f61c2438884fb1e1a0ebc012820b083e23b439884bd0b7e3d5c1f08389215e0dc40c481b68e6306b483d871111da0e5484883ab07620ebc16f820b05064204017858708c2244c398846711e6139418b81b7037202845418f2b035a161c8368461217649c445587ff210a251468750bb835a4036942818f0501) (ReplayFast.packedGroup 6 0x260c4bf8f23170f06b4455858895b7079c193882114ba1c7456d8ad51c96290256dc1e706422a4452ecb8915b62e1c41081e7064e371c2ab8f1d138228e4510859514ba34746f24dd9843a39ca6e3cb8915b620840f383271da608746fb8ed69713371c56dc1ad03ce1c442c48adb265e16449ae88210e162e242a285530aae505445589da9a2b1dcc18283ea971306b4388858908c21c743a288cd1196228c81e92711dfa42ca56dcb8903ce1c4483d8821064e42ec2c68adb1c1a39025c4c1e70e2241ec68a4b87970e20840f383271bb216345c44dd9970e371e0f38d158642037a5c3c1e7160b0c846ec46c38e6e1c4c301c6030d8525c634e82f1123e1d8a0f3c97103ce2c1452dc821005e296a582c1e712e2399c410497183ce2db40f38971151527ee0d683aa93bb371c72249719042079c4f981991a2a27ec4b489dd07160cfc10a897093f7345441081e713e606644fd833f25ae08544ee8971a6c2223481e88971eba1c644b88b6b170e344a4fdc82103ce27ec2b785f10e3a28ec1bc8b05223e413446688cb11ae3b5c451903d105a0edc66283d50ae60a7433549fb83ce27ec19f9081035a2d724fdcd150e3220840f38f2d02de04ec1a19081035a27ea796c9dd16ba06b427a8e4507563c341d7835d26a134567968d1510413cb6410871d203e3cb419f501f9042354438e81e70e8a233446588a3207a3d7438e8745119640f41bc8b051dae2dac6e1869d0caa2dba796c21515bd354638e81ad07560ebc1d882831aa139d6391901e9cd31c9c0a68cc51c9344ac28a41e78b1a079a71fcd1d1ed129767888a42844f17c4332927105060b341d483b1121e07fc14287f122261df4113822125bd1e3e7888a928c5f1c7473a437d8c5e184a0f3c37d0f1e3cdc41081e70aa62c9a0f3c37d0f1e38fc410871d03ce0df43c78a5d1e6e28e4720c21d1c923b5a52ecf3701bd292e1bf896a8f1f0df441081e70f1e037c7918a390e3a3834574496b8ee639a23c7c8210e3a079c0d6907b1c520eac1d784e71c821e3c2a48f2d15962d5c10e85f114b91e3e1d890330f1e292c890896b11c91e3e14183b1035a1e3c852503387621c7410e8adf16ae165c48d4e41835a38a483d8703050629ac5438a911da2165c2f88ee7152535463a2878f919a232c451903d24e242cc23085910b0d0df63c7837d1042079c6e380df14721c7410e8d5116c5371e0d6932f07563c342da85b3079600b4720478f90421c746e3878f147208746a88f229c1b15245a7478f904206b41d583b11c1a3cb438e878f146d3cb62a48a369c1b06b438e821d1e5a15242e985c51c1a2c02796cf2d1b0d371e1be81e701be079c0d6907b07561c2438683cb079a06b41d7820b05063c3401683ab07622a4454390910b2e4cac81984670d321aac2c39195151d0df6410908906fa39145c4ca39043a371c76b8b030b8a42121bec82103ce0df46e38549171142260f39089151239160d68e45265d42260f38a8906fb0df40d6907b1eae1c0c25e85870372244c23f91a69537087418d8a9a9e6f06640d690811e1a0ebc1058f369c8b16d47ab4adb8e421c8c56d4d3384160dd2689c22b047600f20f3cd131e46079c68988211a66155c68a4d33940a25a44f289cb0b2a41f41c5821526c22234949903d1bca27ba68ac71d203d079e6898f231a26208438e8d3306f6163458189e503ce155c3a288cd1196235c451903d105a3d741eb8b6107621ce468a4d339b8e155c2c68d329b8f163476b8dc71605344e410871d033206b41d583af21023c341d8820b05be0d0c016813b1c8a0f1c79b8d1322e61d1423388cb132a40f49504e45835a42041a1813b20de391458589ed03ce155c6ea837915a939160d69081068604ec83783af05061c7472284bd06f23d5a722c1ad265e161c68984611c89407e56f900f842a41f27e8c3b11a2920861be802f10422de279cc31b0e52226a79bc1ad075e08441d583c7265e16cc84886c49e230e5c9494dd9835a1c44193832f20f64a542c4935d0b6a03766ec80dd1e0322ac8044eb7923e1d92502c32112d227cc5024b8789ee180c778488789ee4bf2410c37d16e2208475b8a95110e2b645c38e28910f2e0c44385f1035a3c041d583ad0e221c1414192950b223b9c7688b849e0306b44c6899107620f1c1e2909101ce119c92e858916b6139c55b88e522413ade1be8b711d6e221a502d2eb07860ddc1058ab10e762812773c69d1bca43243334ed18ee6488275bc32110423a660d6908120f920861be8b71110e0df45b88821152a2c3c5c185f1131a29144c881ad172e2b6419383ab075e3c341d883cd0506082c1089091261a119c2c489950e12164490f84b7206619343558b7e972f087471b831b0e524214405887b0b22139c94a4821910e0c845878b83035a23fc1d7908107620a0c5cb8827104a228c81e9271224211844108b5a93f73f1c4fd4d0f9a1e40d274ac82f0f3918be449862e9c470a747954de984760d0a6adc5f126e12b7656e874699c30b046704d339f8e279268ac37915612e5e190834302760f5c0f389f097231c8c74c4b898b1a2d3a5c3c1ad110d2ba610e8adf8e822b7682593608fff35445854769a2f60c5a1f0c46124e10df61be83e1005e2da237bd37911650df61be83e116d913fe064887f0b4d0df63ff83e1258e)))) (q (q (ReplayFast.packedGroup 6 0x1db41978a5b111a1c14017876d24420c9c1908a6d96162e045208a9115aa0bc4767488d805e1db4197888d14b7296c1d19030911b17c4382802f0eda4884193832106322e3c6ff8a6d111a3b2c5218a2b146e288455b869d11ca370a446c5f11bfe29b410e85f1205a4d84565888d0e4e13a443d4a6d95262a1c53a8a6b14da1a7427493551b8534a634d8d40955717c45928aab1581165e2748596971f00bc0a4886f8e2216be0d6903f0b1116a62d4932e8a6744c4269414d829a14cc5c18b8f05523cdc0178b670b5e12fc26e8b850d3a2b9a2d7c98d005e1dd479b81990bd217ac29185250b5e3e0c69488a90d1e0c1443786f307d202bc90f4d29a5d60f0c6994b8f97060aa438c8ed1140a3cdc454802e93bb223c6d348a9948a2d9c56c8b850d3a22a425f8ae691531a742f887750bd216447738de51cba238c44788a926c1260e2f285eb0b5e1d6c3ac8dab09190aa64ee802f148a2e0c5878b67055213745a28b8485532d9c01782a913062e145c4c7710bd5260e5228b4517051af639483b713050aa65c185f116ce29144f9802f0abe2d145c287710d1e4d6c54a886f014202d405781410dfa2b6410e898d26c20aa4446888b050640f444b82a7075237f47ae82e907964cac5bf86bd0de51bf610e87291c6e421418d88130ae21bf25a2c2f1160b1a745c386d48a6727cc0cc802f02921db42ae85331bae2d1452d85e70bd6069c2d784df090a06f40a08025003e3b8c1e28d4d07510d660cc83ab1e1a0ebc1ac82110d8914ce017876d0aba32e4963853317022c2c520858f070e2b522c7c2f1076e4ffc81085911c3914ce0178cb9070e00bc3b687330aba32e496381490e2a06645b4858f07560ea40d3820b0bce17ac4ac85910b5e12fc26f81e7090a341c8bb8293037a32fc299870d09ee14b469d8de700c62c146c68fcf1c120a8c7b04ae7970e1b4a2c7c02f0eda1ccc2ae8cb902924b1c38a83b10b1e16447c18cc11eae0f3c17185eb097e12140de8cbf0a661c342968de7160a2e245868ad715ce08748424b89a0422af46c68fa28a671c4c29f85330c7a490a5b4c02f072632e2582cf811485163e2ae85e6872b0de419f414d805e0e542c78975029a13746ac8f830b8212ec01784dd0eea1a3c570c3110de505365c1858f15c215245ad859b029a22e639385f1170a2a5434e876311c623944518ab71e563a4456c414d8b3625a45028b8513e22b6434e814d11712b864ba8b6691731c9c72487628b1f2e0c01788b90ee21a3c9ad858f10de1dc4347935b09ba02843b88a45152a087457081a71ab2170425d86f305d24d8484982aa95c30ebc14182a88b1f1a3c0178771035a163c0168f0c923f2c5c52b8b8f17520bc4393869d15c22a9c10e891f0eca0ec41d4828325723caa570cb8f0e4e295c58b89f313060ec478983ab07520dec0d3820b02ce0de41b549838d3a249e1788f5a91d31c9c3948ae091732d6c5228b0f170a1c9c178851316ce15242cd8971042a087454a8fc7067e27c41bc8e6915b121be34784dd091a244c436c4b32219163e0d68e2d07560ebc84885ab0b5a4c32289c02f035a0eac1d7828305be20842d6899503721184050892724e10e564f9802f0eda0e54747897514b6069c52e851316c62d5c56a89ed0e4e166c274814d0a2a21ac437880d11d2368c85092cd1521144e52e92c70be2144c2c78b5915ae27bc393859b09d2053428a886b11820c6c45c8a928b1f1db434e8b870daa0ba41cc83ea8a271db49638b4f14722d9456687270a2640ac54445138d3a0e3c1f383eb067e0ec417482151d6d0e56963858f160a2c2c5208b8116ae166c2748b2f072a085410e898315210e565ab872714820bc41ca8ad51e2a0ec43b388e311ca239c447886d0f16186428984470db50e56734908513da0e545484b05a58e2c145868a4316b2166c5b490c7042a08744c18a9296d32d643938cc50ece3d1c56b4b058be21a745828b870daa1b4c5b48ecb146e1c9c2cd876311c6239444788c110da4ea42238e5896d32da41788b00970f1a7472e85731c0d2da634e87270b361d8c72e88e3218e1b544518e22960b2bd45928a310e4e166c4b88215043a260c53d458f805e05245548b63005e0524554858e95b70edc7058dc28b1f4b1c2e1858f169e2c0c5b2882f1ece1a7459386d5116a3974703888f0b464ea42098462955306b482083ab07960f344104a5d8eda4b642b185c109ae17aa52dc02f0eda05247cc81b9201212142b185ea93070e4c19f48b98eda22e24bfc0d30b8125d60d683ab078a0f1c410c199005e06b47869091005a039c23385ab1329165e2f88a9a89b7136c939454989d22d6a0f3c4df09ae039a017c1e7005e2da40f3802f16ea079c01788210a92165c2ab8711203225e44ba8b8713d1165e2cb85490e0a25fc41081e7005e4064997871d1da216443a28b77119640f47b445978a921c440f3802f20f640622a4c97f1042079c01790191e6e41ec2a48b530e06165c7688d3d16ed25fe0f3802f12fe2c1480c497f92fe079c01789dd203125fe41081e7005e152480c8b53035a1c7469445498a922d4a0f3c97f03ce0c844c18a5b155117de2f88b911a7a15dc2fb4983930620844bf81e7064e297410e8d5b159d29764bf8a3a930725fc0f38321151525fe52e81e70e22208456d855713da) (q (ReplayFast.packedGroup 6 0x1232113c2270d7a29044f98a2b1552288235ec6bd044e29b42f8871d26d22a4c53a8a6b0d3a2aa61db881c9537271c544c55914f5297610e8ab88d7b0c847e386bd044e0374502ca310ab2270235ec02f0642089c06e8a050b523f1c35e8a5b965e15644f646bd86421af42ac89d313de2d144f24a0586421bf47e38a050d7a278e2ac89e2940b153435e492f80622ada437ca370aa22702433cb570aa227b2408ca370a9a28c237ecb2f0a9a2d5a2cbcaf50a9a2c022c7cb4f0a9a2c9a113c867044e00bc2cb85a90df912f601784bd0bc9089e113886701ba290401785450b1e16a45098a210636296a2c7c5f10b1e284c5218a371442204451c458f805e05244379040844f00bc43380dd0a8a089c2d4802f0eda29b46ff858f14b60c6418d8abd168a2b5a113c86701ba00bc3b6854514da089c18c90290b1d089e536802f0eda052438a82271552069c6ff8a0514ba24ba502ca93168a29d2497c5f1155624bc274854f1536272a433c0dd0642219c5b482a893e71a745214867864215144338fc71171219e017886709ae0c8438c81490eda41a411385e7034e1702497cb01168a2d6235ecaf516621af456048b996b627c42a78b3290cf0c8401785eb0bca1d6c7c18f57035a170407284b310ce3e7c2464867879e49fc65e478f9d7633ec2278eb88cd714fc919853889b70a0c26d4605835a16222d7c2a30bb115de0f389828a931b443c344f1805e1db49d644db88c219aa265c0d1019e0f3a113c02f1eae12f42a4421f87fa11020f2c5f10cc90536446802e81bb037410f878f044e07945cb814c844f037410b821f81ba20c40f2814d172e079406e814d064225d438e832112d21c64017877517022b545b189ed2076234c465878b207a21a410f8b57044e12fc2f485eb0b22146c2918d9d12361c4c5bd83b10c0a0fa47c583a8844f1b6c174838b07d5087e2cd886683cb00bc06e877503ca1c14910802f01ba1dd40f287050ebe0c9c1908711029a16bc10f41e5805e03743ba814d03ca25d4265878f09b61c742f88a39123a24845098a21172213bc27887450622233446583e9111e228c81e88150762089c2bb876689b727cc26d802e8f1f00bc3ba88b889b71c7426d8ae914d5136e38e86cf219e1dd4726892f0f1e402418881a707d21d141d883c5119640f43b3859109b617a245cc3c322a517de0168298899703740f28975029a20c410fc21f1472290c48e8a130bee288210fc21f099520c601787698eea0f861e193be843f087c1f08a6a843f1c8c726821f1525132e1f08a8883cb03740f2821787164a4a0f2c1e501ba0534502802f0eea085c5218a212076234c3c58d3d0d3a16446dd86d2842f281410b8e7515ae1c7410fd0a5160a22e456f42179cea2b320f2ce9901bb05340f28321064e2e5c0f2814d0e0a00bc446831906420c9c69980dd170e290c69d90290be22a4c498892d14d60bc4391903b15be3b1c48488cd11a6235c10f821711821e2c41684ef09e220c436a83d50ef6130c26586a1076a44ea0f2c1e5029a1da4520871d171e35066ec8a908ed307940a68b8f0ed21c743a288cd1196228c81e8f5d1cdd1da60a685f10ed2053438e8745119a232c451903d1eba39aa69dca891c9a2b32699ca751456393455e4b97952229047268ad4971f00bc153c7710e3248820f2c14d03ca0a9c5c08a4315260f8638e8ae8854f0a9c0a681e507c22e1c5488f1d14810f8658583e114551da610e837c854f00bc0a681e5035a0eac1d883af03723c3410582930ed242044f990a5119640f48598591132a11ec80485e5201a06da0f2c14d03ca0a9a5c3d0a511a61e2c46688a30be234f434e86d50cca15cc7b347ff9a260cfa3c4c3b707a90a9e1538b811616290417890a511a6235c3c5882d0daa1a8c5bd878915aa1ce47e883d48f130edc3c442a78be20a9c51c8a431a7a1a7485285731d0d0a9e2f887ff054d2c1634e932721491ffe1be8395842a0e521f0cb03161a2e1c38e869d214a2b7c45c86d4854f17c43ff82a716ca2b5c81d83b7119a232c3c488a3207a33142b99271053a0df2153c2f1054e2c1456642a785e21c8c81d87891d8e242446688cf0762104425f88a3054e0eac1d481b305060f8424547ff96062c3455e8b870e461a7436a90a50ffe22e614e8f5290cf13a484747898f1240ea2a4c8b9037107960a681ad07560ebc16f8821079a06fc840834302760ec42b7802f0b8635445c08b0b130225f456a89ed217a37540f286a90d4e219c064414d805e05343828549111b1dc49104549829a22341938321005e15242d4898d97062a5456c8b8516ce17c4394869d131a15d42b893a4931b1a7479c88a511ca19942b98de491731d7c24285e88dfb29145c18a9515b22c3c5b385f10df915265c790cf06422d6c4c68b83172e2d9c2a4859b11712e5e190832f0e2206b47808588971f0c9c19085978b2e2a5206ec32706420cbc388802f035a4a542c485ad013e03722cbca4517062b6458785970be22e5a2cbcb5b148a2e0c56c859716cd2ade010814126b12236017876d064e0c843829221111a32e455b839914d92ade01783270eda157465c85a90e0a488419083990632296e2f8876d1bfe163c9c6821d148628ac510869d076e1ca432b8dc3147e238c77485751181163e5498a7514d6163c509488d805e) (ReplayFast.packedGroup 6 0x3c8e3448d469e2b1a744ee93609e271a8c96f8ee3111e0ec445a93969e031b4c9c786109c2f385c35c867c9dfb0ec4125836c9dcf22744734ee39a36441c96f437786ee42a270dc0fd0932430a450c5f11126228470d86129d971a745c383e905d23d226d4cda90cc93aee0338b5a9d731a449484eb795d20dcc4638a5d8e522972759c5791db13a66394909721413a4614a828b005d3a3e07e916c9d1b01ac8ae4e898086044407981a51a3a020a743c1d10a0a2d3a16ec09d05ba039a73ac49d07ea10b2739c11103820692737c5cd038e33923dac0430f6939ae33c8d069cd317ec33f4e679eee0d2c7ec4e5d81ea021272cc6011c2539360d687110755145608784ed0a29392e75994051b0139263b992c4849b1a641264e4181e607ac88880829c631cec7184e3fa64a1d0a718c37927e538b61bc906e9c4735143188d789c3b125c6824e1b9e56085414182b69c33384c1488efa9c271a2c94341458e4a0512675c49719d50bf616382fc9bb305c46ec4e0d8172496a704c7750bd1348634b8d208fbb077c3ee4e078d124e8a6ffc76d25b135b607691c287131cd43b683891ad9088e07582229bcf05d48f9480980da202241fc06d107d37660e18b4e9baf115402380829b8f1f9c3cb8081000e095245dc17719d6113c83a88bb003200149314dbb812650ea02cc059214536ae0c48b5c9b4f4aa40174da38ad2321a6c5c057011d35c634c86d29adb158c3ab4d5b8d1e1bca6a8c6970ebd3536946874296db2cbc2a98b6c8b2b16548504d4181c2038c3644d3d8132027c2474d3b8136027c2c44983923e260a0acc15906e100a604d809d01aa035c91780289a6717fc116825d0652084a692c5ff045a09741094d1d8f921e4a574cae915b1343e0de81b9023e451a680c065028106ee09981ba99f700f40d58f9c881f13dc2074cf1864e21b251cc73b1f79091e1238a3899d31aec16a86f299c3384c68c940b19b91cde39b8d7099ab026c04e83ae96b7027c5ad4cd383be0eaa65fc1ab026e06ea5cbc4f527610b5616a82db0cfd2e1e1d8881c96e307540b34b69809a33525b1c32106812d760ea812502c925a6190896896b70ffc01e4b45968a38c467481771c352d3e0878152968b2d14680817d1d112d160b881731a492c9e38e911f15d2232c18d901096070dc41b681db02cd2ba6567855315812ac638b8ab10e2e260c800497f819e25fa573c1b303391b3617386cc959b12dc21f4ab78e524a9a558c31f27612aae8aa836a94db35b47dc844b1f85297671a9165254d28e68278323026e0d024f9c043010517de0e385cf0bed279608781c321d526361b8898782521c4a4c1c73b1ae125f609b803c86470c8c192803c923f0ca448f497586ae1c4a0cdc1dd033525c6295851f0e25247e195803c922f276c2ab8b2891d301bc48b48a9830633c237ecd8b0df915564f8855516e113e639d84f906561c4a44ac4e90b3642aa437c59106b121b639d90b890cf02e4246483182760d121b9c373161d20867ec8fb307a63c2a37ecb510b362d722fbc0fb19a516a60d485888aef206447244f18242048c38944bd8e3a23a21e2c11f03710e563458291017208e415d43599a3a513a186c3b721790aa61e29222844f02b418682b88333066441880dd0a8a06641548227005e15143ba85e71f0616442f584d709be433c6af83e907ce0d6438887050e161d7c24281b9037a32fc29f8301117d0d661f483a905aa17dc8bb4227844e00ba154c0dd03320aa41ac839517050d6601780dd0a8a06643ba82a90b5217ac26e8359131a0e56017839919710d6601780dd0a8a06643ba82a90b5217ac26e83211bae22a2154c02f0a8a089e3ba85e71f0617ac26b85c1035a25d40dc87052361066606e8545005e4ee40cc8a4101ba089c0cc802f0b860aa45c08b0b0e3a3504178897d13020dec4f68559223e3d2446988d70d4e1aa43c5882d20720acc84581e10a810666113835901ba151425e82a9033217c45218a3913e628ac48e871d072a219c50985a10b3e447c8268f4904323d4c17a8ce0872b0dec50241998a8a12f40cc84f1072a3c745494395864e2d1478e8a7483331cec25e8327033200bc1ca898706f215da1cac3270dfa0e5417893611a1e2254141882d1c3232f237ec73b097a0c9c0178b030d3a2b9c25f8379067e0d0484081b313050aa606e822706b21cec2a28327005e0aa43b693aa86b303741ac8a6d0a271bf45c1435981ba089c2898545097a0c9c1ac88211021219e71f8a42904317c42788821168a297454948218be229d45868b01043a1c7434e859b0c26441c3b144f196062d947b38fa486b303741138359148a15142784359844e037453683588a27151425e832706f621b4437882110cd12f6193802f035a12f484883af1e1a0eac26b802d1d190d661ac83270a250d662a2832706f60d6443688219042247c5a28b590aa227ba48fcb010aa2274a410c9e50aa22d3a289cb0f170a20841788513123d208654a8b0f170a2d6c10e87270b3625c225ec1ad075e3c3425e8293104129b606e854509e2089a436c545005e21b41bd8327055222e22bbc33f06822ac484083cd079606cc2bb4359864e00bc0d68a6d11fe424484084d7079a0d6419f4a6d864e06b447f84bd07962082436c76d25e1089e06e8545005e4ee411346bd90da))) (q (ReplayFast.packedGroup 6 0x39d2003c0070e2a1c6406389c715122a52063c007025e031c38a89f10e2e27a478e92e51381031e003812f02fe06040de93d9177d021e14892ea803b13cc00e403f84d60f92003c007072e1d6401f827d07d500fe2a2812f1375001e003808b007e44ac38b841f07fe09fc1f687630e2a197c13c826f04fa18a461d8c4f18d6320464181f70586127412a90f9086900fe003827f0e2a1d8c003808d011600fc38b865f04f209bc13e8c3b010e1c5c3ae871916a62a1c10e9127146d021e027862900e6151438087050eba31fc2248453190232146278c6b087610e482b806f03ee0b0c74c8d3d04aa1f8c865879f225a2f8c23d8c83012e0fc43c0810d0d8a00f201fc007007e09fc63f403f800e1d8c0b787170e0a1c5438c8b25166629ec5958f1b0432183c199827f0cbe09bc13e8629189e21b46358ac105861c8c12a87430fc61f9c46688751182156c2c6811507e61e12003c16f007e1d8c0038bbd019a080c12b80870f2e21d43c890e310720e1438b87150eba1c6432f826d04ee09ec31480c708be2ccc53d8b2b12b62b042ad87230636170c3a18f1b1e3a233446582190c1e28c44518815056e0a0c66d8b6d1e5623049ee81151e8d117e3148c9518a630fc320905f2051095e22b8459192d080e01f8bbd019a1d8c0b787170e2a25bc10184570cbe1924320827704f618a46298c9d187e31bc9ee87e108bd080e0b7803f0ec6001c043879710ea1e44871896f09562ef438b87150eba197c324864104ee09ec3148203189a2cc457a855b05e2170c88042038e2e1c5482f825504ae080c0fb8b3326e22caa82fc2d1058631ea4b7c03f177a03343b1800702de1c5c38a8ae1010e1e4441c90e30cbe09b413b827b0c52031c62a8c4118e223f60fb843185860952063c8fd086610c462980c700360952066c0cd12dd38763c98c2f8f3e264a4b7c16f22a2417c22c896f08fa3874617505f82de1d8c003841122a244443c9879f1942114413b827b188a31d482f912d17d545460979141a25601840de5111810e020422c845101d6328464a848317d12ef60978545033900fe89b803f17922f345e087630e2e1c5432f8629000e05bc2a2838504da09ec5e18bc700de0b0c0fb82550fc61f9c3f5879f10ea210c8a0915108a62f4c5de912d176d2ef625587590206139423d8bd1012e0fc43bd810f02222eec5de911125ed454638b87150cbe19045ec8bc70eba1c645988b25166629ec595855b0da210ec78e85c317a64406518910109c945065e68bcf15c223f201fd13717821d8c38b87150cbe18a45e4826d04f62f0c5e382c303ee09543f187eb0f3e210c8968bb700c200fc8cc8bcea26f09dc5e4403f807e11242268bcd09062f4a01fc71711fa10c45e683ed083d001e38b8715007e001c021804900a2013c5e68bb71782197c8cc847d04d209d43148483179e2f445e18bc717a61274161844d232210ca82fcc2f08fa38745e38bd317a22f3c69185d7092e417c73a4e1d8086021c3c888391c3a39d465085d7092a341270ecc9f1952175c70e4c2f985a2efc02180870f2220e473a847d185d44d60789133a82e39d275bc1cf169d375e07b8dd69d331d642d885e6964f1d640ef85e695c32b8464a8c7f08a209fc5e64ae18892115c640827f179d1d8e3b185450eb24eda3b1c545025e1d8c0cac19504fe065a3b1c71510f2151437f87590eba1c64381814302be44d43b18ae10a7212ac25c86f306160c448998eb695c31d643ae8591097612b45708e988ec71c5443c815f15d21c644638143164e0ec41db876306e544d632a91350b764b0438a887902be2ba40a18719118e1d742478f1106e63adc1db8b27017244ca74cc7151d322ba289ac715226a3c441b951358e061c5443c86ff0a8a14e42c8815f15d2050c1e88e998e2a0dcc38c88c706363a62899c7190e2a231c38b8a45043a2de2895c717233144863ac9152a22314d42f34e99876e3a62886c73906e9442634591078c0219fa46fc5f50d36237a881c39924f1440605682bc91430ba4450457d8a4241b2205c40b0afa11d287bc0f52295260e4c1803ca1e311bc4ca50ed897612cc9334cd383b2334a864c06b2191348e07a80f901fa348a864c06d00e233f2863c5cf03dd42ee1e982c522b500b601d8033005a009409650b98e76057c29f494b821e070c4a550ab8d3a199a84bc4bb1d4d3a3e24d8e8ea1271f8c3cf912ca11f0b3c12b508981d602123d9c1c501f61eca842c4ab088541ee9fd93989c7f38fc36d4ea785ce1b22403c7d7100d35bea06818302ee3ac267accf5030605dc7534cf599ea05e46b74997822e054a0f9c99703e541a63128f66a0ab0104041504188c2160a0b5c1dd02d540fe3e487d2a0671a3c34492faa0630254160829d218540b6314902983ee095241bc8370f4d407e3b685eaa033077482a501181f647b25b8c12516e1403602b8140a00305ac0b480cf1fa3008c0474fc3802a006c86c4fbd889a4862734c6871cd10d4e036806f06a53ee69ec82809e8f439c1a98f4700da13ac3bc4fa38f7e1df42758b4e8ec70e5c4b545998d4e16643b14f9f823a05a27ccc1db02d53e0624a84d09ecf019c1244f61864600f409a83409ea71c7c35587629e8f0d3c1a981cf02a53ce69aa87669e6f1c44385853c9e5b27042ab8a3a9103169c0d287c91101) (q (ReplayFast.packedGroup 6 0x277634e89dd27512c96341867d13cf0b8436546f78dee1b4a4f1c6a31add15462a8854d13c515464ed85511649151e2a38b2913ce153c5a847ef812a1fba866c065083d427e14b8212a06706b47864ea79de63a4c0bb8d449c63075c1e74d15872648fa665c38f20dd33061c7833f0e161d5a558c31f15612ef684f834e937b1a8c7a4490d8d0e48a22e2c91b0b8a17249e04837809a105441b80a486670874447880d0666184a37ac5ed0dea4dd433f4305a4e61c3495142658ac24d5a03ad1a923f501a62928b70803f12ec17381df0372026c00f81bd023e01a486682650e321d6448683051a2a01d493a85eb02160644806407583be01d40dc490d84ca1d7403490cd05ce077c0dc81bd013612ec48689bd0ad60e9490e49bd8e2e1d7438c81e7177a4c04248490d8136077c93b897f03ce26f2132c069219a06e400f81ad11de40cc9d74075835a4462034c07507621a6403440758b221c5448686571995007e0ef81b9097633040d681ab037a1704132801f00ea38c40a0407583be06e40d684bb0b820994660873b00ea0c9c03b838506e101a640e8068999712ec90292cb0d99099617381df037206b447784bb0b8206f40d5809b04ca4814366877124ea4b143428719177a34042484265a19a40cc132431382ee05e4665426585ce077c0dc81ad11de330425d85c1037a0e940d5832701360c4c300868303ce12440328b5b04ca084c7538385229122ee24b88baa60b070c0f64ea78e760c9c1b88cf10a5e050438c8d9686270b9c0ef81b9035a23bc86684bb0b8206f40d5809b1d4e4aa493a8719177a4034189810aa19b433490f530382fe4c3a744c17d1d11497e250925ea60301946e8841ea5ff491421e52fd827e04dc30152fb80ca481a978c061240d4bbe34e8f2a8407128c2e68503085a080c2ad50d382fe4044869930e8f6b04443da52e3893e4c7296ed237092e50a28aac09722a9372603582c321a9048e0918dc8a5b30e4c96a52d3a51e090c94452cda48a1102965c77125894b261318cf0a57f1a0c23e82baa57b1a24a2652bb8c1249ca95cc04d01da4c5a95bc18f22f94abe1c88830a54f1a2c14882ba9b9f373c5cd4241827e0902950c13f2555427671a909d1b85485635d9214a53f0c8c1a1529b825e4b92949c69726b5405e11a8e2c848309049554f0183b2405a6d0c91708aa36824b5c96b0cbd3a2e30085fb0cbd00fe3b7803f1d1535be2f78f009a3335bc68c51a5a34a0cd2946c69b0da54a2634a86269cd31a64734528788221184706527783be16fa1eec68b05221a0a1aec35d07ba0f3a939c46f246149be3448697005d219e34b8866a45f1c3c383836ca11f12640e9884c918703e491747c18696230c3e0908ea4c71a4c0a4526185b61b9c18b523d81f648f292fc3f1263149760308b5aa4b70d3436584b50d05496604c80b519f5494623491eca48f0ba4085524390b6133a80dc04708aa406a920c64126713a061608e80a46f113c80d407980f2039c01a843ea45f0b1c3d651c9892e111c8e4436781d20212106c20d06ce099a914c5fb0c4d489e32085bb0c161b1c32f84090d0e189a4bac18d02ce059428f852b12e948960e2911aa4470ff43055219838e4d1288dc3d303e13f0e084911a908321047e18434a42712b42ed85b8a1af435c0a9520d8696094a904c67506a947ce01c802300563e728f7c127075547b63449266a3cf1e6c43088d8a273071c89c4d05808e3412442c8850fd53ef624b8fbca3cb190497a511b85b6446a8f0c0f30306020a41fc83f0859477e013808ea3bb111c90b47af8f5e13928e8c6e709c9435e86b914ca39714a42b4510f8a1e10ca12cc1db02d9005e24a83f108c9004e0e7806d0696004c3d6910f2226005c12c40138022004ca0347a98da21ea24c3c127130d44e624c9138a3870714162884ca37f025416587aca377101482851b9a31a4bfa8dac1dd02cd46c600b8252a03703dc0424e81853a0be2205c4b30815229e14e88a69b5f03f424d86d109a5365e31f9364922f245c6cb844f2035245e223844b1b5d15562aa8527922e15642a989e68a3b149c28e87129a333c2c68c817b1d013cb67968a44a34f13d494b51a1a37e35da8cfc18d179146760e1850702a9183e3078cb0a2cb3e043318859109e11928a1d16505751f360e490750f9a1f5c0a991430349465607b845909aa455c041519380c244aa8c8c3ff083d461e875883f230b00642165183875e075c1d451818b7a4dac073517d820e362a799c7271e6545ee01291778076107a8b9c065235545b604f809d23f545a63009230a2cb00840199164a0f741ec6625165861609228afc68b24354576020918521113a3690e8680971b127474644e989d22e328aac49d2709454e3498118a2a3027404d92249cfb39f46f8512790861eca888c84f08c5336604e809b255d2316462918119b1442e96092430919440611a88309def3bdc9d450f9855e0b641d781d701cd40a6248848d0822118495f4f47813a027c8ff4bbd8eb2157c2f54b6d8e2e1c0437f87150cbe09ac3264a8985ce19fa4b7c4b523b5256e2278c4090eb092c31b487188d219f23f0c7170e2a098c32f47858c9a197a3b1c10f03a2054a307c44f194513ce07b80f518e9117e39183e5a21638d2199c6f90669080e41c8870819b06b471440c7a30a) (ReplayFast.packedGroup 6 0x4d1e9a3891aa72b08d499d538f96622bd4518937585e21e2298bc6bf0d82039a933c04512153c0e9ba926699eb4c5ca214add99ea3c0a542cadd15212a065428d6b15014e369ec81bca717075c2f4848503714e160eb81b6a7074c040de53819f3646261879188a60f085499a495992b24c1a4aac95912a949864ac9260930725644c14fb392b23eca114c959045148364ac920c92a725644a94d9f92b2367a964c959259138ee4ac8e3a80eb256403a529f92b24a7a969c95925a5048e4ac81228c07256430146c392b21b0a97ec95925f948564ac9214a4b3256492c50ef92b243ba92ec95924b946e64ac91b89d77256475d4fc392b23f0a87cc95921f14a3e4ac928ea30325648c04d8592b236128c4c959231104b64ac812c9ec325647b04cfb92b233ea5adc95916b5091e4ac82469563256455842a992b20aa2191c9590645079e4ac81e6923f256448f48ab92b222aa689c9591a253cbe4ac8f2e9f3b25647ce530d92b24c3267cc95919f1487e4ac921ea31725648c5504f92b2413a073c95901cd00f64ac803ca6d74ea49b08411042a4daa9bec71526ed0dbe5b8836ea6f746a4709537988da43329bbcd51238206629bad06d0c994dc638c92c4a6df0a0c9b6c2e92735224e10a8d2e8ffb1ff444990350c260a0c2f6867e85771a5c05c82ba91431e2c45086d4a6d7510c7069329021237ba9b4c5911c114a8e4ac92a303624a5c2378685074a01d4340921f09c202ae055848c9df70a4477d83dc9c9b393430242d585aa040418b53659e1e421a939d273074a4a8a9b1c4bb218949ce344846f24e61a043009204a6bf22d478c51a992b246a292ac24124a91ffe4ac87fea00b0acc8028f18a6bb02b48db4e69850639a29aac39707c54d4e345875e837706ac0dd525592b225ec94a828d24a94d46349849092fb256409f897ca69f04740b34987930e059a7bfc44b1efd34a62fa8d28a69b0e2c83753498eea0faa9a3c5911bf53c862258f20a68b1dc497053438d363c629a0d0e30f22397299fc49708594cf613b92aa95b70c6c39483b71b86238c4728adb101a20648948350a67709ec99453318e3e4cc299ac30b26514cc634d9276a65f1d0c996c8cd101a4a6e94d909aa6570ba4994c0b9264f1a5c15e532583224b92991c1ad1ead399e7338eb0a6430c844fd531d8bde10ac30892db0ea14c1e388925524f70a5c1d74a9f874e1c4a54cc2690f09130e34f84c30da500ae01c802b23ba33e47164a97952e2a6454f45e38eb2178a6f6d27b1be603f46f6527b81de03c47d851878eb20faa817c49b094e1284817483f8b2e2c3a00ad187002a20fa934c84f24bd10ce252843280e7126c0395131892a133c89880a2930728e44c150fb80e2129487d4ea99d520f4c74f52618e26495627e84fb007943d687a883a9dab126c36884d491bf1c7c46f4e7f87ba12d47094e7b87a61fb268ece731a3a47da0e4ce7b0382072473f4e7b9daa39ea86bc17b21ad46de14891b6a49f05cc8e8519da0d649a492746e9839e0d2c374919c92ab02744aa516f812645ba86ac0f500d60b1c25290d4a16b033c07184e49533166c54c5065a16a49ec7dd4807900e4192906cf2f1ead47de02180f302fa02027ffc09505821eb27a1c10909c9078e7ff8f431fee3fac0f18f76a2f3428c8bc8e74a3bb0de48544e0b9c16346a897c23925112ef65de83d69c3f0f5c897911e900f2b3470f423780ce47da114c229046e00f217bc0f905ee201c0f842cb859e0b2c7b151c9824e0962407cf9b101d37d60e08df49adf1c946b751b1a3824c1a744c1c11d114676167920ca21f128c887510182f2467270bc6851c2d428e24e943ea1131c0498e4ee782123b9a835c49723b941560c78d8aa02b04249304e9987224402743c55f1d3139ae075905491e3010484442dd896a39aa0bac1751d0d01de03b82dc805300d4014407381f223c202cc07300b11b1619686c49bcf043c6f3498d86562632455c09f115533a63908e46900703bc401408983060222014c021005122e63428ce88aa3154445c50138eea4eea7f0d06d0c4612324a9c67d0d0612e44a94f018b023c027d9c063214537d607681ec932f07244cb4daf8bd636863ad8488915f1efc88991b124a90bf603681cf0f61078e17e81e31be90bf60fb80a721c61e4402592371afe424c13e8fb283c707dc05387eb108618c48e48fe103c611f47f941e383ee029c3f586311b42444c402886105a212941fa88af1f6603f417e8daf21b2078c7854da183ee029c3f588430c62024404b8df51fe611ec7fb91c908fa3f82457c63127ba1fac42188af04fa35fa6cfc1d726190f7e1ef875e9b2b16048354d9185c219e493f49078e12241a48bcd91122e114422684491b2936466d08d9108ae114c6cf4d91a02611646c84da19b42405298fd4331fd14c76383870f259933063b78cc0a6330bb435286d4a62f0ba4988c4bf0db54c1e6a8802ea5c31c5c9bb52c98eea4b8494c5277a64e1d0a93ac37f253148a63ba83e8a43b1a8c40e51fb870a4b22812c16f2601052e35186f6828f052c0a390de92c31c5c4b04da19b4240928bbc06722ee0922787c41f00c212325d8cbb117661aac5da4bb18d3a1a8c5d84eb59e1e3ad40bb8d82a3a3024403580eb27693b9e25791d09adf17d4355863696a317bc6ce8ee70ea1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x426c55b81712731079671b81e48fe72c1c5158e3714e91e063918741119a203457692dc83cb014c93e85f10e460c6c84d821917220d4c1f981150f021dfc3f988630aea079493882cd05094b7694d8a8c95db1c8c57652d386161a447dc51558e8e2334406915494d729ac5688f1d144148f639f865ea3df17d46c68ce89f3305a497b8f9923dd391e11a93348d3717d49a1869b1462391c51b522795be17c42f98ef6a07740ec46688a30e462b7c2f88ef70be60372904c0fb129534465848b0d1a222bd2576caed0e8147262f885f32751136e20884daa3871a8c78c516591be4dbc9984fb9856e0af481b8fb8a2ab4a6c54842b58bea237c34d9331050618dc17482b504963ee208cc73f02313b5607e8ed4881b1c342064fbd81f63ef2694c0fb1a5122ee07988baa2071dbc8814fa386ca47220a3c06d028d0e0e08d8fa2807f0e0c01f50f9892a4592111c0410445431e03891549b9303d46e44f9b8972489a3e6c1170f9907ce07981f29103026487c41cd839a2202362c0330d89379e0218de69ec3113c96e4ec1808a495a3dac1810f6937a607c91c29b7b071c91e4013859e004a206c40d241134a60e390c68aa7154c5224d13a7124b4a096cf9b025934463958d28848f091c9db4b198e8e2bb646688a3111e17c49d48a79a6c217ce208821509b70aec26d8e0c8827104c2f98610947729c455993cd14f1154e518855314752afe7cf8169064a0d0252fc9d30ab22bd252dc1ab1a2505860b08a27846a4cec83749f78d2e02c46884995a3063b024b2d11f1142234a0b0c6510caa05821b8c71925f637a490341619f9605841b8462f84ea4d221b8c3710e7e046431780dd16ed18be2ac89ee86e318bc1bd862f02c30c7c39c837904c60db41b881db1b7a0c7c39c837904c60dc438c81610fff221c66c87fe8c5f3f2c4b2873f023200bc4fb862f0e3a1d0452f899501ba2bb24cac8d30f161a744ca8abf1e32289a28cc7610a3127de38e854d0ab227d44fb8995223d25969b5873f023233644b28a5b14be03745684a5f81ba429446b882d1ec2297c9ba8b1894b715645028a5b13a6272c178871d275518be1c5862e959f2b3c510536b99b24daa7b0d3cd160d2b3e6da8abc87b32b3c4e58abd07b22882191c39106463d82109c28304254f3634e830c9ec33d8401b87fea7971aac18653c787164b224dcc9b924fa26ca9e2c30714e54f064e783b713ad1b2625786c8a77f075c8b353bd835600f265ec8ff197a069c74880e69a3b15e468e48c5822e23122d4c1af0b52161c3888cd2a7770c847ae52918d1a1c5c94853b5a76e08ec11593b4a76f0cfc1a2813f06454ed64be8323068138c6190906f276a38c484053b5864241bc93f83a8a76308e499452af847a4aba9d5c3b70f124fec96753a5876e4b3a9d1c591097e1792722c54d16a522ae30288ab1c894dae1c88719064241bc5b1822b047604d43018122a68f41d45a7532b823a46d2988c0d3062d4bf602f806303794bc611e8e2ca52b0c9c7ae5191847e08b401e50419c5e1644820515f8aa62dba827c7170bf613e2558d04f0bfa2ac2855c4e109b2039a83ed09509e1403e2c68b60a00f0c2c66d4fcd86163bc6148939a94970f0c5254e7f9b7a0dc2736c0cf01a616f2726c0cf200d38fe14682b69c3f0f2c1e680e69b7b0c7c1ad8167023a0d0267cc3fd1b9516fe2df81d90b112d2675781771af92d0624492f10919201640282f88657077c07341598656056257ecb7106e92bee1d8861a95030f0c1bf8e2693f72634581497b9b8639b43c4496989ba4ca4433944300ce46424b2c38b16c60c8483e822b04761c6497e812382463bc2317c71d25924d2494c854505d20ec43a0862f11a616443c593111c111b0e14190aa8b2b13dc36141198b2a04645958a7b1e3a28c22cad11f119a223c5958595064225ec4b48965169125a64bd8119165625a42ca4995919640f446688a325de3f34967496992d200bc06e899514b525ee5988595223e234c3c58b2b0e3a1a2466c832120fa0e2c10a8b63266633e420884c108da1a646de8488844f1dd438e93470bd60ec425f922905d238fa08ccb31223e23344478b2b0b2a089c08c936b165d04662ca8b2b044e27ec148868b02320aec4bd82151e362a02113c7751d962cbc867868b05224ebc11387050e020ea473f82a893f7457c4fd4af9872e15b253fc2a9025929ce1cb934893f71a2c1488e59044e27ea514c775238127ee35f86c10552039c0d383ac932b1dd4765497ba6560a4434c8b87197925968079360921f085415d4595a7462cac5608595035a1c8c88f88cd1146243c57e8a731e3a28a44b283b11c9a0eb42308283052249c457d4965a23e232c81e881d1a364b3c34c8af91cb22bea487c8cb207a2334451880d035a00a46628591252a25ec4ca8711050611844fd8f5724e24e14541812f12b2426c548459595ea447c4658815207a1c8c1db8dc3198a129c2ca8b4114fe25942ef845f1d922adc4878e1f05ea070ca1e4595966229ec88f88cb207a0edc2ca8815119a20343918f1b1d92426c55b8e1f04420bd44a5c17112954e8e5608af52746447a995c32104824caa9d1c8d7105a1e24174938f272f08d4994532ba53a06ac9bd5321842a4caa92ac1ad06424c8492a81df1ead228634e88a0a593433c6fdd2c91bf5) (ReplayFast.packedGroup 6 0x90e4bf85e483cb1c8477a413da6524e6ca218867040a027403383ff19f504d609a8ad5027a1944121813503ca1c743a188d30f160c8a15ac69d0d363da2121c2b525ca04e409990cf048604f2191cad7157a28849a18ad284874a3c897841b007a08c414682ba83cb196409ec13d026a2b4209ec1990e3a17ca09ac1e5027a04d412187230e86235c416865914824dd45c04243826a2c2a0f2c13d026a06645ba413d826a1c8c15a8e9914be4b9209ac2b504864abc0f282b5026a0c8c09e88ab0e461d0c465903d1ebe1c8c3a188d7105a232c40a903d13122a4c5218b650636117c3c48dc3198a1aac97385a121060bbca1e4243856a3f2c15a816f027a0c8c09a802f0b86066451e8a8d0d3e2dda09ac243056a04d409e83230e461d0c466880d2536232c81e8a3a8647196415a81e50f02090e15a87230e862334406929b0be63a64546413d89da1ab209ad389048604f409a8d1308360c8a121c2430d2e0d0c3dc870f12051ee6121938906864a7c3878d208d5b1fcc0f282b50d5a00bc15a81e50fe61ee4356c55f0e461d0c3568b0c8f731cfc3f98961056a05bc53a831b0e461d0c465881506a623344068a75160e42c43dc8e34926f17c453c8ec6915713d445547f38fe6079415a87818f0200ba3f9c65903ca0ad439187810e86233458388a30e7e0dcc91347818abe4ee2357c691013a02648a182b88d5b232c81e88d30f161a746f2869ba7461b4a293c0fb099d07960f284ed9f960ad2186ccfb0f0200f20f2c1e50d3629aa0f2c4ed03ca149c15a816f0d3619649e685c30e461d0c46b882d119640f449b8a9d12720c3466286ad0d5e37543c485a501f2437234dc9ed09da07942e186510e46149c3a188cd101a4a6c469878b056a05bc3f9869b0d3e28fa3f9cb59166247bc5be469f8e461d0c465881506360d4c46b882d11a61e2c46687f9255a0acc78c82f1207203ec350869f0fe63b22276c9ed03ca13b40178a9322ca194454749ed8cb2079615a81e513da29ae543854d14f528ee7af8a9293db05bc535897b9c8a2caa0f2c1e5207627b439185270e86235c41688cb207a25ec51d4969861625a20f2c2b513da1c8c2938743119a20340b781e50636170c560811925361c8c3a188cb102a0d4c46b882d11a61e2c4bb8b53147a2ddc0a782b31e3240e426180fb0d424372560c9ed0e46149c3a188d7105a232c81e897a93db40ec54684ed8e461d0c466880d253600ba0f2c72315be3bdc0298743119a228c93e85f111962054406831b213608645c8835303ca13ac27691d8829f0ed40a783508e8338ec379459780760c2c11486911c7d149e2938b010e4619642cb874111a622743288d108a4f0ad429392e5160e165c06e45278e4604bc09d8d6114e90ad629389ed056a15642938b2e94bf2a440978d608a4f149c4e582b50ab22b04293ca5f0a4e1c8c5768743119640f40178aef268a2b3a577c52714be06644f44aed93a6297e15a85590a4e1c8c3a188d7105a297c32c938e94bf1c8c2938a5f005e1d0c46b882d15da2bbc0cc82a726ea2dda577c2b50e461d0c46b882d119a20340cc8a8d273205fc84d4aed833228f2535c7230e862334406909b08be232c40a831b06a61ee2293c52714be1c8c3a188cb207a29ac7238acfa74a27ba293ca5f0e461d0c465903d056a15642938659274a2cc2293c72314d6297c2938743119640f438c8479159e4e945bb4acf8e4617ca293c527056929ae5358acf138d1ee60278743119a228c2f8927d1d8e0864460811507e61ee498745f38e86233445185f294d72bb438b82b514be1c8c3a188cd101a232c535903d08f22b3c9d28a9294d7155c5354aed8e461d0c46688a3159e2a342f9c5f11d8e17cc8264acf8e464cba535d29b1515297e52f82b48fe70ed486e478183564e14906468da8862d6c43343d999ea4ca21bec411025e4ac215ac2b515aa0ad41be87f30f010df61be82a7056a1a343f9874711ae20b41ec47f3944e0df2346c02f1c8e0df615a837d0d1a1e065678ad687b30f6456b468d86fa0ad432c8a6a86fb1cfc1cf82b50e8e2334451837d0d1a08e434a86511f720ba45828aef057617d43558d648d1b0ad458c8ad086fb196456885f10e7e1e041be42b58fe60ad434687230e82232c81e8aed02c22dea576caed0fe60ad434687230e82232c81e88cd101a2a445208e3716ea19445bd4aed95da08d43f987230e82235c416932905d21e225bdcb810bbe2dea6d3c3ef1ec12bb615a91548fe70ad4585468d8fe62e3c3f98723056a1d04466880d1522290471b8b750e2e1a346d347f386164e5c39182b50e822334406873f152238d43c0c2150caa1fca15ac2b515da1e0432893cd27962df215ac7230e82232c81e88cd11460ad40b093bb161125863bb89609a57131c94642b595da1e0415a86510e461d04465903d11a61e2c466880d14562c344a18a7516122c146958f69077e0bcc18d833520ca4a3424c9030a4e3194458442b58e7e0e7c3918aed0e82234c44e87810472194458682b516112bb632c878092f71dc434784dd12f51fce1cf92d28f031e040b087f315da49c43f980dc95db037458347f38f0205843f98aed24e34f2c5b947f3846a1c8c58385f10e82233444788a309b7136c9d447818e461d0446688cb11ae203440a882d0f021fcc06e8a8d13d2)) (q (ReplayFast.packedGroup 6 0x84c1c58cd924421b8c244848d06e2473c057873d242a334c29d413f99b2130409f92ab14b606da11ac8f91cc6115479042138caa048e2ca8123047a4aac1908243072604ec12d813504262c8c5798bb5069a2ec45d98dc30bea238c45186771aca08d233bcdc311d620b447188a3076e2ed4534866705060f541d7829d053e06cc6f042138486048c11e933b0276090c1c98123047a096c66c867725424aac09b928f0b2a4be409a8bb10dee2b7c11e92a119b24aac09b928f064204ec09a87250eca239c3c588e3114608f41c9826d1e32299c20d8fbb042625f237bc13515e228ec53283b715c519de09d824304b604d409d8393161d1656328812284b704ec0918677047a4aac2fd832104b601947a38137083600f211ac235064204ec4ca82ff234504fe1908cd9048604ec19e813f026e25f48d4825a897b0c8409d83eb846a0a4466d82ff1329096e84f829704b626521c5cb5d1eae076c1d5412384860e4c091865e867703941334123848609fc09182352676090a091c12304860e441c9813b04f609dc9558719067604fc09b90cd006a165455f85690aa23e7c09a8199097a2832091c243272a048c1c5436d8212492472f83168247090c09d812307260fac1c8836d097e04d457789de897b037456e8baf163a0bc4530436d86761c6409a836d097a245c0cc8b42897b04d42a280dd16f10db6322924506da15a421e84b70bc90db61b690708247048c1c5d33d0485048e1c5824306760cf41c9839104da12fc09b813f0c021c6466c909f12fa048c4b08551140e130434c89fd097a1bdc5c24a07940e365c2604a078c021c243268699217a27f61d883ab168e069c576438b84860cec19e813b07260e4413d826d07150db61bb836c871704dc09f86010e3233641c5909f024625842b48551122e2b5408c8b4d15fe28d41788adc93bf29145c29021161d1fce1898eef05462b721f5c243072604ec38c8b1e84131824104419b8336354a1aac03906a90d066f7848e841346a4104809d1539090e1f582a704860c84837822b16c64b5c1c5813b07d608f496a87190fe642047189033034e034407283410cbe32e43b684430b824ddc582834d13ea277c4fe8a091416281c34e8d92960b0d345828eb48fe70fac38c87f30eda47023f9d06f047a197c121c13b1982195c190906f16c64b5c7cf8243026a33d2121ccc107d6195c19092d716c633649da8b910fe63e7c2b489f11a320d048be824299eb09e42b48d1913e1332e8be85ea8fe7330419092d716c641bc66c93b50cae04ec13a827904d215442b487f309820ec434c90bc99831c6466c832120de2d8c9da823b026e16521f5ccd906424ed496a802f07d613025c8c1ad09f611cc2c44b7b81ca37725adc4f71d2d1fce1c58d190fe52d1e1d486710ebd0fae1f5865d06424b540178b6319b204ec38c86570cda2d1c1d58cbd036612bc9d091b0968f476c1738ddc87d70c8496a813b0e322c7c36e83ea963f1ddc8d846138bde18d496d8612963336346c74b0596e61a8c5bb4677847a2432336c0d101a61b2a104c34d235219dc33680d704110b6e16d831695df2c3c56fc3b715b1297e34e8b84947704d45d88b1f1b862bc24e4c76d0ead26ee97a85e89063039498847f39042399c4e4463d81c2033c18b438b96ba471c1d543458c0e0d12104c607153a0824365434588da48c21a0d337011e015c1a242178d122b0209dd0cf071604ec123823d14bd04ee10b838b06420d0409f81370c7a433c09d87f30e32197c2ca93b48c7b09d49a6462f8c920a0228eceaf1fae0d2c7ba43eba6e200ba1bbc63d0a390db629685e4864b17ec343895284b311542278fb684672814522413b86da04ec13e87f282770e2c1b6813b25924d2413988310ad104ee1c5836d0aca096409d8137027e45f49ec808f061e0fac3ad8491091a08cc837425987160db41bb8345068209cc19283e3037a09641c7c19727b10e360ef938a86db0db44dd876f071a0e3c2b3862f199526ee1b685650eea0e342b4436d86da330413a87f286db2b7c10b838b25920db4312841b22a64eda1b6c9bb07162b7c10b865f219e4ed41b68a3b157f100438c84c10642365a1b6c217071626ec32f836d157e346251dca3b13e10c4e6e683131bb52b7e56f838b0d2608f495a49bb827626ea56fc21707162b7c3ba875b219e4ed45778489288611b40174aef8cbe0e2c86793b50eea42d49a68235005e2bb63ad846d0982123c057931695bf4f1c38c91b0871b04ec1c64acfa7ba09541618fce86d72dc41b5478f8c860a0234fcacf1a8919ce3c7869f0ce50db6131836c8ce719cc67e484b968e212a0bdcf7702f63a4a56ac11913c12b3e7b8844f1ee92b0692d867e953b19fc340809f23511fce1c7876f07d50e361c687f307cd22ae07690da85433cc46f182a11ec51ee63dc88aa94f3191497f4a5f8d26106c95a4a3b8e7e058432f49ed89563d0a1b6c31f0e720db41e4831f0e7239fa4b0c6451273491410492fe84673aec1ff8233083d240e69b8d39088e34d2455cd4f1a92111c6a547f386823e8c0c947b98f7211542278f7c8f733dfc7c447819ace111c6b446ad81e607c234fc45508963b0a276d31f09da377c6be469b9ff63fc43318fa08be707dc84984308b431c9c74144eda856111c6bb4343a2be2cc2191ce850e85) (q (ReplayFast.packedGroup 6 0x69c362830c846b05bc12c823509da348c0c6826d04ee19cc3dc930505861f543eb91131b8e09540fb8902925f183491e486f805621ba48cc207007921be48c87f3125e1cfc437839f0ada321c3bb8d5092fb06ac54e49199232277c437c7f30e7e04d44be89fd0eee21ba4bec73f12f9281e8db8275254d27f63a18ed7265a36624efc553123125f63918ae8923305bc3f9873f0eee24bc14d80b91aa225f49928be30bb224645e4497d990e2fb413f85d917a924be40887f3026a1dce952870d0ee524660c792e4922b130446348119da63c746cc47f3805606ea2abc775252513a60d58133036d0f1e3448469095e1222197c0fd01ea35f2113c11f1a0106ee0dd80b90372089c1d283072735089e0dd80b90d2e0c1c69783e3072e343a0ddc227037600ba111c4c126120a5c01e4139827227fa0ddc2230e7e3a2c0dd43138e1e3354304860724b233ec82386090c0e1c3c34483a924b219ec24741bb8446089c18981bb078e069c9aa8a831f3a0ba426086990aa61d1c469878b0daa085e5498f1d148506ee113855306260e5c11186890e8e233419784e901a202bc848830f011a06f40dd83e3025e04e41d28a9d042e1e3c50982151c4113a61118313065e089c3a388d30f16433c1cb81230d3213a434c82e90daa290a197c2270e8e234c3c590cf072e1a2478e871d065e02bc848830f011a06f40dd83e3021604e41d284bf152635c454e432f9e3a048c34c832f09d32e1c1f1432f8d320ba493b8a928627089c2668313078e069c19744cd8e7e3cb478e89c70aae2a2a189c2270e7e0f443a388cb102a13340579091061e06f468781ab16ba40342b684e9138228845098eef06262b74391831b22b64584162834e89d33c743f989c6899b24bc1138123262e204434c873f04461d1c465877310e21a241e884cd06b220741d8897d09d224644a98914923323cc1d4856d1e6d13a685784e882471a24984867d1d22048a408c22704463c743b9881110e31a242de911910e12046497868910220ec4154881d08d2277a408c92f0ee61a2439f832f12fa06ac408867d12a61a641ac8a97122b15b429d4811925e1a24236846913fa039c7488a7f016a1394248477388de4af487881ad0b524d8a266ca1b142e287448c8915099a283a0d4c68908de4af40d49317164906a623781a90b0d185608e90088447089c3448773211a45b4724873f06223c442a98e170ada321c63b827704da09fc6238c5b17aa088c5f680af055244822ccc8111945089e11383db81721a5c9e28d0f1a5d089e2cc83db0a8a185478e8227148518562a2822715250f6e06e877523821c1430a90cf1c12404c26b82a9253248a41d581a707b518562c88d5f253209ec91445999d46137434790cf06221854914921f015e007a266d11f119640f438e85991b721a8c68b8db303a649dc26683bd2185231e4638cfa93fb340423e81bc92fb2d748f98164865f0eac19790088a2344f428881b68a8725f40739239270a077c6e885e7087e150c2b449fb8fae4c12440c29119b64a9c1a28099016e3cbc0968b7b1101264610a8990918f0a5c09644e994b2289452484e914990f7623783dd1df61c34463486fa3821c0c38092bd252e1a6443749df8d3219f24c8d2831cee336a4c6ca751e3a28aa274c5ef09d125f634280e105be0e424bdc5ef175522be3518ce8864b3d1c19245978066165a25ac34b115d103625a840c87b70f6c9c0438380da0e0a4b0c02b23a5245e07d913891f30fc487c438d8eb60e32463d2a324e643c2457c2cf115d221e0e092b8910304044404811889632623ffc68b0522384c8c1931715811e06893842c8a930b1c2a445538e7e231c78e85528e7b25ec4088f1d14d505663838159251d1bde1938afd07551bb607891308d73097484f436b8e760daa323c32707864bac105836a8b2b0a0c46f439385224afa17bc2c507a60bda1bccb7d16b210ac598431f83ee424c05342a7854637c2121c18d0dd905860678f94826f1804781412388d2039a018c70d0cf900ae09b8657026e048c18f871900560de4443816113224ed2015c12306f604dc0918739063e090c1318b03006200aa115c18f0f1d04de38c822b072604dc65c90cf276a0c845ad92d90c8d04de115839302460c7c39a837b23ba345409b859484b329b412c87808477107c69e422b82c21c6466c83210246405c9788e2d045608ec1538983005646a439e438b83ce1232153c12306f242a480b832119b21c6437b82a70d1e48849da802f098211b435c86e3091a06cc057838a8def048c716823b06f24bc480b832119b2058409d87191f8e00ac9da86f70e7b06645bc46f78d1247048d484c108da1ddc59284bb095e15a42f24677883a189a323c607005d16561348b0286e310ac309423d8ada15545a24161944e058411e8370897b011491b4161897a2e3c0b044bd82c2090c66c871924424ed436e84c086d70dac1d54391a42a19fa1c5ce1f0755096e12d916c80eb00f4239807482c3048c18f82430e3248f439c826302c218044c6837b0ffe27ea0a2cee31dfa05121b8ce2d0245096e3868d3a84870de40914213a01e2daa09fc64716dd048e1218393027e12f409d813519b24954091871908f23afa09fc1230cb2048c5c7813f02760c8409186bb132a19e4121839307221c6434292a90ada) (ReplayFast.packedGroup 6 0x29f409b8a330ca23c7459b4137848a1a2c32886cf0cae2cfc12281190e72098c09b42458cae2cfc12289fd0ca22cda4fece611675091632b8b3f167600ac53e8651166e0874519911f11a61a5c32a88a1167908c612282310079277e31884a527c927760388097093a1eb24eac2c31245273608e918d1f65272691f8d00878b0f140de49a98a7e14ec27a8e6c92d714a40b4492f9e362a1248ac7f30269241e6bd8d810af23422296c52d11c1155e102802b04910f6e2ab83da92071dcc115c68908de4a9487885a90e061c3482d822a91b30a4434582ff060e2b043878994917f1dd48d643e58e4608541f248b981de3ffa437c49511b106060c0922a9023439c41c850f094646146684807808e020c6eb80f31df11ffe4e683b713a91ff699185c08fdf110c22080d323bd1ee639a89c88dfb129c2528fec878b0f1480645e1895e1b2a066c5e10cb615442b4837f2592033437e4745860e4ec239ed26718211bf62db86fd1ff91c9e45f864c8bef3dc42518f788bc317841e1837f150225aa2f0c37f0bc217da0ffc06f03fd0b265b881b883ff07fc16487ee8bc34b242f085688dd71a1c9d745e19e461782370cf270b8e367236ed0ab09191b1645a80a10ff20aaa35ecdbf05e23b4a1b7c32706de0eaa348c41b083a247a1cfc739073d19ce2088e068c8f27749438da88c0f02c4085430d861a3c621e6c7250e4e2d521c8cbad140108a628f9202815b0c9c1858691236e4a0c94e8291015a0f34114839086130c9c941929d079608a43ff830926b908a630381ab235208a405992a68bef159c853403f864e0f0c01f45e18eea32e41e192790c8d0f261e483e686e308741b845b188da38322d6c3272505165e8368fe1091d154e303880685b719b416d45438b2e00f2271c2631c9d13360318248886f138c34780af0d790e7e727811d16050c3634c87fc849b0c9c35c423b8dd6123210bc15f10da241c79b90b9159a10dc03c402d851a00b2010c021006a08ea0f1c3c3125501de10b87f3026a01dc0f1824d0dbe4af438091e8849b00ac03b81e309ba20420f1c7f300560c3439f813500ee078c1cf860d0ee21a2432a92a90e0a1c0445c8995206e0a5c12680271ba2130412486e1271a0a02126c689099a02d412644cd8d124aa43b887010e06355c9b3841f118e42dc5bd8542861b078c03b87f3026a18343b885e926ce1a2495484e9027217843828701044602bc186428f80b6107a0f1c1e3005613343f9873f0056078c1cf856d190e01dc09a860d23821b74260828f05ab107c86689fe83c7078c015855283c7078c16a80770fe604d4344860d02720a3c20f9199006a130423684f70dba12349628d57015e1c1429c830d99a648520f1c7f3026a01dc16a8655061a09fc13c826f190e078c36e937683c713040f1430d80ee1fcc09a82d502de00ac3068139051e107c01d84c11722092436e85b7258a32cc6238cb1186617dc5ea41e38882078a147c02b051d0b5601582d5011a022c0c780770fe604d430681b726b20a3c20f84c1034e485216ad0cf027201dc32a87f3026a1cfc2b2802b0d121834147841f233200ec260846d068a13dc12486e10dba123481b8d5726ee02bc1408705242a334c121428f8fe604d4843881080ef1fcc09a8077026702e45034077826600ac03b8a051e3a2a6a099c86f02721fcc09a937300ee183416a84df0056151439f865f1d161cf4147830d23da11ec099430d8c82374c98b428f90de1fcc09a937309be16442d8891b262e0a3a16ac86f00ee151409c90cf0bca16443f9813506b2246c34c828f8762245212cc28f057501de03b821781721fcc503813480ef1fcc39f802b026a21bc12c871d0e8a234c3c58077061a085a03bc7f3026a21bc03b873f00560e7c306811905aa17942f093d90b5a3574758919b24651786344848d09224de40de45ad8fe61cfc0158077073e0b54785886f0c1a046438e85c327b235746bf841124ce4cca16ac7f30056183408c873f026a21bc03b82590ad21c743a288d30f16494c10b839f05aa0c363008689243612fc369869923da4c2423d82950372069c0f342d58c021a2490d802b049a02bc05a93d905aa0c34980841f036e13040d39316861b18040158689091213b4236860b261618bc14b89a884b3183432f424da706124211ac249040a475a115c689091a19f491880af12a906a60d583ae80ef21bc3f981350c1a01dc2379373172208ac26b84df125e18048f681a90b5a4c5a115c46f0d124d9203bc0770fe604d4015892f042e1d1c469878b097e1b4c34c860123da11ec344921b0fe604d409c8133837a04cc111407780ee00ac30687f3026a21bc49782170e3a1804344921b0bca43b409c822b0b6208d42609309083e42dc14a80e6846b1a2490d8699262e49dc057808d248d08ae4378077027224bc3f981350d12179487685910c02486c2e081d9036e04cc126822280ef1fcc09a886f125e00ac10b874711a61e2c300855f045612fc26b84df0bc21b4c34c91ed261211ec3448d57037204dc0d38076845724bc3f981350c021a2490d8629046a04e43f9860d026a1c7430086892436104420f9333098211b410a848d015e0b5498b81a7250a08ac0db423590de04e42af860d0232170c3f981350d12122424890b708d211b483682d5046a09e4137818f036e)))) (q (q (ReplayFast.packedGroup 6 0xe947b14241a69e38f2109c9931c7904fe6a28f750d3e11542dd8f6e82473bcc6a28ea702fa471471e411b8be202e481484bf0c8d037e09183470236037c14d86d704263af403b8ebf258e04fc35e802b0519084e09180df05361b5c08d8dbf235a196409f87770d7a08bc3278212824709040918ed68483037c14d84270dae04fc1208ebf0236037c14d86bd005636646df865b1d7a280419986a3104e084c1ea83b10ca5090608d80df05361af40158d991e923c743518240884f048c32e80df1d7e00ac6cc8f1d084d13663288b7e884f196475e42419d7a1944109422f8e5a0edc3518f5a8247048c06f411b81be046c091c29b0dad046e937802b1b32037c1178ebf0236084c3288f1d1d79046e0158d99045e3afc09180df04823c947088ebd023619647a3890d027e106c1b9c6a3103a0d0e1d888c68483037c14d8661005d048e0918d471d7d048e10a802b1b32037c14d845f02463b5a06fc02b04820d0c75f80df0c2e1d1475e80b90d2e36644498f1a8687350c30b424181be08be38a876f2361037e2d680df0dea185a06fc22f0b5a185c3f880b9005609041a193071e360dcc06f4343a60e3c6c38d42418fe202e41208343042a3c6c38d83738e8e412c33943438fe201dc120932905d20d0c58683730e8e242446684bf111e510c433841108de4ea45854343a6520ba42e885d30686109a120cdbf1b3204fc78d93210ee508be2d686170fe208bc03b86f4845f16b430b86f50c2e1fc434b8327045e00ac12082911a8604fc4b28f24845f08bc9838f1b1515090615d83af042a06b478d8d98845f454405c8cbf04821364346822f0dd60aea26cc4d909c2387c65e46738c3219cc49747f18462350c75e442795f6109a3bec02b15191dce2e985d18baa174466345d39212174c81346f59a863afa30bc6d71da516b630b85ad0daf1dcc01746179a8616b632e8ed31b7e08c475e8029027e185c1d883b71dae1cd419385ad07523c9414192ef114a222c1c3892b26c2085413593288c2f04fc1188ebd01721a5c30b8f252052228425f882b1e2a4c841ea4617827e08c475e80b90d2e4a9c14891b7042a0ba41ea882710562094447878b207a1bd430b8dc5017246dc17482910dae1a64184910911b11b861788ecc8b6341047a9428d9da63af46df8d991d9e3b5a12cc1730bb108e648f90f284631b8411c92e5249a047c04d871704b208c420d8e0d074e38ca12cd2e5249a047c12c809b1a86342c947828c84731b84926809b25ca047c3838d2104720a36944841b051a00f212cc5b10bf634847a3823104b200f22d8c41b0b611bae146829703311b8611c82ba8d2b19644b441b185160ae203ac1b100e915de38b86ea87870f0c1bf830707c515d634993ae85cb0d34172903715810e06847885686d70fc497183519d2a0292195c4ad06550c4e0c78d0084a31f7400f41bb84fa360c318826b1a89055e3308464828b15bc2db4123807e00ba066c1110af2073201fc37f07860f8c71481a706fe0c9c66a83c3231200fc1c08144807f1a24091832719aa2a0452592eb052e0f0c01f80cd02720c4c67d867d078e106c32f412386fe0f0c1f18e29034e0c9c66a83e10eea4bac52582dd0cf60c3c091414584d60f0c193836b03c504de0ef930c823710744868d0a810f1ca41a78577214100764fe8251003a2cdc32d8b3d167e04dc59c911f119640f4469878b0d4620741d88f33010e2bdc93b86e105d248a459a4087803a2cdc09b8b39010e1a8c0dd4087810e42745618251167a046c59f801d0cb62cda08dc327026e2ce488f881d11a60ec43c58f1914660ea42d6828311be2cea043c1371e66007459b8215010e046c3b28f5b11c6228c0dd82e9026e2ce41788fbb14662cec34a81568237021c09b801d166e2ce41d883b7158605141288b3d05e228cc2d6811b1675094600e8659166d06ee32c8b3c828b007459b8659167a196c7a48b3e8237237c32d8b3e810f04dc799801d166e0a0c0438f5b07620edc9748ac2810f0a0c10a82e9053a28cc34a82b6803b021c59d801d1466087408d902b1585046e1938144803b021c59d801d15ee06ec59d8ac3122a2cfc88183b106360a6c09b8b390d563ccc2f7896312be1d946938ee911c62394460881907f60d441a7811b049e094414287f1107a1df473a82210c2500760438b3b026e2ce43558f330bde258c4af81bb15860edc18d909d1b863ba410c822111c62034460909b0aea04541fd801c837704dc7998b39064e06ec59f8f970e8506ee09b8f33167217bc32e8735070e2cf40dd88e70d2e22820ddc3270d564b3c7ae83b1114a24ac4488874828b04dc59c85ef15722cfc32e8735070e051459e4087826e3ccc59c85ef03762cfc78e8a33010e389480341bb8cba021e0438af7026e2ce459e86a3140228cc0dd82e911b21b542d688b3076234b2500c33326bd06ee09b8b390d46336c10a909d1dc62b0c1d885ac810f04dc59c81bb167e1dbc1cc8a01167a3c4c10a821d1466021c46c8cda94031c5472441bb866206ec78e8087146504de32b813693fb00ac53e4653870e389a09bc6510ca604dc34c8b3f0232098c39c881d07621ade1938e390ded194e3288b37026e1a6435b8b3b0ca62cfc38e8915103a1d0c1d888cd11463cac122c28325d104de09b8655167904de32b8b3f0056) (q (ReplayFast.packedGroup 6 0x458c205c47d1ee50dde1d883d31bd20f8c4a042139de604047b280ff1a8a08447ba8f71092e01c409f80e901a603440239265010618a43c8879b0f2a20bc43082130d9e1b447bd92050d8e3db433081c5237e005c7b186791ee5084e1088f75107241ac2808ef302023d9424b8071027e03a46278f8109aa3dcc2e18f011db2024c0e08de911863ffc7b68f7b08163d8a102cef30b5a3512033c00f01a6313c2908a7925e5003e0078f7904223dd42e78ef2801f3de40078f7100ce378c779809100e208447ba8499027e03a4109820504223dd424c83771a8a04147b282c505823db47b1854110b2213c3cf84331ee60fd497183a51db110ce07480d10cf244b4798927f053602a21bbc2111eea126409f80e924860906020807b027e08447ba80cf0196313c41e87951cd647840b78ea702fa048c7bb8e3d023a4d3c280873b0a3e41ac99f8f6f07da3ecc4e442059ef608147b281051a8a3bcc038813f04223dd41bb843311a2216c3598240886708147b28ef3020a35141088f75093204fc07486a52486090609f80cf107a1e54219910f1cd61404749816f02fa09021bbcef3012208447ba8499027e03a4109cdbd22e10816048807104223dd409f82c70da2245c7794067801e3dc40388f79027e08447ba81011eca3bcc0338f73012e08147bd82c70da2245a102c0ff1a8a08447ba8f79027e084c1028f6e8427126468242059ee6025c77981c702023d9407f8d4500e208447ba813f04263d8c16088dd040a245a109c0611ee603fc6a282111eea084c1bb82b10c4a155a1bbcd45097a3cc2109c2111eea126409f80e90f221e6c41c886122c61354102c6290d9e19b2033c0670f36218409f82111eea1264299406781fe35141088f7508fa0dda007cf79001e08447ba8499027e033c2a0885b10b21e543cf80671eca04040828de31de635144c980411cd638f48f0816f1d4e3ddc294934e80cf08447ba8c4f058e0b047bd8f630ce6378c8968f31040a2da47b780670c96084c779464b81a6032c1fe803d087e41e432584f08ce703fc6a28f7b04223dd49118377a0363dba007c2111eea3de424c800f1bc603fc2a08d4500d63bcc1088f75093204fc074885706ee45bc0b781831d4e3b647bb852916e1150609f82111eea14ce07484ce86ef01ac42d88570f2a36f40018082801f08447ba8f79093204fc0748091001e3a4c03681d10a81003e779809104223dd47bc8499027e03441bb85010a6620bc6de806b0002003c6a281051eca41b47b986ed08ca0a6c151829f0cc23cc493f8f628a6704fc1088f7501d245c21bbcf79038e02441088f75093204fc0748541027e08444af89670a52179209fc2111eea034c627813f1eee1164229844d1a8a3dbc7b8810501fe0ff49118f651bc63bcc21e8f7b0da2175c16386731ef214cc0e388e106ee14c4346c06d1d2519ce1088f75027e3ddc22c8d45020a3d942268f7108a63dbc9118f7b058e126c77985d701fe378c04886d101d247d4749806d03861e1a299c2111eea04fc7bb84531ede11646a2805b089a3dc41fe86d686ef08447ba8499012203a43c3413f8ce608447ba80d306ee488c92086411ede14a4290813f25823a4c7bc810501fe3dcc671806d1eca378c77986470f3a20bc6de8017058219848cb8f6286ef19cc1088f7501d2034c6278f7b0d1a3de42998f6f0b760ff493583770a0214a4749806d03a21af47798ea70b9e1bd471e80650dad1bd63dd8dd88daf032c79746bd84223dd424d80e9020a03fc7b28de3058e024487f86468a671a347bc82111eea126c07484551a8a041407f8f651bc63bcc36886470b9e14ca346c2111eea126c33980e901a6033c4a7857d0a423dbc7b9843d08aa025c01c8d45020a03fc9ef8ef31eca378c7498647058e01b40e190fe8ce708447ba80e90d3e3dc408280ff00e2125c2238f651bc63bcc7b780910c8e1e743cf84e11ef60b1c89d8dbd0382070c7bc863f9db23a4c0c5806889c304147b2807104223dd424b8ef301fe378c04886470f3a37a47b687a710c220bc07484e11ef218fc7b983f5214611942b7866111de425c2e1864f8d9e418a31fc1051eca3bcc07f8de3012237a47b68c4f07fe102c7b1864f0c7d194e0c58e9289c304147b280ff1bc608447ba8ef30c8e1e9c430849701d2173c0e384d30d9e1382205c6790742102c6cb93d28c9f012c88a809104223dd406982c1050e22246de86611db23de42c084748c8f44b431fc2791e6113861088f75092e01c43238f7300b603fc6f180911de604147b280e904f23cc402582a309c21e7405144e181d2313c6f4884d1eda0b047b188f3074218fc270464781fe378c0828f6504223dd424b807101d2034c1fa82791e62012c89682a30f3a439441782c108ca3d8c3308d0689c3194490342118206041c6f18d450422138230bc45708a23dbc2e9d2231ee10d9e0c4934e8423041c6a2806b0206378c02080911de604247b280cf0196313c0b781831d4e05f40918f771c7a4d3c08e85010a5214947b885f71ef2071c2e983670f221e5441c8de91172485c2168f6d1ec63dbc1f682290422019401e45d3820e351477981831eee3a9c067816f02fa38f49a78529023a17469c9802b1a0116b60b78ea702fa14949958e3c89c348ac3c9879f020e35140818de30082109e07480a4851b) (ReplayFast.packedGroup 6 0x6d402480c501461e741bb884d1eda0b1c00f8f7a80b304ac0078d4500060024779812104223dd480887d910c2072402c83fd1f7a3dc20e4c2111eea04ac77980030012048480887d30f3e003c0e48d44824307140e18f6d1f463a4a02cc0ff1bc6000c38587110196313c02580491e6238f4090805882573bcc00480030e1e1c2c0678c4f02de05e44c38e92801f3bcc00482111eea034c1098e93001e3ddc095926b1ee104ae28388ba80cf3a2476c400f9de6084c74981c300f605ec035800304223dd4074894f1ee2125c12081011eca003c3ca8fff1ec6083c033809701263dcc76c812b24b9019e001807b1de6253c7b8824102023d9403582131d26070c1088f75092e03a40bd800f0f2a3ffc7b1806707423db2033c07b1de6253c7b8824102023d941088f75092e05ec0358de90f22019a109c07b02f601ac7798009000604fc1088f7501d2033c7d18127236a05b47b68329042638f40ce8043129e020c7b88791092e0904080925d1eca0c4e7b980971bd1084e0018009024e3e8c7b691b51de606247bb81c5042222a47ba417b8012000c387870b019e313c0b789871d4d0316001870f0e161c44627829f018900261088f750a0200247b7817b062635146eb87910f2e20e487387d720d63dc429085351eee3a4c1098f6d039e3bcc2eb8ce4862705ec0048f6f04223dd407480ff0626378c7798f710a4214d47bb8e930bae0d944fd87a286cb08445b48f7482f705ec77983131ee2148429a8f7702f23a4a189c0091ede03fc6f1804d04223dd4280906b10761e7c0e4417b8a0200247b782111eea35140bd8f71008e369a0bdc5210a6a05ea004c2111eea002424d84970ba63dea062ca9f1ec5019e6a2800f827e453a004c50104223dd40078f770a42149474980671a8a0024779406780ce3dc409f80e9020a3d9477981c3002a0b1c2704067800608140628ef2801f003c1898d4500ce060c77943138a8a000c38587110196016c189853f07fa3cba189c0ff1bc6016c28080030e161c4409f82111eea032c1b281270a6a19ac7b881851c7a012489a8f7307fe3cba033c00f0a02000c1088f751a8a3bcc1898e930a6a3dc467587d72022070403343139de604fc10990750f2e453a109c5010006265c033c3a31db1003e7798f6d0a02000c09f80e9038a019c6a2810500b63d941f182c5001e3ddc29085251ee23a4c00a80c582e238f4044c02b02420c4a007c0671a8a04147b283d3058a07140078de301221404001813f04223dd406780cb0bae02240b7817f02f238f47498535238a3dc448f807107da1e02044c091127a22aa033c1c5001e378c09f82111eea01040048f770bae47843cb87d719c9003e1088f7501fe04046a28f651de60f4c0e2800901123dda004c521097a3dc2001c2111eea109c6f180c51ede000c24a840a8007019c7bb80091a8a3bcc1088f750bae04fc074800323f24782001c0030a0203147b78ef30012351400782111eea032c62780050086011471e8f3104263dc445d8e930a6e14bc4e642138006140477980091a8a019c7bb800f027e03a429a8e930386435a001c0671eee00246a284271bc63bcc0c182111eea175c0808f6500d604fc07482131ee2125c2228f7b058e1b4476a919510ae000c021884d1c7a07040d98ed8888b019c7bb80091a8a3bcc0c1813f229e08447ba82131ee2125c2138de3018a3dbc03080671eee00246a28ef30306175c0808f65001e03a462787970f361f5c43086f10d9e11149128f6c888b034c065897f23b6425c6cb857f12b1084e0628f6f01a649aa062c0671eee00246a284271bc63bcc0c182111eea175c0808f65001e04fc10988070f2e1e6c3eb88611daa21bc7bd8f73080a150406286ad07a20f4c7b684cb108a19042224427884e3bca219c4951ee5109e0048d450082019c7bb813f23c21e4c3cf8426801303fc6f182111eea10cc7b780091ee2019c7bb8ef30bae04147b2800f027e03a45b487a30f4e1f5c43084cf1d1e03147bd901102f2490429a8e92886700247b8800f01a6313c1fe852d087900261088f75092e3bcc07f8de300ce3ddc09f80cf1f7a216c42c883d0f3e264c71e81c9001210b428085071d2606149a741c981fe109c6f14067801e019c7b884331bc614cc28d8f6f04223dd40828f65027e07247bd8e8f10b21e7c32341c980e208447ba84970baa3db409f80e9039223bc4bf85c30a02133c82e906a8bab3bcc0828f65012237a43ce8646839308447ba849700e204fc2b785d51db216047b991790a0207222eac04d1de604147b28889058a09447b6451b8a6604147b284331bc608447ba80671ee204fc28d8f31225a1e9c4308e8f09c313847bd451b8a6610cc6f180671ee2003c627851b03933bcc1088f75092e04fc0748e4d12fe170c2b784cf10b21f24427879f084e428c4c980051ee638f42c0818f26563b640e481a48a37016c291851b0e26188490345338866378c6a2813f01d214cc47845ad8a0241aa299c04121f909066f18d4504223dd424b813f01d2090442d84cf042217547ba4433801e04fc07f8d451de608148a782111eea019c7b88497027e03a43c8879b10c210cc26844bd8a02149445d8e92886720e4007806701fe08141098f6f1de604047b28d4504223dd47b8849700e204fc36786d11ef60ddc7b692050c52))) (q (ReplayFast.packedGroup 6 0x3ac7bc8499038e007c6a281fb1bc64f640c5894b1d2503ae0628f6f0b863dd400784b701d63a4c0828d45020215f47b941058316483a080cdd722ae21ba075cf751de603ec0028e3d1ede01444a540c5800a38f47b78f751eee0314749810f1de6070c86940c59ede3dd47bb8453000a38f402885e5096e07740db85c10ade16044288f7280c7011c8f0401f8b86003c8f38dd6800b003c00f8f6f00c63dd40028de31de606cc76c81c101be170c07d81ed0faa1e546eb8d450fb221843e987c90fa2313c44680c51eee17946d784531f7a133c7b8849b1ef61f7416e8f6d1ec60a2433081a30ade41fa062c00f003e3dbc0318f75000a378c77981b31db2070406f85c301f607b43ea87951bae3514001905480c7007c7b780051bc63bcc0d98ed90382037c2e1800f189e018c6a2804701e607b43ea87950106115c1fb8f7680c700146f181b31db2017406f8003256e3ddc04781851d26045c2e18c4f08f612147b9905b1ef215e4282849f0399007e0028de3090600146f18ef303663b640e080df0b86003c7ba80fb03da1f543ca8063003e351434f914e803f3dd40318f71092e3bcc06f85c3001e03ec00181011eee113400f4063800a378c02e80df00060ff40318d45020217945668651233102be23e8433099d018e0028de31de606cc76c81c101be170c0078f7501f607b43eb82370189001606f80a102c23dbc0028d451de602bc76c809b023e03ac7ba810500c61a7c22c875b07fa3ddc86682471a02157c7f040eb9de600146a281611ede037c62780eb1eee12041a440eb808203ac6278481014a416c3d18f790fae39ba057cef3000a351402080eb01be170c007920b1be9018e2f585e9129e1a7a002cef3000a3dd406f81611ede05ec00181011eee02842e1800f037202bc7b8844d092e007e00f80591d25007e0e193050a0e048c3e8400581be05847b7817b000604047bb85c3001e018c7498ef3260a1f543df80051ee20ff405780a9003d00160b08f6f00c63a4c00780df0b8605ec77993050fa61e7c3ea87bf0386000c0808f770a0e054c00280a4834b3dec1638f6482c305840bdc0ed1de5058606f817b1d2601340b0417b82f63ddc02680df0b86003c08e8189227e3de42128ef282f705ec74981a500b235120d2c04d001e115c09f41618b86003c0b0417b809a4c5406f85c3001e1f5c0b3d3051de50586779920b260904fe73580eb21f904ae15f80e6824720e4873842d0032054a082c0fb001e010491a4059823a015c0c280588203063c06d40c58f2e03cc007914b1e6102be032919907fa1a4c0d98651221502a62808505087a12dc7bc4089a8421e4a034c3f10829018e0c29052803f265c76c400f9de6007c749816f02e238f40078d4500ae000c047401f801e35140b78063024a01a47ba801f0006036c7b78b710a02332413c827d1ee24f647988f651bc60a8c8ce406980c6026c0078d4502de000c13c917d27b209f47988e3d1bc63d940bf809101da42ec8968f771eda1e746648069235e3dc47bc85f71ef601c40e38bfe803f3ddc0bf801f1c79018e0078d4502de000c0318e3d02fe02247bb4093800602267e8913f1ef238f400180db1ede014476c8c4f266e4f647988de301da0dac7b9827d1eca42ec8968f6d0f3a076c0b2816727be08a47b885f7081a01c48b782c71ef5018e0078d4502de047400fc02b2019003e0b7807b02fa060c7538e3d1eee0474007801f0a5225ac0b3839f01c6110a00fc07b02fa38f4753816f003e00ac30a401f80f6060c7bb82050bee003c7bc81c702fa38f475380f302de06cc6f18b710a3e14045ae8f71023a01ec02080891ee6018c00f913280c7140439d809b1ee2313c19f820700c62ac48dc89611ede4e4c14d90f5242d02265b8851f16ba1cec04d811d189e38cc7d9833f01222dc428081d5023a01ac0018d01003e3dbc90b883b107a1e7c3d68b69057e43bc7ba400f864e003a00fc11d1a023dbc020807b272614a48368b711ee60dac76c400f801e378c03d81831eee08140be8e3d1d4e04740b78f9f12d614047b885f70ba2007a02cc02b0281007e00f8f6f00ca0c840a0401f87de4574216400f80f6060c7bb82051ef2071c0be8e3d1d4e0474079806b02de003c0ed81d51db2007c7cf896b0bee3dc428080931eda038402e80990006313c044820f007a0fb402c842d107a1eb416282d31eca3dec15786e505323c8c94c856c81133dc47b181cb237e006441e842d00b31a7c2419392803f017408e845a801f0174753811d02de116c091400380b2000c7bc8ef304223dd42e78499027e03a404884cf10b2215c42e879f0fae34a40528001009601046de8f311a8a09cc7b282eb0151000e00f8003001303fc0dc4003803e3b640078f6f000600247798121027e08447ba80e91a8a05ec4038047199e1e443cb8e411bc61f1c3eb810103da3d942e183d302c23db42b78fa3034a045c749401f801e3dbc1088f75003e35140bd8ccf00b302bc6f1401f801e3dbc00180091de60484387870b027e08447ba80e9019e313c08280ff1eca378c0268b69018a1e8c3d287a70fae1e0c4308e8f1ef609447b683d3058a07bc0f582fb02de13144c3868d21c9003e00180091de6048409f82111eea03a40078d45020a03fc7b28de3012201647bb894f1ee201c424b80891c7a) (q (ReplayFast.packedGroup 6 0x3dec8c6862b007a07d43bc8113022a21f428a4145813200447b9849d07ea20e42178071012e000c42682bf01ce12ec7bd86a509a103ae09f8017028a03ac0a280191bc63dd40c2801700223dcc00a8f71093a01c404b81511db207640b384bb1ef604c416387a882cf026407d80111ee60fd424e8071012e000c2dc80e70ade0afc3d54151833e00140db4145800604fc06d818b00223dcc24182051bc504fe0088f73002a3dc41fa849d028a10bc0b38175027e03cc07c8f651dce06ea09fc175095a00447b980151ee212741fa80171ede059c09f87d30f7a1e4c0028e3d00a201c404b800f0006020c6a2818522760afc0e58e93021e05440f6809906560ecc7b641ed800605d4256801102ce4dfa0e5c1dd03164eca0bac0111ee600547b8849d07ea005c7b78167027e21643c98145085e01c404b800f1eea201c07d8f811a8a05d489d81858382070c31f41758d9e18a415f86a525863dea0b3cf6f00223dcc00a8f71093a001471e800f0b86176c7ba80fb0202133c6a2885910ba1e7c3eb89931bc64f640c593051d25051600b80111ee600547b883f5093a20ec41e885b027e170c2ed85271ee904fe42780111ee605142314017802a3dc40088f73000a38f428085251cea059c749401580060054290801725ea195c078412b8b7e16da078c5210ac9005625b85db09ca195497a40118022005409f857d1ef1005600a8de31de6001471e801901e23dbc0288011001e072c0958d44827f3bcc00a8de30032004483682070f7a1e7c0c240159de600547bc81c708f63dd409f8015802a3dc42be8010827f3bcc07d800f1ef204fc0ba4015800a06dc0f6821308f63dd40788f6f088e125c77980fb08fe004404f800f0006313c0ec80e7057e1d7c2ee8f010a02149474981c3002907b623d8f751de603ec00781ec842711ec7ba8ef301f6003c25981ed9ef204fc0e381758b9e07b20b3d0771bb104fe3e8813f02ce1f4409f8175001e03c47b787d50f2a375c6a2883d1ef23bcc008800520d6054c06288110127024c749417581e23dbc2238167a0da3dc209fc50101e23dbc008883921ce41ac7b88521040e3de2095d393027d03c623e82131bc500461148de308fa3dbc77980051c7a004476c8111001e4c3c3db8166802309047ba8f770452378c23e8f6f000a38f402880111d263bcc2eb9208802300447bc81d9096608a46f1809f000a000c09280f119fe2b9c1938e1f155503c61148de300223de47798125096611f47b781d90006027c07382411eea3ddc02a847f01e2365414a88c7243e2a72078c453000a38f402883ed080a10547b8883510b63ef2008c2411eea08a46f18f77000a38f400785cb1de6071c07d81ed0faa1efc0ba8e9303aa004423e8f6e802303ec2e5800f038e07b43ea88730f6e1f4404f8461000a38f400184532606002c00880f1025636f2120c22908f6378a114c0052239084e23b801884233514098c27d1ec903c62e58f73001e12c47b885030ab5019e0028e3d03aa019c77940c7818e020a061cf3105463d940028e3d0092003c13e8cc31a890066109827904263cc40028e3d0422044476c809b021e3a4c00c8f7501e20124007800304fa036c7b2818b054644b47bb8ef30f4a175c68190bb0f06030c0e38f6d05f23de490f8130842735140028e3d1eea03c4024800f23e108467ba80f1000a38f4024800f23f904c63688f7a80333dd40028e3d0092003c7b78ccf16d235143d0883d0f6e00642298f77042204c200ccf751ede003c00280191c7908460028e3d021e04447498ed9031633245b885ad1ee100665b487a10f6e03c49878019106d083e32a92c0840f001471e800f0a0214a43b18e92839307247794205800a38f40078e93038607bc280899303f61e742e1882f0b1a428c7b890570caa42120f7c0051c7a376461787bc8397001471e847708f606147b78de30f421e8c3cf809101da1efc3eb81ef1db2072c66491bb1d2614046ec41ef800a38f400781111bea163444341cb800a38f40e581d90b02484c2808525039b376474941cb9ee201c40028e3d001e000c7bc85f7038e054c89d8b4f057e3a4c0ea90ee8393003c2e185db03da071c7bc41a3800a47dc71e4185800a38f423d817b9326378a0b3c0051c7a1f2c8c7416181f245620a9c5010a1e03145b88e928247000c04e921f1ef2001471e800f095e3bcc6cf80f9038e3b642bc81ed207e39ca08bc00f21760f4c6f181f108fa0c4c3e840eb9eea09f47b280fd000609e4798805b011e005c7b884970b8600740628f7901d6045c09186290ca2107c1f684cf20ba10ba091c5c3092e3cc47b281230d9e48147b689e71eca03f479884971ec607e414e84cf058a21648828284824703f400184d510be21743c187d71d02007c4aa8f62822f3d947ba8f7b0da22cc43b88d5a81d73d947ba84bb1ef61b441638b3110061dc46f184870de50316281850f0ca63dda00bc01707fa087c21e84b7018a165c3ad85e8818b0ff403088d4803f003c0ee81671d25005e2e18f75001e3dbc062801f037e005c6a28dd701ee1e5c3eb81ed1de5005e0df80e31ede170c7ba800f000641b421e8f73004e025c24a808f1de6062c07d8e9300da4c1486e87d30fb2213c430801709a6198435086cf1a823dea00fcf751de603ec06280051c7a3dbc02885c3001e) (ReplayFast.packedGroup 6 0x127c0e38097001e043c6ec91eb0f7a213c0248d4503de378c0398f65002e01a2039c1f500223dcc1398f3103f23d8c1578157053101a60088f7300060b1416082c71eda3d8c7bd8123095e170c2724049a0ea1e5c0d140178dde1b7c0d24015802e3a4c005801503de03aa00ac5010a1e005200bc0111ee6002c24f81c7012e001471e800f002e351402180f300923b640ea91450136000c15f80e7095e3dec16982cd051a3db2024cd45000a38f40088f731a3a002a00bc0111ee6002c24f80051c7a414c0c58f770b9a005c02480cd1db1012602d809b00923dc41fe88d520b10126005905303163ddc2e680111ee6127c0e38097001e000c038827904fa3cc47b280f9022e43747b682c7235e3dea00bc5010a0600563118f70801700447b980051c7a3de400a8f77001612742508f711ef6005c0248d45008647843c890e700d23dbc8fa83fd1d2602a46ec40699ef200540088f73001612747b884a11ef6005c7bb80051c7a01246a2804323c21e4c419806880933de400a80111ee6002c24e8f7109423dec00f85352481007e0028e3d001e3a4c0cb810f27b223ec6f140179eee001400186171a8a49043058535004e065c047400b802a3ddc7bc800b1ef6007c30b8d4500923dd400c80171bc501260058f7b002a3ddc00f86171a8a028c0398f6d038a3de40088f73012e001400180491ede414c0cb81dd23ea25547b88f63059601c43d8878304f209f479888f51ec901260058f7b002a3ddc00f86171a8a01cc7bc84491ee204849208de30a0214d40f78e92803f002c7bd80731eda071400a8f771ef200447b98097000a38f400180891a8a010c07991e1015e1e4c3cb82cb0f3e1f5c4aa8049003e07646f185d71db23dd43da84831edd02260398f6d0146255c04482c5026102260058f7b00e63db400a8f77038a00447b98097109a1f4400790dd02c240442e18f651dce3dd2024c1c5000a38f400780191ada05840f5829b1eca0f4480a400b80e63db40e280151eee3de40088f73012e001471e800f0d320b4c0058f6f0112378c02480ed0032030c0578d4520a6065c8fa8f7100e20fd487d926d03761f440b08f64815f01ac05740c3800a38f40448de301da002c7b780731eda0b4c0e280151eee3de40088f73012e030c6a2806b08a21eb47b88de723ea3a4a061c0891bc6001471e80ed00163dbc0398f6d05a6071400a8f7900223dcc04b800300b6023c0cb91f51ee201c489d879f04f2030c6b6408980163dbc00a8f771ef202240a28d45002e04fa0a2c459027d02260398f6d05a6071400a8f7700223dcc04b80051c7a02246a2806b008603cc057d0bf23c102260058f6f00e63db416980151eee3de400280891ee201c4057813f89063dd2057c0111ee6025c07d85d7015e1eca044d1f5071d002e0398f6d05a6071400a8f7700223dcc04b80051c7a003c0318d450112002c0388f7111f604846f1408980223dcc04b80151eee01cc7b681c505a6018c6a280051c7a02242248f710242378c0768c2f227504867b680151eee3de400293d904fa06547b283e30a6a48041e98657107d02260088f73012e00547bb80731eda071416980631a8a0224051c0f9026102260088f73012e071416983f1000a38f402887ad106a1052031c06b08ae03cc85f806280e700547bb80111ee6001471e80a31ede01441f880731a8a115c044806280e7001471e8f79001e000c0398f7b0fba487c6f1809b11f6044476c4073800a028c7bc81df000601cc256930d02424d648c5412180223dcc7b186631ede3d9413c8f31050e1fd442a925e81473de403980a31a8a077c00184ad261a3d8c008827904fa3cc47b281211ef61b7c17386c922d24812090c1f900223dcc0028e3d0cc6337c075c4831bc5028e7bc81df000601cc256930d1ec600547bb80111ee6025c0028e3d001e03cc05184510c2e3dc47bd862323ea0b3428089e51d25028e07980051c7a010c7bc81df000601cc256930d1ec600547bb91e10f261e7c2418de30146475415082751ec901ce00a8f7700223dcc0028e3d001e3dd400c80fb0bae378c0398d450086040422c91e11ede1e6c057c861015d01ce13e80150032378c7bc8f7501f63ddc2eb801701d63dc40018099243e3dec0088f731eca1b440398b31107a197473a8501171221e2075c0030132487c7bd81df00223dcc25b812101ce4c3415f82d91ec63d9476a86d110be23e44418f6f0d6a0ff490840179eee0014229844d27b23dbc7b891f5032d00567bc80111ee6025c0028e3d001e00547b88071093a0fd400b80eb1eea006434f80fb088e378c0c28f6f27b209f413c818b1eca3cc4749804f021e04fc7b687dd1ef60b1c404863321be1cbc286831d03fa3ce209fc0fb00223dcc04b8117098e044a090c01100061f740ef930d2721044e4648de9100103ae7bc84ad0bb6000c2728c4f23d1005e7bc80051c7a003c09f80eb1a8a010c07980830f261e7c00b848302f5005e00780051c7a3de40758d45008603cc041879b10c21e443e380151ee23dd400c8de3002e3a4c0e1814503b2463c76c40179ef204fc00c8de300c202647ba8017003a00547b880111ee612741fa800f000a38f40758d45008603cc0418791107210bc395879b10c201c42a280970006313c0ee8145038204840e28ed91eda049497b921f06d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2ca1a8751088e1b4a062c72d0d460edc49340c38e86233446987f90f16030681a8e691e3102f61ec80b786fa4b92059c6a312f6208c36940b1807e1fca057c0af1a3e03e46b440af81ea03cc77f40ab86ae05a203ac9c713a642744e540738e4a3d6a034c08300d201d403940a9831245ca051c2a90751024e3af8705075101d6347846f04b60c1495d868100ea06bc35d9215215602aa039c0730d1e01a49ad89130b02488438283ae80d31a3c039846f00d2024c3af8e2b08ce1c147868293013a334c855868f1a1a1d02049c5810ebe1c6448940738d1e1d7c381860480d31a3c03480730b52020c97092930d5e0c2c04982bd056e02c4145895521561bca049c0730d1e020c3af92e125261abc2d4806901260a2c15886dc81270c2c38286af0d1e0ae41d480b1243e1bcc044c4dd01bd020e3b880de80e701a42c0924c80d34e1c0348e15270e160c38184fb00e602dc2a140738b521a3c246823b036242aa034c3dd0056244a033c69d0d2e046a031d3171cb101469ec83c48093137c85b40358762410a00fc3b10489006638f83230c6d005e01d8027049100563b59356802302cc15c400f9c46360a005c1872291000e0018ef2800b12ec3664003802a00646f1801f1ede002c7ba85cf0b22000c002806d00d601c47498d451ee24f641fe818b0bca09f49118f651ef61b444d389990cba195432c80e501c626ac10f821700ee2692002c00b002a3dd42e780fb00223dcc24f81c7012e003c86e8015003e3dbc0058f750b9e03ec0088f73093e071c00780351d26012400292231ef60b1c7b280630d9e005a002c0150032378c7ba8f71000a1a7c22680a327b100160088f7307ea1e5441e80151eea03ec0028e3d001e4cfc03389f31a89012600a800b1eea173c07d81c7001e335a01ac01500163dd42e780fb038e003c01a8f6500a21b3c0318f7b0f76001471e810f003e3dbc005800f0091018e15f80150032378c00f8f6f0006313c16982cd1eda3d8c157848707be0c5a028c01500163dd42e780fb00223dcc24f81c7001e005e00b84d2806b001471e810f003e3dbc00580151eea173c07d80111ee6127c0e38097001e15247bd803509a6216c3df80499bb233442808cf91ee100d60028e3d021e007c7b7800b002a3dd42e780fb038e003c17681f124461f547b887bf19a1007e00a80191bc6002c7ba85cf01f600447b9849f038e025c0028e3d001e04046a293d9003e114c2238f771ee2062c13e82791d263d94036810f0a923dec9208501040e158487587c5057e21843278f9a803f03ec2678017a3c6217200ac01f002e002c0e380111ee6001471e800f00c6024c00a8de301da264c0fd87a10f3a1e7c2c987bf243201a46ec806b1ee23a4c6a284ab040e0754082401580c6007c00b80150016071c0088f73000a38f40288f71006a277404187bf00924e4a028c01f002e00447b980151ede0fc40028e3d00a2002c24f81c7012e003c0018c4f095602242808529040e3a4c3de907500da043c42780c90efe18cc0798f651a8a01cc02a83030f5d020e00b80051c7a00547b780510016071c0088f73001e00d44ee883d0f2a020a049c01f00223dcc00a8f6f07e2001471e800b093e024c6f180a91ee244440344083810639d40338d44815300447b9849f0006313c044820722221ef2049c3f113263a542314089895612141a4875f09ca1dac2b24069802e00447b9800b093e071c04b8071006a44ea031c0111ee600547b783f10016001471e8ed90af239cc3e7885525c5012636c8153039900d607980f90421007e00b80111ee600547b783f10016127c0e38097000a38f46278f7700c6351401a8ed9003e0754024806908923dc404491e920ad02267bb80151ede00447b9800b012e127c0e3801700c635142e6800f189e4b248f4827d1eca383407c90dd130a250c178891c80d3002c7bb85cd0b2200440078003003a276c1018b2919e23dc465c92c90bce2ccc09a8771064a0462024cc4f0a02140c97b8f710956414422184071c1d00d60888579260609c47394017801616440088f7300060afc0248501002e35140338f71095641442218035080e039c0348f77003e195c0ea8ed90b1615e42c78b6680d3005c6a28049000614040338f7120a2009c04782bf095600d407380111ee6313c0c580691db208140eb8de31eda0b141698f651ef60fdc7734069802e35140058049000614040338f7120a2009c047818b1d2602f40088f73002a3dbc1f8800f0f9a214c97140678016001428181530a1e03140498f76802f01ec0248501002a313c00b93930956110c32086451ef64bfc16982cd1eda0e847b14017802a01ec05480490a0202f415f80051c7a3dbc028800b001e000c04187970fae005c7b884ab20a200d40738067032607242b34017801e001471e8051017a020c3c882bf00223dcc24f9265102218a474980691eca005c37385e0802f3dec35280171661019e0088f7303aa3acc0334049817a001471e80151ede01440088f73001e012474980891a8a02a40578f712726031a057c2bf000612ac2949051088600d491c8f6d0c820b4c7bd40a99a8a3dbc002800f1eee067422b89da8147062c7bb408980923a4c098806980060b1416082c71eda3d8c7bd809d235d012606082bf00223dcc00a8f6f07e2001471e80510016) (ReplayFast.packedGroup 6 0x1d542764037954a295478e8b9c804f469481a4023800e2fea005c49f0946124c14d85910016009c0f6805f004611ec04e40238946164424f800b004e07b402e803706ae0634011867512e20e1c2b4403789461644249849f004e07b402e818d0536017c0118675006e02ac88b8165024a19bc1a481290dc642d2094c75f024b1d641f491cc8157049c094847b013a1c4a01bc18d0e9a14ac2b4402389461644249849f004e07b402e818d00461c241b0852b02c20d540b440238b22124c251849f004e07b402e829b00be11ec04e86df004618ec1a64023813e02ac01b80230072049c930847481571b7c6a08974813b2fa4631829f18e1017e1708679053200ec23a806905b9017614d8faf00ba364423d82a71e7d017623d8e7c804f009c7f385292481009e02e8027024a04747708e65199a3c7a013c05d1f82327c0c6829b222e400c013805f16e202ac0b48ee11e3e0d1c1af83611f0e46cc3f28e651f4e26b4389858720cd017e02e8fc1193e0a6c28f852b013a3e9c14f829d1c023d4404c805f12310276295851f031a445c02e8c9f135a2a7c47f9008804f00ec02e8c9f031a0a6c04e851f0a56009c7d382e1053219c41a4856d0ea64702013c027193e0a6c14f829d1c023d4424181c912c10276013818d222e2dc47708f1f2366399447f814080bb063429481f1007233cc38a85688017127c1038ff31f92017404e8e050132040c00591af1ce2402c4808f2880170a6c04e8e05227a06cc0058f59053a3eac170880e813b0a6c151829f1eb24a047d5405d893e128c0f782071fe63f2414d820900ba38141518f591e5200ac0f58e71023a061c8a3405d8ce226b404e810312a607547948ee5199a39c40c3805d005646aa104c29b23fe3eac14f829d1c0a3d6402f8689005608d2103c4a3093e07bc202860a840b190432f4203a2920cf487041f18a52372a005c11d001507be14d90231f8a11ec70182a3053e3d546c88fa883db101491d41eb9c3a47da0b0c18d16b904ee1d8836e812f121c0dc82270379024609d8091256502563448469078e19f2048c09703d6024404a829101724e6c13d8dea812f025c3fc8091012a05844bb409792421fe404b8091012a4a2c32c898882c324844a2816083d707b409d81eb130107b64c081ef131219644bb409783da251c46688a3012e07c4101813b12ee292c3f94203827626cc05889b883e34a444c44097928e07c446688a3012e0254334898102761fcc34489770e2e07f69d780de83e32334451894703e249f401f898083e307c40fac8bf01bd07c601f89af03df04ec04b8095156a447a0f6d11f027507ae6d8927c82c300ac498413b931e037c38a876d1aa204ec0a4876d0e2a025c048809524c61a3c8e09377135e24a44a889b3251607b43fb413b81be1dd44c7813b02c2248209dc13b12621dd40a48689235a26040f5897683db225c33441eb8122025449941e3805629d20eec32107d507662b68555190d07363479122811f027404f80d701b23a32004c009011d072e7d78fd507a63c1a0e4c5fd081d00b6016802e83832fec3af41bb82d6179a0d2c399034906c620f8061264d06be220844300760cea0d2d2c901bd068e39f85130a8a037c9dc81a30e421d0c465903d11a61e2c2a682b51661068e5ab8b59223e234c465878b207a0ad20cbd361152106560158a8e830b00ec2608f8a825b06ac1a291a90d1204b49df867e82f71c8c49f4175818e346a0b3c1591381058638a8d5082b31c543b68d5082af052406f41538e462ab20a8c1c502c1028e66a80a2829f100420f41458c02154a09fc609049902ae09380aa82631afc9284123848615b2090c16f0479046e0fb8ace822f01148a241118d160e4a082c60104110406397814e81d70e6c2b192c880e74ddc8d68b2a803b1c8c1db8ec8803703ac595801b0cb6041420e841b0d260c9c38b865904622cc401793af1666015401b85ff1a4a097414986511096447c469878b0da620741d8880f034e12fc2e1832719aa1c5c0808359003a164439d823906ea25d42f2405599aa4ef4786401b9656196459580eb020a04442fc865b1662212c1a6861f00e6006c137826d1b063f947a280f500a602143c98833082e0fbc1f88fef25823fd200dcb2b0bf2006c08b827f00063d144ea90931bf202649ec805502b1045e69f8d9b1aaa275402987e31066105c1f783f11b4a4b046d6401b81ea006c7c28f3500a602143c98833082e0fbc1f88f8f25823e4a00dc2c3022e3d3c023801b1cb9045e022934113a901ce59585f90bda045c1bf838504f609fc7df8f3b1ae6014c36a88b5116e22f445188cf112220b488f896d15fe2d2c5bf807313c219943a883bb0772422c5c641178e0e3ed4135922f03c60ec440e807395fe01cc5bf411196561a4c32c86270ca209d413b826904f2212c1a680031b063ed47f280471cba0b0c00dc7910f26438c41982530036105a082c65b01be2ccc7a385fb064e1c5c082801d0e76413c51c91910d72243420e8d84820b00fc32c83951662170c32881018e421d0c465903d11a61e2c5188b2d1b3a1a8c68d89bd1e4e168c78c82c505e6133c4a0893d070103ae59580cd8cb2196c3288b3115922b1c88f8db911a61e2c2c886a30462287c78c8f27157612fc2e38e091589031e2f786a311c62394473888f1122)) (q (ReplayFast.packedGroup 6 0x1ee38b87150409004e06e807b00261d742cb919320da383403d80130eba41b42cb91930912414438b8719002e070203dc27b190209ec00d844f190a006c225827b00f603dc08c85d9028331fc2418be28233004c0b7814081ef09d414d801301ee09f408c905120da188c842862903822f045e68bd104d649045e18bd9030a4f745e292690fc5070600981190c46068c009871504f61bbc4f681c102de15446d141c18b8630a438281f307a20db20d1c047008a30fa08cc10903821d6413d86ef16da405425782a907cd03de07b827b190903de13e81a302de006c38b871504f609ac07b81190cbd068e00987150aa215a40d141c18e2e1d7401041639912143c608414182c6050206ec27b01b9068e13d8c8682c72f2461487590eba1c64049817d03aa18540e0414198521d643ae8bc9012605f49a781c081bb09f45e4409385623042009c26b04fa004c18081410036024c06c80e308760b3413d80dc8127004c04990cf2311024e0a0801b04fa024c00980d503b205bc1cb81a3216a058c64241d981aa09f4009830f06021d640ec85c304ea09ec61d8bc907ce30a491c873c83b31c5413d81d883b7001c5fa40938622004e0a086550e0a024c1b6801282c709d407bc6291792000c61d80f7089e452c64087910c82438c9ee8c8a8027050400d827d04d609ec04981630c5214046428bc9000603dc227845903b632046438c7d0c8214a46458c110936004a0edc63d2635024e049814102c609540ef81db04ea09ec13e82ad0e2a07646088c3b179230a42e19266855b006c38b8e87216a05740c983f9190a10e45e48455219a31fa12ac2ff079d024e13d814118fa0a6c3ac875d01260ab41578be304fa09ac5e48c3b0c52000c16781f704aa1f8c3cf88ac82c70b2c0b181410e0a0afa165c6ff0e0a0b2c16c82d722490b2e0a0826305d6037c3ac85eb059617a2175c7170eba0084166c7010dfe3f0c39342cb82821c1429282bf84f6138a0a0c7150e2e050432f42b1979205dc61441a38abe37ea0a0c27d0231016628080590a52008a08cc27b0eba2f243778c85003611542278c7f19024b048c9848c8203157c06f40dd97920336642844f190101ce41383d7076e205c41388e32106426408083d5198a370c16880f90b460a1a00dc07302ae006a039c75b00361c5403940ad8d46280200dc02b003629ea01fc1a301b9006e599801b01be00fc5958f1b033208545958915223e234c3c588cd101a223c05680bd166100fe599801b01be1c5c3068693275e050409a401b9666006c0668119007e006c0668b330562046215ad06d12a6180484442b1864e447c46b882d00562cac02f8a7b1e3a3c6c4c88a30819b006c5958b3300ee2ccc00d80df015b02b4595401b819a0d1c306801a819b196415a8b3105622ccc06682f100390ac6599802b056a03343918b310e86232c46b903d05620ae62ef80b2856b037c2bb805e85630e5450842a1843a3cfa11fc23f0ced04b6196927a8137026c0d591a90d0e189c096841b052e0e9467d428d946e2a1c78e8b5284770a7c52841ed8ca229420d8c10f0475054675081b08167370c66284a7076e0c6c41688130f1a0f541eb8e35210603e40e3823c80bf017c0598b0680bf0544208805e82a305d405c81e3161e447c466888f0c324ea410a92a71615017e0a88b0d03c62c3c88f88d30f162334447817500be2c24a2183d9097e085436993610541078e02f8657161105d602f8b090cae02cc5838a2b161e3c740f140b3a4e2017e0a88b0d0d4602cc02f8b0e818f03f424c81ec81670ac41a38151161a250c88f881d11a60ec43c58327016628ac94183a90b2a2c2a059cdb903a626f479382c505e6126414683c080bf017c32d8b0680bf017c57a40198d4617bc1a3911f003236e44de8d6b103a234c4ea889d0f16444c3a88f27092e03f4109405f82a22c3435185ef128600ac063817514ea36740e980df00be2c3c88f8019137a3c7446982cf0f16090c793405f82a22c3435182b1005629d43b693ad0aba2c0498e80b300be104425f944314550ac61538b0f01be1db4158937d160d0ac6153865b161d0a9e0f1813500ee2c1c2fd868902a22c341538b09157a1cb43a188cb207a252422f8215121a19dc20d83431a350a9e32b8b0f0ca201dc58342a18d323964585415181be1a5432c81510cba2c3a0a8c02b131a2c1a064c1c5058a05443eb80c8853f098c71c8b7122190a4e0e280fb050d0a3640f81ec85170c5446793a70669068610481a082271c0438b87848123024408942898122277a08bc091022d0a1e04890dc850b024486a427381223baa0a3c091028d09c604882fc84bb02446e4425b812237a2129c09111850946048908e849b02448a24249812213fa123c0910705091604890de8487024470d4241812239e211ec091287908ee048863284730244474423581221e1a114c0912791089e04893e4842f02449a542138122339a108c0910efd0826048877a819302440644207812244ea0f8c091109907be04887ac83db02443d841c9812243620c3c09120e505a604890c082c3024446d40238046321a0a0c347003502b60568141043a1a545184141805629ea056c02b14f63c7488f88cd028225740568a308283223c9b08b2e8253441c5bf40ab8aba037a04ec5db01bd017e395837080bb) (q (ReplayFast.packedGroup 6 0x1c5c38a80470016197c3148093022e04668959193208d045e00d800700161c5c38a80470cbe18a404986410c92045c22b87010eba0604629811911fa11ec871867d0f22070208bc4ab00d6004c63b8cb518b603d4163811b0be61f8c8898bed109e040c23d91931956326492f84a118ce07bc0df930c8127006c00981a303aa0762005c7170e2a197c08b81210b22001c0058047002618a40919187050230ec6148c6b0c5e322c3f082e3008a03cc0e382c70dfa108c049824c8247004c0c9826d01de048c61c8c2718f6313460784a720be0582091c06b01ea048c6118c4b186e302c0e384a704a6089c0bb91bc8247048c253849f18be32bc2f9847b17e1048e07a8123184a30240e8823c824703d40e3823d18be30341638160822f0484003800b008e004c25791db0f1e12bc8ed85910dfe1c54381807b0c86048c0928117031a144208bc4af23b618a417380130e0a045c0b78a73079e26541d281bf05ba057c0f08c41185a315464f849f04e5078607a84a303c2302c11e8c0c83c3128c287823918ae231460e415f802631c46078c1f118a31ca092c38506b6045a090c0070016011c092815f0241064e37f871504da044a0afc007008e004c38b871501a2039417382df05c613942ed865f189231e462e8cb718d218a42f988a717de198c23d8cac824b011c0098715068e1f84140838506b615b42ed8c79186a31744588c1a8243004c38b8715024204946248c79186a197c136862918ba23f4871879121ee47dc0bb8c07227a306a092c71503be176c57c83ce8243004c8c38c8903be0f3a005c007008e2efc00585db17ae03dc0e387170e2a197c31480471782004c5e38bc30be609cc5db849f08f62f42005cbbf0e2e1c5432f86291782004c5e3856d0aca05bc280800b1776070c07b82811786064447e8bb9268e1f9a005c013031a057c8c3828105c6108a003c0070016011c5e08bcb00262f1c0c28629177e071407b8bc30be609cc5db8493020611ec2728bd10bb6127c5eb40f784da2f22005c1e1000e061431480470026002c09281210b86176c07b81930c5e045a07bc0130eb20fa437f870504da0dd48e6816f01ee07ac07a90f70f221e5c87187d711fa31746128c5103a6446a0f5c01318da309c62687c1181d048638a856d0aca04840c9850104da03dc0f984e520c207aa0f9c045002603a408180810f221e4c87390e30f3e07cc6368eb7181d07ce47e912d17bd07ae25583f8824b04bc00986ff0e0a07ac324862f06ea03dc09241eb8026006c08b816f03221e3c0f5844b190107ae00981f318e207ac64a41f3802607cc6368c2718f6303c25282d302c107ce03590f70f2207ac6468c2b193a129412d41eb890643dc3c9879f008a44b45f2925717b5045e38a856d0ad2176c1fc400b8e2e1c5400d81e1000e061431480130e3207ac2b4852900164c0408e854b037236ac3f080af0896046463740af802631c46478c2d21762fa2005c0070e2a07ac2b485290ada176c2e1801b03c2151400986ff03e6112c6388c8f190202bc6168c01194a0b1413681c507a605f417b81130016045a0f9c0070e2a07ac2b485290a0215b42ed81850c52004c0f9826d136a32546468c6f1856326c62982c501ea0714251884083e726d463f41eb803607840228007030a011c009816f031a0624317878f136a32042258c8d18de327461581c5050907860038185008e1c6461e801b03c231042258c3f08ee120c6218bdd093a07cc60580a917ea07ac61141f3802630e416287170e32073c92791d1204a2fd20f0c013187203d4324862f186e03bc60584c902ee308a077c715031a472a003c007030a18a402380130036068c0778bd503b331dc651844b1932120c5f68c870be609b462d40ef8036011c00981d5178e2f2c5e782c500e211245e6847709062f445db849d009603bc15190e5038a2efa0eac01b00261c543ae845708a232546388483057a2fa415185d902de08ca0d1cbc1188211446234007808e1c5c255801b000e2f046238457187e49ac1fe90cd0a02076a003c1850c92190400381a28303004c5e3845718dd001e00d81850c52004c38b8007178e31ec626845727ba31bc871848307fa43343c88be103022fe2003c185003618a438b875d000e165c21c81bd219a046422b8bc30be62eda08ccc530be62f9a003c047003611ec8c98119000e314c22b8bc2800f1d74380867d0c521c1438c806f03ee10c43f190e3109e20cc3c881c1179a2f645e883f109420824232810d03aa153420c8007122a2ee471c854a83ab1c5452f41c18e2a115c87b8c9d0ab2297c5c141a38026061432086490c522f5463b8c93196a316c03580f5058a4f742f987e32226432c5f6884f08f6464c6558c9907e21284231821303de09c42b78cb3037e306429a916a830b1c5c38a865e8233068c5e68053178103de0b78013032206345dc8bf917ee2ff44248bf2808f09dc134804718fe2f24035801318d603d438b871900060b0c11b8ea1190211dc0a080171906010414d849d0bb2439461481e119d9011e5e4804701ee322c0098c6b0e2a09a400181190036115c643818520da15942b48c830bb605bc2508c891852071c12e41859792004c6358c8b0a4214a46448c11094e0744049825c82331c5c38086ff0e2a2a6207bc07b1792320406ec44b0035) (ReplayFast.packedGroup 6 0x8400d804300261c5422a8041012231dc29085db0ac902460108007041e010c010801b08aa010400384dd00ca1b7c65a8cab0942024429a8c19058e321c13b8c4702c230ca048c0070086195497940658e2a03c2020c043000e004c3ac875d0de6479465840218036010c00386cf00261c54010811b008211542258ca118e2176c36f8565194e14941638c1500ca31044018be908f6327c25081611859019622582771901010600d811b0086001c009871501ee31bc64a85db01ea1b7c2b2856d193a1404292816f058e12946098dbb1842304c0098c6f000e1b7c64e82c7008230fc0b08c2a8083010c0208be703663d32020c75d014215ac24740218086004c38b87150e3201046518c710042176c241856d17d205bc2ec829b054645dc6204021802631c438b875d0042010c38a8ca1012215942b685010a4a05bc60a8065193e12540578c550472070c61640af84da3202032c00700261d643ae86f30036010c38b80648123001c00987590eba1bcc38b80210036010c0488c9f00cb0ffc23e8ea10216019490f80ae8123010c61685c31942001c00987590eba1bcc63880f50e2e008403586cf08c212548318f0f10b2215c1f6884f04b6118c2328c8f0ade198421b921e80831c5c8cd875d004201ac00d8043000e004c3ac844f0082045c26e81cd186204847878ca900760fb424e8091188a048c0b78177227e305a048c03b1862004c63a8043000e1b3c38b87191ece181c048921f1921048e618801318ea13cc0358043000e1b3c87b80910f221e64648882f0f06487c17384651d02181c330829918c90486618801318ea010c38b83ff08fa4334750810b1806311490f817d1d82324208bc7170036113c020804300261c542b2856d0a4a05bc0908c75182e045c65483ff08fa3a845f585af1889045e00d844f093a004c63a816f0a02045c62c8239038630c2090c043095a001c382806919a616f2020c043000e004c37f8703196231dc25684dd08ee120c07a8cab17da0104095853f203215bc1a890a282372b842cc4043800e022402140ef85460962023c7151b45010e023804317910336223801a8087010c0238bd501de2eec0c6815e808f046c0778043000e004c3ac875d0de61b3c38b86ff0e2a1c0c03584f30246011c0c0801b089e1154092919b244614e40668ca518e215b488b84990b86323c09084d2830332c40afc7590e2a1f0a023c013000e1d643ae86f301de046c091804302be32c4294818d008d057e00d8013000e1d643ae86f301de046c09180430dfe1c0c22a8125244614e40c680cc824b326429480f68247305c1fc801b24461154609412190ae0b14128411b8086001c00987590eba1bcc38a92410242046c00d40ef8086001c00987590eba1bcc00d80ef2482048c08dc60f0eb21c5408d412381de010c3ac871502432f5408dc5e90ac903de64a8c97089e2f32077c75d0026001c32a814307f24b043ac86f324461222049c2c301ee2f0a042c01309e603f45e340438a8a010a003c0070035010e2f180de800f010c049800700261c5c37f8715010a2f4c5e180fd058603bc5e6811b05022f0432f81f70c5210c42f987e30fd6444c8658bb7109e210c8c9847d179e044c5e88497089a0fd44ee90a308ca10d45ea859d0cc214045eb8569212e06345e582711775046e042913681df021489b8007010a2f4c2238bcf0e2e1c5432f864117b2126c314845317aa010c07e80931786004c1408bc101de046c11e40858086024c00380130e2e1c54279808518b2048464b8257089632c4650865f0c52321413b80ef188a305c47e90e30f22452c0bb8c308243001c042812119421144658812304ee3212091c7170e2a001c32f8629024232840498c59002613cc0218c4511fa17cc3f590e317d6210c3c8847d229632a40b783f5093a15a4280843482431c5c003809318b2010c3ae83fd23263a848858beb188a18a42f940858086024c22a844f010a314c62a9193046e488c5ef8c3718be0b1c9894085889e1154042827718fe08dc640408580860b0c22c84550126001c00987170e2a0a0432f808500ca30fc62383fd2326488c4a780ef219a2f746258c4918162fd424d81d1249d021631482c3089e116422a801309e61c5447e87e32226438c865879f0f22452c0b7808504023264320856901de32742908c13093608a464d408582de1c5c38a871923364c04896808518022fa4651817308fa15a460a8c9f0a4a445c24a8ca50426323a042c16f0e321c5c98091408087024c00380130e2e1c5463a8bc7189a13cc021879121c6006c22a844f18de31c411b92230cbe30e482f902c8087004c38b8121249623c4042914d18722f84021816f17f231ac05c82028243004c80d8c6f0e2e113c63883fd232643340de411b9776070c5df411784da3212049c0930309040e330834c812703dc003864904da011a032c95b1889011e066801a801719e41054007800e011c00987170eb21c5400d800b0cbe18a40328bc717aa2f040498bcd08922f3c320864917b22f0c47e80df0be61f8c5db884f0132040c23d8bd124be2f1416f832b0bcd024e5e08013178e1c5c3ae848300422edc06f912d09ae137c3d08b272226039c47e82e31785019638b8715008e002c32f86290036024c2558117188e115c61f926b2256140403281da822f)))) (q (q (ReplayFast.packedGroup 6 0x1fcc0fa805917362b944cd83d10536019c75c8b9c80cf447c465903d11a61e2c38e92cf1f4a26dc6f283bf077a090a032c005145101660028a2901bd011e0028a810fe600bc5cd87751d96011a02ac1f5008200bc88f8775119a232c1f088a3207a1fcc5cc8f5d1735011e7688b9c808300140208ba90d1e010e95480de808300140218b9f0082342c118804708361a4c4d18f2f005e4ebc58b8ba70d3a295c78c88b51166228c81e8f5d09b1011e0208043173e342c11880470e1e17f42ff8054808f00140238043173e1a4c313821500822e9c34e823114ae00bc9d784d7162e4d4417886c51e31011e0028043173e1a4c313821500822e9c34e823114ae00bc9d78049162e0bc478c88b511661fe481e82ab054a3d7c050828315d6123c7768dfd11d901060218b9f0bf608c452b86930d9e268c0238627012a08540208059162e1ddc024806315d61b840324063864e387c1d483ab052a069c0734059808607d45cf404780862e7c20e89a30836231c1d88043173e13640218b9f0462295c3518725124e07d458b40438086223c03380590822184430c85ed042a011c0888a5680b3019c021888f1346016452b80b928864a9c8db8109042a4b7c9268b7f034e018a02cc0590085019e0038ba680b300ac1998aa6808f08740324043916a1b3c4d180410eb6010c02c8047014202d405c847d14ae0664033834524623cbc0d4810480cf104414190ad00cb00ac553404780b20194020875b134640a42468ba700ce4e8402382951b82039a023c0410eb601640329029174e4e842468067254e295c30686cf1346011c78c8b171b82028c073870f0cbe1b0433f406780821d6c36780d100ce1bac304832d04be2b02033d09103564f0c0de4065882212fc23b89b70da6278c5d3869923da2dfa02cc00500821d6c1ec8a570332016437580650d321a8c2608b7f0262019c25f903903fa2c5a033c0410eb6268c49d90b724b2387c1d882a915d600ac58b8f17154d0196020875b13461b4c78c84bf162e24ec85b8489016a11b423482a9118d0166020875b13460d1402386d31e3212fc58b893b216e122405a846914fd011e34c86a30251010e97e80410eb6238c45a860d1346010c52b81990aae0d144638f2f07620ebc68d81ab16fe2a7434c87651e321ca458b8a8115d5010e020875b134602e40338ba7052246dc1a282e91e5e1b5494e869912f901060029377235a2e7a011c0f902d100860028d508027220409a400b81f2071c0b4400780ce0662002c00b0036008400380050026322c63582c7008632140118c810892010413c86cf1876200c0a04023800a010c6428107002631ac0038c8b0046008438a84ab04f209bc61d8003008e4214836843d10f218a464183ed11fa12843f1884f08c615bc0098c6b004215143ac8c290bce09cc0df85c0808f004c6358c3b000a0084137800303ee05bc2a280070e021bfc38287150eba1c0c280886d00b2304429e86e9230e31f40ef930d0cfe0adc6308135053a2912021c01b004211342298c81023231fa011c0210a8a00143ac87150aaa15442808ccb00450086003800500ca09e413f80210316011c1378c8b000614a4021863119010196010806500d2001c00987590eba010404e86f28083001c020406580d21d74032894f0afa176c24440698e2e1c54034865f000e1d64009807b839a037a034c629000a09e4003801304fe09bc61d8c8b182232246358003094e07441398c288087001400993d9187631ac00185f317c5010600286ff0e2a09bc0894021800a09fc6434007800e002e13f8004800f037c00d801318d6002c64280fd000e001438b87150cbe09bc13c86290c82000c61d8c81058617cc0fb8497089a2f8c0e48c8727b2062c61481c31821002e0028007002631ac38b8715003609e403d865f187632041378629000617cc47e8be302821fac9ec847b07de11244218c83190e12742ed818b02c610d2003c4dd0eb2001c0058c810c8226ea005c013000a006c6358c8501fa1b3c2e187170eba01c424b844718fe016c20f8d5918520ffc269848d10ae1f7412d8c7c800f3214643800b000e3202005d22318fe114c00d4007889a006a002c02101be001400d800b08a2116400384dd19410086002801b0016037c00384dd00261d643ae86f32446095a005c0070112001400d800700261d643ae86f317a611342298bcf24462f32002c021179200845ea80430e2a02445e7801b000a2f342238bd30bb615942928bbb000e1b7c5ec84a500262f1c163856d02de14040c88bbf03622ee2002c02117aa010c38b919b000a2eec8cf913e800b1c5c0108bd501222f3c0388013178e001c3ac875d0082002c241806108fa1bcc5e9841f010a44dc0498bc117a212540098bc70086001c36787010eba02bc0348bc50d063a04002878304e22f2a034c03b0086001c36787010e0a0b840348cd3053221c45df85c3038608d2057c043000e1b3c009875d053627dc15b8169037e2552005c02100262f1c00386cf176e002c5ec82c7100644dc5e0400b976e1c5c0098bc7000e1b3c3ae86df091a0ffc75081511782200c16182c11786002c5e240418caa001a010c04300261c5c0108041012231dc64c919307fa47d45f690cd1d42306460280ef188d0246021800700261d643ae852100ca176c92086f28083) (q (ReplayFast.packedGroup 6 0x1483e4109800a4d4a082c005168103f600292cc81ef00144b840f5800a24e2078c0050e6d03be002898281cf00148e040d1800a0f7a05fc005275d02f600292ca8167001490340b1800a4aa2057c00509f1028e0028b9681430014278409d800a1cc204dc00520b50256002875e8127001438940899bee2b5a009c0890026037c00285750269022600982310126447c469878b01122b5c51080df0aee0a9c8e1865115a50226009911f119640f406f86930bf619dc4868577054e370c34c80891975024e32c801380ee004a034c31b076e233446588d7101a40f440a882d0166370c66281530f120f5c35886b3225207441778286802701a4015805f151a04d4009800501be2b4451e92cb0e460edc4828b7680272b44009845e81234fe400e406981be019e00287f30eea1d7c446868916ee3b2c5ba4065800a025c9d7404381be007e002888c803b007400f8005003a1dbc9bb91ad16bd0106276801a803f078c015801f0082010c550404180ca019c0cc40378712037a00fc037003e01a40208b65015a2d82020c0df00860104527801d0eda0216002937680d3195c00e4067803a1a240ab4065803a1a5c0ab40438cb60072020c159003900de00e865b16bd007e32e801d800a007c00e814d000a00743428042803f001400e847901bd007600f8231006e007c020801d223e2334451888f00562a4403291c9154100de00f8041003a447c46688a3111e1c7401b8ba5126e2e7201bc041003e007488f88d30f162334406888f006e2e6c78d82150179011e13187390d6d00de020911f003e1c74465903d11a61e2c7d289b7259e0ba425f83b10279007e020801d006e019c00f804714a602147d240478082011c78e8b111b6a2e6a00fc069003a00dc020801f01223e9200fc041008e04d488f88d7105a23343fc8b1514a63e3400f90348123010438e8047003a04d488f88cd101a019c01b88cb207a228c04282f1162a0cd496783270df20ec436183a8810b010438e8047026a447c465903d11a61e2c46688a3145a249452982ed05ea4b3c4db8f69064e0ec41dd84990b8e09247ae83ab0a0208ea034c041006e0074023911f119640f4469878b119a228c38e80690ca2006c0428a2d124a294c5318a5105da0bd49678f690986079469583bb04910216178829d162a24445894069808226f47d286511741019e01b8041008e00740158a77152236d450a4065832e2a8201bc03700562a9201bc0df008e010400e8331006e2e9409a911f119640f4469889d119a228c1a385c30ca2006c5d185a11d3a24443558d6f1d36127c8bf881d03a622142d3401d808200ac00e8065006e01944d0830900cd004e10a801280cf019400e8b9d00ee0102032c04100ca01dc023804100ca019c78e8069145a25341844069808201940338f1d223e232c81e88d30f16235c042822104320ae40348a23124a006452883270122207436983590daa0ec41dc83bb01fa12642e383ab0492140414f4091800a180439c83270e26139c131911f119a223c38e86990d4e1aa432684210036104c04983b112363b2417a809081270c9c39c826306ea0eac298829e8123447c46588690e3a1d842e28d4d038e0924143854d028e145a034c0650082019c88f88d30f162334406888f00d202f2033c041223e232c81e802b008e29dc048809314de2aa42ef869900cd024e048802b126a0c22048c005008e00ac53b8041223e235c41688d30f161c7450a82f12386241478c878915460ec434c8a6f0c02098c19387390e2619348ba83750a621bda032c01d133a010488f88cb11ae40f4048830900c902460028041223e235c41688d30f16011c5888a4f05e23e341598d89238640e43c483b107720eec3b086990d4e2e6407d8ae51c4e18040c3873904c60c9c13d8f6b0e26193466987e8810b010400e845f1e362674572911f051623343fd8829101a0cd418c8309149e40d49768f8c80d30854344806900820074015911f11a602140488f1b16bd02463c58aa1061a2852042c02b003a0214344808f06110216020807715ca117c550406980820074015804716223c6c53b401d803a011c02f401d96ca0214116821500820074034871d0186001402086870bf608fc7a382311446447c466880d066a0c9c37c89830ca2291c52888af0035021602086870bf608fc7a382310ca2243420d911f11ae20b4042837314a102161a18f8c80d308c40158a15223e234c3c58f190ca21a8c551401d868e010434385fb047e08c40158047076e01a44cf8aa514aa05ec00e882911ca0bbc1eb8dc3198a071c34c84a7048232ec3eb8085042a2434044c09b1ca1021652e8df702f2173498240698082007402083b7243a08c417881ec80cf3964551406595ca011c58881dd0bbe02cc55040598f3e081a02ac7f306fe433c06f877526924a641e491890762135c9b4891a808f0104023805500b20f0c3f94059808201640238055060e07d46e7881d076248a406f4059808e01541838ef080ab07d4020805501622e6488f88d30f1601945ca8059173a36e42e38f2680b30014724805583ea00ac020871d00aa447c18c8327119a234c46587f3101a228c44e903d13362b945508b991b9e2e6c2fa89111c5e3a6c05f909b08be18d40fc811507f6013c28488630421011e0fa804100b2011c00280411502) (ReplayFast.packedGroup 6 0x69c0d58007074a02bc04880550d1600a498d9167002102be92680df07b6001c1d281a7015e4c6c9cd40af81be1a540338007079608c4009924d01be0f6c1d281a700521a5c05c8021057602bc1c5821509221184208939e800f03bc941809101be1a541188013000e019a077d24d01d6037c1ed8327074e03bc02f80890ae24db49ff40ef81be08c41908093249a0e9c193831907b6004c07788e50236024470c869900be370c044411b8be20aec10a8335101621ec394808881df0c84049924d074e0c6418a890f0669030e06180ef007d03c608d801c802300449bd40ef81de03c48c04147828e3fc200ec0eb0039034667b8eb102723ab202ec39900564d2494c805d01a1055e06e8f0712163ab20a9ccdd01ba395201ac0c3006905466f98fb105463d020a6ceaf02e23c220a3cff90af23b7a0a0c4cb16f61392039c9c7063627d44eb909b101a01ca00dc45d003504fe214801a827b113c00d413988a2006a09ac455003501fe03f801a80fb01f400d413188ae006a095c449003504a62a7801a824b10ac00d41238ade16f200ec587003904862c4801c8237119c00e411988de007208bc47100390416239801c81f711ac00e40f58b560072078c5b3003903be2da801c81d706b400e40c989f60072063c4fd0039030e27a801c818310048664073876e01ca05ec3b7204102de32880a28027004c5bc40b5802627c2051c01316fd024e0098a948123004c5c1408980262b62034c0131489019e0098b8480c7004c4c54047802606648d68b78807f161400e401f9c2a007200cc3270125004e00c82310025006606f80130d2a447c05a801916ee25e4023805f0026234c46588d70f1640f415c8ad1007e007c5ba83b11f4a26dc17484bf0279011e06f83db0025007e88f88cb207a006438e8013259e207490e8b750d3239645b9401381be007c023805f0aee007c328804700be007c32c8b19103a0ec40318a030025018e00f8659163220741d8804724ea017a023c01f0cb20f440238135223e233446988cb11461e2c81e80690e1a17e458c835900ce018c5be8b810b620072034c01f0ca2447c465903d11a61e2c44e88cd07a204d438e8b1906b2018c00e806716fa2e0419385f501460de431a4067903a0eec1dc8359223e234c3c5889d119a228c1e88135068e1c7478c92770da6247451f8a41018e17d46b7922d0ccd018e451857300c63c6451f939d1481018e5be92951701011e00f8f470cb2011c033821500c6243434886870bf608fc09f80ef0836194400d90a5119621a4469878b0e3a08ac00e8069011228fc1a1890481131a8c44a8f19146d01a65be889516b1019e031801b214a232c43488d30f16233440687f9003e1a1c2fd823f1e8e02d438e8d87066a04bc37c831900d202dc077865100ce2df444a809080d3006c00f86870bf608fc7a3871d018202dc077865100ce22bc51f4063803e02d438e8013042a37dc04480c31441011e00f8659008e006c00f86870bf608fc7a3871d0a9a018c88f88d30f1601a410a8651121a1a4409f80ef146e2d548e18b5880d3447c466880d003e1a1c2fd823f1e8e02d419a831900ce02dc0774067803e28dc0618b5880c7007c56b801300c62882023c0b5068e0f94009401f816a006451e89730e3a019c583801f15a2037c2e180690e85007e06f911f11ae20b400c8067160e28f400f881d07aa3e3434c82e916ee1dc40e6401f816a006451e911f119a2034023812f0672086c19b86fb00ce2c1c46b882d119640f419388d30f1621dc3fc871d12e60ec41dc83bb0c360eac1d4801d033e0a0c00f904516ee0acc81c928b01f60164052404780ce447c00c8b0711ae20b451e832711a61e2c4bc801f16ee0bc47c68f1923863e941d8869916e62dd402389ff0c0203c4111406781be1da403340b7852e34ca05ac0df005602d41188a1300862a4c05b8a910d3a3e9440e82e905e20ec4914805e816f00ac0218a93016a08c4509857702ea0bc44de8651032902d600c877c80ef03e40644065a34e0072031c21501850066032911f119a20344478019016e006406f869500ee019478d821500c6447c469878b05764ca400c869705d20abc24884bf0db62e02057c32725d63bb48c181e721561dda03bd11f119a228c2f8801900ca3c6c10a888f09b50196015911f119a223c0318197042a228c54880190be2136a031c077003201568a8803f9f9a0c2201ac5830039006602a80df033200d400c8077223e2334447802b0c1a1cec01f80498d124544193804900c6135c2348104807f021419391510822186430882150bda04fc05780ef1a0202d482489b52742018a01ac029007e01dc481802b003a447c465903d007e18341468f4b0d32130401f8327223e232c81e803521660ec41d482950d12183414688cd10ee01940cf81a70af6118446380b5071500d6306803480cb0c9c1d583b1223e232c81e860d216600d62cd828c8033066403b802901be13a405e85c300be05bc88f832706f6234c46b878b105a01945098a431e36006410a8a3f027204fc131873923f6011c30180f50069019638e8f1d152624b478c82b3120a40e416986a7052501760d2801b219e03ac032929926920e34028805d05b2079a089ca83007904461d79091026d042e7f18fdd0af23b6a02ec76d0bd2017432b92f4800b))) (q (ReplayFast.packedGroup 6 0x134004806703e207bc3c884b51d5e062c0c48d7d1cae47dc784403584d20066003865d000e012c02680150ac20064125803d0502195c01a924108863fec06c80e501a6014201ac007003200f432b8f411afa011401a81f700723c2201ec27d00790146071831716321a2c15a403d800e0054026818b1d5e063c72b810f1e82013c78481c3006a3fc400c81f700de15847d882c301f2195c8638fe926724bd42208ffb205e0fb412240399afa3fc47f483f5093a002407980810f22438c41780a708ca040c7fd4035800e013400a856120da3fa47a0801903ee092c01780351f620a040c58eaf1e12070c07c82891ff60d344b788f30cc23f5c73d8fa0806b001c025804d002a15848368fe9001209f46be804108fa37cc2ec922b05361e4416d90e3014e3fea00cc00304de001c7a08015001235f4035874904d6195c32d8fb1065e43dc3c88793105e1e7c01a8fe90082466c8bd912d1be60264030847d090e00f40a78ff107da100c24e846500320b9481b869a806b001c02680150ac24ce483681af01fa3fec7f88261041a0d8c163926d1d5e073c7eb4015800e195c7fb804d00a24b0400a8d7d02623f7c2dd821f096e00d40a3800704ca1d6c573848c802b012c028826f000609e47a08069068e0054221844101c62dec01c816d0a39005600380512582013413280150eb60234045805b00ee3fec58c867d011e46a40ad814480d3001c028804d0cba0234045805b00ee3fec03c821f00d22c6203cc00700b601dc7fd82d112461f9c83a807901c603640fb806f25823fc4026865b1d8a46643ad8fdf07e2014c58c81a112a604348d44079809a002422180790a0205740df81551d5d01de25c86ca80d30134960806909821102034c0071b423b1202dc0072582013406b80e101ca110c21f8ec508121d6c4a9834d16323fea028c0071fee3fa409c812b1afa3f7c13e8fb100a2196c137827908fa000c7a08ff100ee016c4ea80691fae0b9c16f8ffb1f421a6c31888a680b7001c7f48ff7027235f432d826f04f23d040958fdf08fa3fc403b80e501c2000c0fb919b04fa3ec402d83471e12407c048816d0e6602cc38885390127048c07590c4812303e40018eaf0a3a070c17382891ff501de0258091068e12747fb81391afa09f47d880030586002478480f900ee3abc28e85071b760f3c0eb8ede80ef012c24e80710012108c03b8fd68123012c0038ff7027235f40958fdf04fa3ec4001805b13aa1f9c83a80691fae3c248808eaf08461cd419380b280d30b0c034808981f23c22034d11313ba019e0e28f0880a3001c7fb81391afa197413e8ded1be63ec403882791e8205441378003058607dc2f990931246029c09f8ffb069a198402882e105ce3e847eb81ff076a1fb2028c04b068e000c16186cb25862dec7fc8fd703a643a41e98f08809b001c0268ff7005e01447f48139025635f47ef93d901b609f46f9865d04de09e43368fb100063d0418f8ffa80a300ac03380511af9019e003802f258201347fb800902623f7c2dd821f07fa488c06980e3096e32e400a8ffb1ff23c2416a85cd064a0e42026c00701be1db42f480670b863c240268e57001200ac32d919b22f644fc9728eaf20d2070c7a081fb24ce37cc9ec8d7c80cf001c06f802f0eda17a497a804d271a0102026c0070056015c3a4804d0cb6195c960848b09121a24002854a809b00ac7f4807100ae3f7c02093d900ce362c13c827d1be609bc7848eaf01d23d040a88fb1009a000c0e182c30be604fc87240579a024c0400387490c3a0282004cf09005600246be816f030605f45a48ff71cae02a4020852906ce038c6e8843c801300ac034814d1cae015c0b7900d023e0022034c00700d202ac015816f00ce2dc49ec81b480d300ac784816f1fee05e40bf8eaf1cae019e08e900c80c70e1c003405d843e421472981351cad016679f8f3d01ba34c202ac65b000d012e06f805d000d012666e813d1ca9009e013810a808f26fc10e89ce807f35d47ec813902623f5410f8fd2804f241c06e80268063072c0958820805f195c0034029828e241c09e80279fda3b742bc8fe6803f007c6bb813d1fb5007e06681351af100760a98e52802703ac01f401186361ca45de400780221d6c0038689008d004600380690056024c00e80670022028c06f80bf00be007c009821d0dc20224193873900520ec41d48283206a009c3fd86f9111606645c580488053001c0348013043a0bc41ea8827111e20340cc8ea50091007e05b8011800e01a400e806700c6004439286a301be02fc02f82f1045e3d6c04483b107760ee419383a905061b5480288b511661fe481e82a52516367402580ed014a167c02c401d8162037a008c0eb0022027c06580d501ae0364014801d017e4602008c01f025a004401780c7022500be08c8120803f001c00f870d0e1e1c1c04e401f803e00bc018801d02421c4408883aa8063007c0178007006200fc7c18a8300aa0ebc07d8f2e80ab424407d930d1f3900c60038711075e420478686eb1cb6004a017c0f501e1007e04a8007005e015400f8117003a048425d803080ab3a441d783ad0e1e2a2200fc007005e004409681b9036e2a0c67d8f2f007a0ebc00f80c7023a13a409b8e4d03be048405a80ff0cf60284291835d1a31004606481050241001e06f83db249a) (q (ReplayFast.packedGroup 6 0x169a00ec3b70636420c40c882907aa0ba45bb808300f5006e66d8e191c260a44050870f230500063518001001b0154021806080030c6c35186b30e4a0edc00d806d0002003405d835314ba206411288290fbe20141ea401b8d46007c00e8067076e0c6c35886b30e4a002c8418ab70c5a093c3188143004616440e88017104e20a440688c1108e0cdc71a84e7022a013c112853d0fb6151487381f1042e2d3c03f83f30035005e1eb801707a9007e18d86b10d461acc3928043003d008e83d801727fd007e02a8007076e26c4505800b21310076021805517250066351804316b1005e0e1802280171e3440c88eb10521d9c1eb800b07a900462f7831b076e1c94008834f010e071c40d8819113a20a431c83d500e2008a001c06b0005005613d8002801f09dc0014009808a000a003c02d0005001603180038086037c02a802f011a00ac02f8003151a2a4c0ca8a870d460f342f781250ea2184c44c8891042a223c45b94351e3210441ec8a128007000c06f80770041000e06f805f00aa00bc0018081000a27ac4f789e9015a2702002c0df00be0154017808d0b86005c0028a3f147a290c51b891d0bde04943a88b51113e22442d2859b0b4620b445b908b26322194103400581be00bc0468009001e01f400a800500ba012401d801c800b001c03b8055005e000c04080690056152c0738004802b037c004800f0012015401781bd000e000c0468069064e03f404085c30056015c00f80410592176c0ab8014802f037c02a802f011a000c0408029002e4f6413e82790fde00641bc8b770542290a00cc12f00be00bc04680030102009c0b8801905e23a7c5b881b4803304bc0468003010228fc51b81b5024a2dc400c401781be00bc0468003001e28fc51b8025024a35e2007c0df002e017c02a802f011a0bc46b1827504d600d404a8d310886003c10e8b72802f0154017808d00560de45bb8a431af2087422080171a6100a6046802f079a017c02a80030a8a05f40b9802706f22df45bb8a4316b20874199882710d6184c28c83d6804f017c02a802f004e1a8c5b98a3f06664342013c08d000e017c001808100d2401451f813b1c15001e021800300aa001c019810116ba14942948031005e00a40b291c5024e466c02080f7212a0194013847b036900a60178003006e0154003803302022d74292852900f200c407080cf01c642d4020917b04ce030c014809907fe4b4408480908067000c019808101bd00ce7cc8006806300cc00180070316400200ccead1e0e05c472a400781be000c00c802b0102025c0034019805e02340018019004b01dc84289ba803301dc01080030102002400c8ce100aa010c02084bf004a282c02d809d2042270a012c0030102002400c8ce1008600c401289ca8063000c04089ee804b000c0408009003233840178041097e009402680bd13890096004801919c2000c040802b138e390c4e04019800600bc0048055008601042ed84bf2192023404080770b8600ac80e80150032392c0128109099a016402981571af233dc287805f16aa0f341bc8acb076e052a012c34d16323ad200cc003010200ac80e812f011a01dc2e189c70042028c2668059043a01cc0234015811a000c04091a11d563f6c7f1850f16aa27d44f189f88013000c04093d900560f12001c02500be010c001808f0012012c03b803d011a027c38580148007023c0048055005e010c0018067011a42d400c847720b2466c01f8165006214e425680928063015427b80c1051e067200cc00301121d6c021808f00120234017808b0062034c25484ad068236dc207801924b100c6047800900863d0c01880a6811712ac9608f90807f019c4d490610a75000e0478009007e041c021808b20c200bc84280030062029c240809a814f3f4c7d683d31e09022e04f80de807f023c0048043007e066c053809f216900fe0018821011600fc0b58547013f01dc2f3403f9042023c004802f210a072c09c803100aa346401f85071d5233ba01fcb5513c627d2001c27d05d2023c004804304d602a47a18493011e002402190b51aa623dc68c802f210a4324045803f01a2000c04f81cf096a0b3c0f781e9204d02a60478009005e421404580770bce16440cd81bb1a3200fc06880030696506c4e8408b81be00bc046804306f2010c046808f001200bc8428ad700ee00f4385805f1fd62d64046812913de022c1db8fd5002b077c00a4099a3360ffc75d828f0501023e25f808f01bd00ee24180088067023406f40258132037a00cc03b0066009400c40a7805a354a052c07701bd012e025814080e7012c03940078292001a051c167000d0286025931a80eb012c03a409f80961ffa04ec04b278102663dc8006812b012c16d4091809618f2047d01f000d023665c8006811737fc0034089a6ae001a040c563000d01e62ae800680ef1db4003406b8e96001a034c735000d019e399800680bf012c02f406180962c6a02dc04b13ad01460258b20809b012c4ec40458eaa001a01ec757000d00e60258a2e806f1d3c0034035809620c2016c39d000d0066463802c802b012c5bd87fc8013001c00480370099002600c8279000e00d40048019009a00542b0802b0e9e195c32d8443008245ec0108f66806b09d400c40098096124c7d8800916f63f5a004c089006a000c161806f002a) (ReplayFast.packedGroup 4 0x158055005e0004001800713d5000e000805f000600145698adb0086017c0008ad3076e2dcc0018b7d16323c5c0998a3e80030014021800915ae002c001805f00022b6a004c009001700040528055000a001c001807513d2087401089c08013029400280030012000402f8a0100422b6c510400980be003c00a8055000a2b4499480c51479000e0178055000a029402f800914e2000c55780c500422862004c0a50109000600280010d46010c56b4001800200ac35180431525000e02a80431565000635886a30d661c9418d80010bde0034004800300260edc008806f00162adc0a18023002e164441388c109ce142c29e8018802700341a386ab0d461a6402180510072003c00d400d9c860006351800d00aa0c6c35187250d3200743168025113600049ff859109ce004a000c0010d321c9435986a30d62007401283151c6a086c037862d049e007c55b831b1136139c84d802720f61644009c5710025009e0e19129048e094a012c7250d661ac4000806f0c5a093c00f8ab7076e20a447283d707aa331417781c706361724012909b101621ec2858571049100960b88286803f0edc18d88170f1a206440688c111d620a471a909b022a33141eb83d50436071c1778241048a21fc27584ef0b92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39625 : (runProg 6 (evenMask 217) (s39625,get4 s39625 0) p39625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h63 h64 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,Z7769,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z4885,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6142,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z7016,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z162 u20 20),Z3752,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5358 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1962 102),(R Z6542 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2769 u125 125),(R (R Z7192 u28 28) u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3982,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z5608 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2189,Z6760,Z2189,Z2189⟩,⟨(R u121 Z2951 121),(R Z7439 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,(R (R Z4575 u42 42) u106 106),Z561,Z561⟩,⟨Z1426,(R (R Z5783 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2336,(R Z6845 u28 28),Z2336,Z2336⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3611,Z7814,(R u65 Z20 65)⟩,⟨Z884,(R (R Z5212 u42 42) u106 106),Z884,Z884⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨Z2596,Z7063,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3801,Z247,Z247⟩,⟨Z1082,Z5391,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6634,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2829,Z7240,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4215 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5647,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2220,(R Z6787 u80 80),Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R Z7469 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4640,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1484 93),Z5828,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 Z2417 63),Z6865,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3375,(R Z7647 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R Z5273 u42 42) u106 106),Z907,Z907⟩,⟨(R Z1815 u100 100),Z6374,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2645 116),Z7100,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6720,Z2035,Z2035⟩,⟨Z2864,Z7272,Z2864,Z2864⟩⟩,⟨⟨(R Z490 u106 106),(R Z4423 u100 100),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1337 u94 94),(R Z5684 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,Z6806,Z2240,Z2240⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7526 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4774 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u29 29),Z5974,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2453 u127 127),Z6894,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,Z7712,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z6454 u28 28),Z1871,Z1871⟩,⟨Z2719,Z7148,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5479,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2072 102),Z6740,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u116 Z2911 116),Z7377,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z535,(R Z4478 u100 100),Z535,Z535⟩,⟨Z1377,(R (R Z5763 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2278,Z6826,Z2278,Z2278⟩,⟨(R u63 Z3231 63),Z7563,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z764,(R Z4847 u100 100),Z764,Z764⟩,⟨Z1650,Z6058,Z1650,Z1650⟩,⟨Z2497,Z6958,Z2497,Z2497⟩,⟨Z3498,(R Z7744 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7779,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4890,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z6174 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z7033,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3762,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1049 u29 29),(R (R Z5374 u42 42) u106 106),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6558 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7198 u80 80),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4014,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R (R Z5612 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2200,(R Z6769 u28 28),Z2200,Z2200⟩,⟨(R u121 Z2956 121),(R (R Z7448 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z576,(R (R Z4579 u42 42) u106 106),Z576,Z576⟩,⟨Z1430,Z5790,Z1430,Z1430⟩,⟨(R (R Z2346 u110 110) u125 125),Z6850,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3333,Z7613,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,Z7827,(R u65 Z24 65)⟩,⟨(R u84 Z891 84),(R Z5235 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,(R (R Z6310 u28 28) u80 80),Z1771,Z1771⟩,⟨Z2613,(R (R Z7072 u28 28) u80 80),Z2613,Z2613⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3808,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5399,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z6654,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2834 63),(R Z7248 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5665 u42 42) u100 100) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R Z6792 u80 80),Z2224,Z2224⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7475 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u78 Z629 78),Z4662,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5835,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2428,Z6870,Z2428,Z2428⟩,⟨Z3382,Z7669,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5278,Z915,Z915⟩,⟨Z1820,Z6390,Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z7113,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5452 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,Z6725,Z2048,Z2048⟩,⟨(R Z2875 u127 127),Z7278,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4432 u42 42) u106 106),Z499,Z499⟩,⟨Z1355,(R Z5702 u100 100),Z1355,Z1355⟩,⟨Z2248,Z6810,Z2248,Z2248⟩,⟨(R u116 Z3105 116),Z7539,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4800,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R Z5990 u28 28),Z1585,Z1585⟩,⟨(R u46 Z2458 46),Z6910,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3443,Z7719,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5310,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1900 102),Z6482,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7154,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,⟨Z1182,Z5485,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2916 116),(R Z7400 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z543,(R Z4486 u100 100),Z543,Z543⟩,⟨Z1386,(R (R Z5768 u42 42) u106 106),Z1386,Z1386⟩,⟨(R (R Z2292 u100 100) u106 106),Z6832,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7584,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z778,(R (R Z4862 u42 42) u106 106),Z778,Z778⟩,⟨(R (R Z1656 u80 80) u94 94),Z6074,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6968,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z7797,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5196 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7042,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R (R Z5378 u42 42) u106 106),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6582,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z2813 126),Z7211,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4038,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),Z5626,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2209,Z6774,Z2209,Z2209⟩,⟨(R u121 Z2963 121),(R Z7454 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z588,(R (R Z4584 u42 42) u106 106),Z588,Z588⟩,⟨(R u84 Z1434 84),Z5797,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z6856,Z2401,Z2401⟩,⟨Z3351,Z7619,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7843,(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z5248 u42 42) u100 100) u106 106),Z897,Z897⟩,⟨Z1789,(R Z6330 u80 80),Z1789,Z1789⟩,⟨Z2632,(R Z7078 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z289 102),Z3825,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1108,Z5404,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6674,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2842 63),(R Z7253 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4275 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1288,(R (R (R Z5669 u42 42) u100 100) u106 106),Z1288,Z1288⟩,⟨Z2230,(R Z6796 u28 28),Z2230,Z2230⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4681,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,Z5864,Z1553,Z1553⟩,⟨Z2434,Z6875,Z2434,Z2434⟩,⟨Z3388,(R Z7692 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,Z5287,Z935,Z935⟩,⟨Z1827,Z6414,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7123,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5467 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),Z6731,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2888,Z7287,Z2888,Z2888⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨(R Z1364 u28 28),(R (R Z5754 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2252,Z6814,Z2252,Z2252⟩,⟨(R u116 Z3115 116),Z7546,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4808,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u46 Z2465 46),(R Z6933 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3469,Z7731,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3725,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5321,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,Z6506,Z1911,Z1911⟩,⟨Z2749,Z7159,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3935 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5501,Z1197,Z1197⟩,⟨(R u57 Z2102 57),Z6750,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2924,(R Z7412 u80 80),Z2924,Z2924⟩⟩,⟨⟨Z547,(R (R Z4562 u42 42) u106 106),Z547,Z547⟩,⟨Z1391,(R (R Z5772 u42 42) u106 106),Z1391,Z1391⟩,⟨(R u46 Z2296 46),Z6836,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u126 Z3304 126),(R Z7590 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z783,(R (R Z4866 u42 42) u106 106),Z783,Z783⟩,⟨(R u1 Z1666 1),Z6098,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6994 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7754 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z7804,(R u1 Z16 1)⟩,⟨Z873,Z5202,Z873,Z873⟩,⟨(R (R Z1737 u38 38) u42 42),Z6218,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7048,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z5383,Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z6614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,Z7222,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z401 1),Z4191,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1235,Z5639,Z1235,Z1235⟩,⟨Z2214,(R (R Z6783 u28 28) u80 80),Z2214,Z2214⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7463 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z596,Z4614,Z596,Z596⟩,⟨(R u84 Z1438 84),Z5823,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2409 63),Z6860,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3357,Z7629,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R (R Z5269 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,Z6358,Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z7090,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3829,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1126 u94 94),Z5412,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z6713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,Z7265,Z2854,Z2854⟩⟩,⟨⟨(R u78 Z477 78),Z4303,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5675 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2236,Z6801,Z2236,Z2236⟩,⟨(R u121 Z3059 121),Z7518,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),Z4711,(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1562 63),Z5958,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2449,Z6884,Z2449,Z2449⟩,⟨Z3417,Z7707,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z5293,Z943,Z943⟩,⟨Z1836,Z6430,Z1836,Z1836⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7138,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5471 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2059 102),Z6735,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7322 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z522,(R (R (R Z4474 u42 42) u100 100) u106 106),Z522,Z522⟩,⟨Z1372,(R (R Z5758 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2262,Z6821,Z2262,Z2262⟩,⟨(R u126 Z3200 126),Z7553,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4833,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z6941 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3475,(R Z7737 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3739,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5346,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1953 102),Z6522,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2761,Z7167,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z5593 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),Z6755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R Z7418 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z553,(R (R Z4568 u42 42) u106 106),Z553,Z553⟩,⟨(R u84 Z1422 84),(R (R Z5777 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),Z4873,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1675 1),Z6126,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z7000 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,(R Z7760 u28 28),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7776,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),Z4886,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z6150,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7018,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z163,Z3754,Z163,Z163⟩,⟨Z1023,(R Z5359 u100 100),Z1023,Z1023⟩,⟨(R u102 Z1963 102),(R Z6546 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2770 u125 125),(R Z7194 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3998,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R (R Z5609 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2194,Z6761,Z2194,Z2194⟩,⟨(R u121 Z2952 121),(R Z7440 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,(R (R Z4576 u42 42) u106 106),Z564,Z564⟩,⟨Z1427,(R (R Z5784 u42 42) u106 106),Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3326,Z7609,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3613,Z7819,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z5214,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1767,(R Z6294 u80 80),Z1767,Z1767⟩,⟨(R u116 Z2598 116),(R Z7068 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3803,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1088,Z5392,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2830 63),Z7241,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5650,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z6788 u80 80),Z2221,Z2221⟩,⟨(R u57 Z3022 57),(R Z7470 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4644,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u93 Z1485 93),Z5829,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 Z2418 63),Z6866,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3376,Z7660,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z5274 u42 42) u106 106),Z908,Z908⟩,⟨(R Z1816 u100 100),Z6378,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2646 116),Z7102,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5445 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z6721 u28 28),Z2036,Z2036⟩,⟨(R Z2872 u127 127),Z7273,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4429 u42 42) u106 106),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z5696 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7527 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1580 93),Z5978,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,⟨Z3428,Z7713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z5304,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z6466,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2735,Z7149,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z3882,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,Z6741,Z2076,Z2076⟩,⟨Z2912,Z7379,Z2912,Z2912⟩⟩,⟨⟨Z538,(R Z4479 u100 100),Z538,Z538⟩,⟨Z1378,(R (R Z5764 u42 42) u106 106),Z1378,Z1378⟩,⟨Z2287,(R Z6829 u28 28),Z2287,Z2287⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7568 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4859 u42 42) u106 106),Z768,Z768⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6062 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2501 u110 110),(R Z6961 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3500,(R Z7745 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7783,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4891,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z6178,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,(R Z7038 u80 80),Z2556,Z2556⟩⟩,⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1051 93),(R (R Z5375 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6566 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z2807 126),Z7207,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4022,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1221 84),(R (R Z5613 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,Z6771,Z2202,Z2202⟩,⟨(R u121 Z2957 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z581,(R (R Z4581 u42 42) u106 106),Z581,Z581⟩,⟨(R u84 Z1431 84),Z5792,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),Z6851,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3335,Z7614,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,Z7829,(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R Z5237 u42 42) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,(R Z6318 u80 80),Z1773,Z1773⟩,⟨Z2625,(R Z7074 u80 80),Z2625,Z2625⟩⟩,⟨⟨(R u102 Z286 102),Z3809,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5400,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6658,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2836 63),(R Z7249 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5666 u42 42) u100 100) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z6793,Z2225,Z2225⟩,⟨(R u57 Z3032 57),(R Z7479 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4665,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5839,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2429,Z6871,Z2429,Z2429⟩,⟨Z3384,Z7674,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5281,Z917,Z917⟩,⟨Z1822,Z6398,Z1822,Z1822⟩,⟨Z2651,Z7120,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5464 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,Z6727,Z2049,Z2049⟩,⟨(R Z2876 u127 127),Z7279,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z500,Z4434,Z500,Z500⟩,⟨Z1358,(R Z5703 u100 100),Z1358,Z1358⟩,⟨Z2249,Z6811,Z2249,Z2249⟩,⟨(R u116 Z3106 116),Z7541,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4803 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2459,Z6912,Z2459,Z2459⟩,⟨Z3445,Z7723,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5317 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1902 102),(R Z6494 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7155,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z3886,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5486,Z1184,Z1184⟩,⟨(R u57 Z2097 57),Z6745,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2920,(R Z7403 u80 80),Z2920,Z2920⟩⟩,⟨⟨Z544,(R Z4506 u100 100),Z544,Z544⟩,⟨Z1388,(R (R Z5769 u42 42) u106 106),Z1388,Z1388⟩,⟨(R Z2293 u100 100),Z6833,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u126 Z3301 126),Z7585,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4863 u42 42) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6082,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6972 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3506,(R Z7750 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z7798,(R u1 Z13 1)⟩,⟨Z859,(R (R Z5198 u42 42) u106 106),Z859,Z859⟩,⟨Z1715,Z6202,Z1715,Z1715⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7043 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5379 u42 42) u106 106),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1977,Z6586,Z1977,Z1977⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7217 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4042,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1227 84),Z5627,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2210,(R Z6779 u80 80),Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7456 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z593 u80 80),Z4594,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1435 84),Z5804,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,Z6857,Z2402,Z2402⟩,⟨Z3352,Z7622,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7845,(R u65 Z29 65)⟩,⟨Z899,(R Z5249 u100 100),Z899,Z899⟩,⟨Z1790,(R Z6334 u80 80),Z1790,Z1790⟩,⟨Z2633,Z7082,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z290 78),Z3826,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1112,Z5405,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6690,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2843 63),(R Z7254 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u78 Z467 78),Z4278,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1296,(R (R (R Z5670 u42 42) u100 100) u106 106),Z1296,Z1296⟩,⟨Z2232,Z6797,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z7494,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4683,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1558,Z5866,Z1558,Z1558⟩,⟨Z2438,Z6877,Z2438,Z2438⟩,⟨Z3390,(R Z7693 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5288,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,Z6418,Z1829,Z1829⟩,⟨(R u116 Z2697 116),(R Z7129 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z5468 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u38 38),Z6732,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7289,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4458,Z515,Z515⟩,⟨(R Z1365 u28 28),(R (R Z5755 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,Z6815,Z2259,Z2259⟩,⟨Z3116,Z7547,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4828 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z6010,Z1614,Z1614⟩,⟨(R u46 Z2467 46),(R Z6935 u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3470,(R Z7733 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3727,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5340 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z6510,Z1914,Z1914⟩,⟨Z2755,Z7163,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5506,Z1198,Z1198⟩,⟨(R Z2105 u42 42),Z6751,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2928,(R (R Z7413 u28 28) u80 80),Z2928,Z2928⟩⟩,⟨⟨Z548,(R (R Z4565 u42 42) u106 106),Z548,Z548⟩,⟨Z1392,(R (R Z5774 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u46 Z2297 46),Z6838,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u126 Z3305 126),(R Z7591 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z784 u14 14),Z4869,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u1 Z1668 1),Z6102,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2515 57),(R Z6996 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R Z7755 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,Z7808,(R u1 Z17 1)⟩,⟨Z881,Z5203,Z881,Z881⟩,⟨(R u102 Z1744 102),Z6222,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2587 116),Z7049,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5386,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z7223,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z402 1),Z4194,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5640,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,(R Z6784 u80 80),Z2216,Z2216⟩,⟨Z3018,(R Z7464 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z597 u80 80),Z4625,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1439,Z5824,Z1439,Z1439⟩,⟨(R u63 Z2413 63),Z6862,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3359,Z7636,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z5270 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R Z6362 u28 28),Z1808,Z1808⟩,⟨(R u116 Z2640 116),Z7096,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3830,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1127 u94 94),(R Z5431 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z6714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,Z7267,Z2855,Z2855⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4330 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,(R Z5676 u100 100),Z1317,Z1317⟩,⟨Z2237,Z6802,Z2237,Z2237⟩,⟨(R u121 Z3060 121),Z7521,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4714,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u63 Z1563 63),Z5962,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2450 u127 127),(R Z6886 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,Z7708,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z944 84),Z5294,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1839 u52 52),Z6434,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7140,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5473,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z6737,Z2064,Z2064⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7354 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z523,(R (R (R Z4475 u42 42) u100 100) u106 106),Z523,Z523⟩,⟨Z1373,(R (R Z5759 u42 42) u106 106),Z1373,Z1373⟩,⟨(R Z2264 u42 42),Z6822,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3201 126),Z7557,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4839 u42 42) u100 100) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z6042 u80 80),Z1637,Z1637⟩,⟨Z2485,(R Z6942 u80 80),Z2485,Z2485⟩,⟨Z3488,(R Z7741 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5353 u42 42) u100 100) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u102 Z1954 102),Z6530,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2764,Z7175,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),Z3959,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,(R Z5594 u100 100),Z1206,Z1206⟩,⟨(R u121 Z2126 121),Z6756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z7419 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z555,(R (R Z4570 u42 42) u106 106),Z555,Z555⟩,⟨Z1423,(R (R Z5779 u42 42) u106 106),Z1423,Z1423⟩,⟨(R Z2321 u61 61),(R Z6842 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z819 1),Z4876,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1677 1),(R Z6130 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2538 121),Z7009,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3530,(R Z7762 u28 28),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7777,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6154,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z7023,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u29 29),(R Z5361 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1966 102),(R Z6550 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2800 126),(R Z7195 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,(R (R Z5610 u42 42) u106 106),Z1217,Z1217⟩,⟨Z2196,Z6763,Z2196,Z2196⟩,⟨(R u121 Z2953 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z574,(R (R Z4577 u42 42) u106 106),Z574,Z574⟩,⟨(R u84 Z1428 84),(R (R Z5786 u42 42) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6848,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3327,Z7611,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3614,Z7823,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5215,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1768,(R Z6298 u80 80),Z1768,Z1768⟩,⟨(R u116 Z2602 116),(R Z7069 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3805,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5394,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6642,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2832,Z7243,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),Z4221,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5663 u42 42) u100 100) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R Z6789 u80 80),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7471 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z625 u29 29),Z4649,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1487 93),Z5832,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2420 63),Z6868,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3378,Z7663,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z5275 u42 42) u106 106),Z909,Z909⟩,⟨Z1817,Z6382,Z1817,Z1817⟩,⟨(R u116 Z2647 116),Z7106,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3840,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5447 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z6723,Z2038,Z2038⟩,⟨(R Z2873 u127 127),Z7274,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z496,(R (R Z4430 u42 42) u106 106),Z496,Z496⟩,⟨(R Z1340 u94 94),(R Z5698 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7530 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4779,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1581 93),Z5982,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u46 Z2455 46),Z6896,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z5305,Z958,Z958⟩,⟨(R Z1894 u38 38),Z6474,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7152,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3883,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5482,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u100 100),Z6742,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2913,Z7384,Z2913,Z2913⟩⟩,⟨⟨Z540,(R Z4483 u100 100),Z540,Z540⟩,⟨Z1379,(R (R Z5765 u42 42) u106 106),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u106 106),Z6830,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7578 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z775,(R (R Z4860 u42 42) u106 106),Z775,Z775⟩,⟨(R Z1654 u94 94),Z6066,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6964,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3501,(R Z7747 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,Z7787,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),Z6182,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7039,Z2560,Z2560⟩⟩,⟨⟨(R u84 Z184 84),Z3775,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1054 93),(R (R Z5376 u42 42) u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6570,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2809 126),Z7208,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,Z4030,Z387,Z387⟩,⟨Z1222,(R (R Z5614 u42 42) u106 106),Z1222,Z1222⟩,⟨Z2204,Z6772,Z2204,Z2204⟩,⟨(R u121 Z2961 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z582,(R (R Z4582 u42 42) u106 106),Z582,Z582⟩,⟨Z1432,Z5793,Z1432,Z1432⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6852,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3339,Z7615,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7831,(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z5239,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1787,(R Z6322 u80 80),Z1787,Z1787⟩,⟨Z2626,(R Z7075 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z287 78),Z3823,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6662,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2839 63),(R Z7250 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4273 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5667 u42 42) u100 100) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2226,Z6794,Z2226,Z2226⟩,⟨(R u57 Z3033 57),(R Z7480 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4666,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5844,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2431,Z6873,Z2431,Z2431⟩,⟨Z3385,(R Z7689 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z5285,Z928,Z928⟩,⟨Z1823,Z6406,Z1823,Z1823⟩,⟨Z2665,Z7121,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5465 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2050,Z6728,Z2050,Z2050⟩,⟨(R Z2877 u127 127),Z7283,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z503,Z4440,Z503,Z503⟩,⟨Z1361,(R Z5705 u100 100),Z1361,Z1361⟩,⟨Z2250,Z6812,Z2250,Z2250⟩,⟨Z3107,Z7543,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z720 7),Z4806,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1591 93),Z5998,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2461,Z6913,Z2461,Z2461⟩,⟨Z3446,Z7727,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5318,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1903 102),Z6498,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2746,Z7157,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),Z3895,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,Z5495,Z1191,Z1191⟩,⟨(R u57 Z2099 57),Z6747,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z2921 116),(R Z7406 u80 80),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z545,(R Z4507 u100 100),Z545,Z545⟩,⟨Z1389,(R (R Z5770 u42 42) u106 106),Z1389,Z1389⟩,⟨(R (R Z2294 u100 100) u106 106),Z6834,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u126 Z3302 126),(R Z7588 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4864 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1659,Z6086,Z1659,Z1659⟩,⟨Z2507,(R Z6982 u28 28),Z2507,Z2507⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z7799,(R u1 Z14 1)⟩,⟨Z864,Z5200,Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),Z6206,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7045,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),(R (R Z5380 u42 42) u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1981 7),Z6602,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7219,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4189,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1228,Z5628,Z1228,Z1228⟩,⟨Z2212,(R Z6780 u80 80),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z594 u80 80),Z4602,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1436,Z5817,Z1436,Z1436⟩,⟨(R u63 Z2404 63),Z6858,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3353,Z7623,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R Z5256 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z6338 u80 80),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z7084,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3827,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1123 u94 94),Z5408,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6698,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,(R Z7256 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z469,Z4284,Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5673 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z6798,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z7500,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4686,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1559,Z5869,Z1559,Z1559⟩,⟨Z2440,Z6878,Z2440,Z2440⟩,⟨Z3413,(R Z7696 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5289,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6422,Z1831,Z1831⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7130 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5469 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R Z6733 u80 80),Z2055,Z2055⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7294 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4462,Z518,Z518⟩,⟨Z1368,(R (R Z5756 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2260,Z6817,Z2260,Z2260⟩,⟨(R u116 Z3117 116),Z7548,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z742 71),Z4831,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6014,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2469 46),(R Z6938 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3729,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5342 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1923,Z6514,Z1923,Z1923⟩,⟨Z2757,Z7164,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z3947,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1202,(R (R (R Z5588 u42 42) u100 100) u106 106),Z1202,Z1202⟩,⟨(R u121 Z2121 121),Z6753,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R Z7415 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z550,(R (R Z4566 u42 42) u106 106),Z550,Z550⟩,⟨Z1393,(R (R Z5775 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u46 Z2300 46),(R Z6839 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u126 Z3306 126),(R Z7592 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,Z4870,Z811,Z811⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6997 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R Z7758 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,Z7809,(R u1 Z18 1)⟩,⟨Z882,Z5205,Z882,Z882⟩,⟨(R u102 Z1757 102),Z6242,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2589 116),Z7050,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5387,Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6626,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2827 63),Z7233,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4213 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5641,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,(R Z6785 u80 80),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7465 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z598 u80 80),Z4628,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u84 Z1440 84),Z5825,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2414,Z6863,Z2414,Z2414⟩,⟨Z3372,Z7640,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R (R Z5271 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1813 u100 100),Z6366,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2642 116),(R Z7097 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3832,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R (R Z5433 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,(R Z6716 u80 80),Z2024,Z2024⟩,⟨Z2857,Z7268,Z2857,Z2857⟩⟩,⟨⟨Z480,(R Z4421 u100 100),Z480,Z480⟩,⟨Z1328,(R Z5677 u100 100),Z1328,Z1328⟩,⟨Z2238,Z6803,Z2238,Z2238⟩,⟨(R Z3069 u127 127),(R Z7523 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),Z4722,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1571 63),Z5966,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2451 u127 127),Z6888,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,Z7709,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z5295,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1842 u52 52),Z6438,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7145,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5474,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2070 102),(R Z6738 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2909 116),(R Z7355 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z526,(R (R (R Z4476 u42 42) u100 100) u106 106),Z526,Z526⟩,⟨Z1374,(R (R Z5761 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2274,Z6823,Z2274,Z2274⟩,⟨(R u126 Z3204 126),Z7558,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4842 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1639,Z6046,Z1639,Z1639⟩,⟨Z2486,Z6946,Z2486,Z2486⟩,⟨Z3489,(R Z7742 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z156,Z3743,Z156,Z156⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5354 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1957 102),(R Z6534 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2766 u125 125),Z7181,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R Z5595 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7436 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,(R (R Z4573 u42 42) u106 106),Z557,Z557⟩,⟨Z1424,(R (R Z5780 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2332,(R Z6843 u28 28),Z2332,Z2332⟩,⟨Z3321,Z7605,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z821 1),Z4877,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z7012,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,(R Z7763 u28 28),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z7778,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4889,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z7031,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z165 u20 20),Z3757,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,(R (R Z5373 u42 42) u106 106),Z1046,Z1046⟩,⟨(R u102 Z1969 102),(R Z6554 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2803 126),(R Z7197 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4010 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),(R (R Z5611 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2198,Z6768,Z2198,Z2198⟩,⟨(R u121 Z2955 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z575,(R (R Z4578 u42 42) u106 106),Z575,Z575⟩,⟨(R u84 Z1429 84),Z5789,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6849,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,Z7826,(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z5216,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1770,(R Z6306 u80 80),Z1770,Z1770⟩,⟨Z2611,(R Z7071 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R Z270 u38 38),Z3806,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5395,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6650,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2833 63),Z7244,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4226,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5664 u42 42) u100 100) u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2223,(R Z6790 u80 80),Z2223,Z2223⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7474 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4661,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1490 93),Z5833,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2423,Z6869,Z2423,Z2423⟩,⟨Z3380,Z7667,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5277,Z910,Z910⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨(R u116 Z2648 116),Z7111,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3841,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5449 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,Z6724,Z2047,Z2047⟩,⟨Z2874,Z7275,Z2874,Z2874⟩⟩,⟨⟨Z497,(R (R Z4431 u42 42) u106 106),Z497,Z497⟩,⟨Z1341,(R Z5699 u100 100),Z1341,Z1341⟩,⟨Z2247,Z6809,Z2247,Z2247⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7534,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4789 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1582 93),Z5986,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u46 Z2456 46),Z6909,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3441,Z7715,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z5308,Z969,Z969⟩,⟨(R u102 Z1899 102),Z6478,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7153,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z3884,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z5484,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6743,Z2083,Z2083⟩,⟨Z2914,(R Z7398 u80 80),Z2914,Z2914⟩⟩,⟨⟨Z541,(R Z4485 u100 100),Z541,Z541⟩,⟨Z1381,(R (R Z5766 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2290 u100 100) u106 106),Z6831,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7581,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z777,(R (R Z4861 u42 42) u106 106),Z777,Z777⟩,⟨(R (R Z1655 u80 80) u94 94),Z6070,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6965,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7791,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5193,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,⟨Z2570,Z7040,Z2570,Z2570⟩⟩,⟨⟨(R Z189 u100 100),Z3776,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1056,(R (R Z5377 u42 42) u106 106),Z1056,Z1056⟩,⟨(R (R u102 Z1975 102) u110 110),Z6574,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7210,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R (R Z5615 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,⟨(R u121 Z2962 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z587,(R (R Z4583 u42 42) u106 106),Z587,Z587⟩,⟨Z1433,Z5794,Z1433,Z1433⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6853,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨Z3341,Z7617,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7834,(R u65 Z27 65)⟩,⟨Z895,Z5244,Z895,Z895⟩,⟨Z1788,(R Z6326 u80 80),Z1788,Z1788⟩,⟨Z2629,(R Z7077 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3824,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6670,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2840 63),(R Z7252 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z440,(R (R Z4274 u42 42) u106 106),Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5668 u42 42) u100 100) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2228,Z6795,Z2228,Z2228⟩,⟨(R u57 Z3034 57),(R Z7483 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4679,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5860,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2432,Z6874,Z2432,Z2432⟩,⟨Z3386,(R Z7690 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5286,Z932,Z932⟩,⟨Z1825,(R Z6410 u28 28),Z1825,Z1825⟩,⟨(R u116 Z2694 116),Z7122,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5466 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),Z6730,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2878,Z7284,Z2878,Z2878⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R Z1363 u28 28),(R (R Z5753 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2251,Z6813,Z2251,Z2251⟩,⟨(R u116 Z3114 116),Z7545,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4807,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u127 127),Z6002,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6932 u80 80),Z2463,Z2463⟩,⟨Z3449,Z7729,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5319,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1905 102),Z6502,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2748,Z7158,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),Z3923,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,Z5500,Z1196,Z1196⟩,⟨(R u57 Z2100 57),(R Z6749 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z2923 116),(R Z7407 u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z546,(R (R Z4554 u42 42) u106 106),Z546,Z546⟩,⟨Z1390,(R (R Z5771 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,⟨(R u126 Z3303 126),(R Z7589 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4865 u42 42) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1663 1),Z6090,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6989,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7753 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z7802,(R u1 Z15 1)⟩,⟨Z871,Z5201,Z871,Z871⟩,⟨(R Z1735 u38 38),Z6214,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7046,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),Z5382,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1984 7),Z6610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7220,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4190,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5630,Z1232,Z1232⟩,⟨Z2213,(R Z6782 u80 80),Z2213,Z2213⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7462 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z595 u80 80),Z4610,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1437 84),Z5820,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 Z2407 63),Z6859,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3355,Z7627,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R (R Z5268 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1802,Z6350,Z1802,Z1802⟩,⟨(R Z2635 u52 52),Z7088,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3828,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1124 u94 94),Z5409,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z6706,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2852,Z7258,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z472 78),Z4301,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5674 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2234,Z6799,Z2234,Z2234⟩,⟨(R u121 Z3058 121),Z7505,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),Z4702,(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1560 63),Z5954,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2448 u127 127),Z6880,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3415,Z7705,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z5290,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7132 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5470 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2058 102),Z6734,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7300 u80 80),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4473 u42 42) u100 100) u106 106),Z519,Z519⟩,⟨Z1370,(R (R Z5757 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2261,Z6818,Z2261,Z2261⟩,⟨Z3120,Z7549,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z745 71),Z4832,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6018,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6940 u80 80),Z2472,Z2472⟩,⟨Z3472,(R Z7736 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5344,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1951 102),Z6518,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2758,Z7166,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z3951,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R Z5589 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),(R Z6754 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z7416 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R (R Z4567 u42 42) u106 106),Z551,Z551⟩,⟨Z1421,(R (R Z5776 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2306,(R Z6840 u28 28),Z2306,Z2306⟩,⟨(R Z3315 u127 127),(R Z7593 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4872,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z6118,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2525 57),(R Z6998 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3527,(R Z7759 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,Z7812,(R u65 Z19 65)⟩,⟨Z883,(R Z5210 u100 100),Z883,Z883⟩,⟨(R (R Z1762 u100 100) u106 106),Z6250,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2590 116),Z7061,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3792,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5390,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,(R Z7238 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4214 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R Z6786 u80 80),Z2219,Z2219⟩,⟨(R u57 Z3020 57),(R Z7468 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4637,Z599,Z599⟩,⟨Z1443,Z5826,Z1443,Z1443⟩,⟨(R u63 Z2415 63),Z6864,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3373,(R Z7645 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u84 Z906 84),(R (R Z5272 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),Z6370,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2644 116),Z7099,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5437,Z1129,Z1129⟩,⟨Z2030,Z6718,Z2030,Z2030⟩,⟨Z2863,Z7269,Z2863,Z2863⟩⟩,⟨⟨(R u78 Z483 78),(R Z4422 u100 100),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1336 u94 94),(R Z5678 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z6805,Z2239,Z2239⟩,⟨Z3071,(R Z7524 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u63 Z1572 63),(R Z5970 u80 80),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2452 u127 127),Z6890,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,Z7711,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z5299,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1844 u52 52),Z6446,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7147,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3880,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z5475,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2071 102),Z6739,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 Z2910 116),(R Z7357 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z529,(R Z4477 u100 100),Z529,Z529⟩,⟨Z1375,(R (R Z5762 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2275,Z6824,Z2275,Z2275⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7561,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4843 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1641,Z6050,Z1641,Z1641⟩,⟨Z2488,(R Z6949 u28 28),Z2488,Z2488⟩,⟨Z3491,(R Z7743 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3746,Z159,Z159⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5355 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1960 102),(R Z6538 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2767 u125 125),(R Z7189 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R Z5596 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2131 u106 106),Z6759,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2949 121),(R Z7437 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z559,(R (R Z4574 u42 42) u106 106),Z559,Z559⟩,⟨(R u84 Z1425 84),(R (R Z5781 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2334,(R Z6844 u28 28),Z2334,Z2334⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),Z4880,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7013,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R Z7765 u28 28),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39625 ok39625)
