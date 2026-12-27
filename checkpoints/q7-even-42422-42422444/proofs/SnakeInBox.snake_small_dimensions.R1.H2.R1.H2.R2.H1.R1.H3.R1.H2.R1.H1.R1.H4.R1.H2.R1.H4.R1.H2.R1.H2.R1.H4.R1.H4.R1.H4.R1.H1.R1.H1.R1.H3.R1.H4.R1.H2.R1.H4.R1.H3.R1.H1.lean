import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s43306 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248805055) (lf 7453340383171314171946) (lf 90117)) (node (lf 1581209) (lf 1026922976333217803) (lf 1581209) (lf 1581209)) (node (lf 1414162721943142426) (lf 1103478675124649996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930329) (lf 7305766414088694906892) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 9740205143286557491204) (lf 3326231) (lf 8191246189211708604484) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 102264782405656) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 1103489673596534846) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 7674638249566820237332) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940553) (lf 3211591) (lf 14026940553) (lf 14026940553)) (node (lf 8707709976289488486540) (lf 12080185396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 6125012661583527231496) (lf 1663051) (lf 1663051)) (node (lf 131407546245347) (lf 8781442895090918227990) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 101715094462613) (lf 3539315) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 8855446067257749012544) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 8781559980984648679432) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 7969741127546529169444) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1335429) (lf 17249018049) (lf 7453340386469849055280) (lf 1335429)) (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (node (lf 12953559221) (lf 1103472078725873686) (lf 12953559221) (lf 12953559221)) (node (lf 122060489244874) (lf 8191327223218675843084) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1206973497100812292) (lf 3260711) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416491657) (lf 136349643374616) (lf 12416491657) (lf 12416491657)) (node (lf 8338874188302428700867) (lf 1103503968053215306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 7453376399873705295892) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 9150449851752004452406) (lf 12819243183) (lf 12819243183)) (node (lf 14027415693) (lf 7453223270889304653832) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 7969885235038023893014) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 9060286475) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 128657222615126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 7674512144379207122956) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7969876235535350530084) (lf 2023651) (lf 2023651)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 909831590682116158) (lf 2483101701)) (node (lf 55528357404677) (lf 16643981323) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691405495) (lf 134702523777060) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 6125012668180596998164) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 385031) (lf 3309873) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630151028807) (lf 7674476113383164837896) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007335) (lf 6493947550754970746902) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516071190661) (lf 3539297) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 8486529194683838267446) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376005711) (lf 828759097586614280) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 7453232287984164061210) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1548443) (lf 1035911486239457304) (lf 1548443) (lf 1548443)) (node (lf 135802505322647) (lf 131956697071716) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 6125012663782550487052) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 7674638259462424887334) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 972891881070067792) (lf 13221666949)) (node (lf 15369281669) (lf 1080992562489983082) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028272) (lf 1103500667370799146) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 7231871355800711905300) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433759) (lf 3277119) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 131952938975276) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 8191020976244990836744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 7453232285785140805654) (lf 1892581) (lf 1892581))) (node (node (lf 118208171548823) (lf 3539307) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607889) (lf 8855446063959214129210) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 7305766411889671651336) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 999900282681540634) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302683) (lf 12080021515) (lf 1302683) (lf 1302683)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348809) (lf 828755799320117260) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018041) (lf 7674737338654227218470) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 286727) (lf 16040845503) (lf 7453376411968333201450) (lf 286727)) (node (lf 1843393) (lf 12885426187) (lf 1843393) (lf 1843393)) (node (lf 105015911276715) (lf 1103496267310956556) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354006220952) (lf 7969876222341210996748) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 684626317392527492) (lf 3195163) (lf 8781623064364780814404) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 8633941001194523066392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033746499) (lf 1103500668712976446) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 909828289731313684) (lf 15772459235) (lf 15772459235))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (node (lf 99740291233317385788735498) (lf 7231817306008113594376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 936849887629803542) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101715094462601) (lf 3424633) (lf 101715094462601) (lf 101715094462601)) (node (lf 169328347742228) (lf 15033172040) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107619411) (lf 8781623031379431981064) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 7969759141945038684196) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1335431) (lf 3162371) (lf 7453376415266868084784) (lf 1335431)) (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (node (lf 1548469) (lf 1103490770423824406) (lf 1548469) (lf 1548469)) (node (lf 794715) (lf 6124994653782087483412) (lf 794715) (lf 794715))) (node (node (lf 11611021453) (lf 3195179) (lf 11611021453) (lf 11611021453)) (node (lf 1515697) (lf 8486529178191163850776) (lf 1515697) (lf 1515697)) (node (lf 1459205866317692932) (lf 1103512765085892696) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15369543845) (lf 7674755343157132083220) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161240211) (lf 3359063) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 15906513093) (lf 7231871349203642138632) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 7969930271034297679894) (lf 1941733) (lf 1941733))) (node (node (lf 10404368998033136959498) (lf 136348502523915) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503578646) (lf 125358956118106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470487) (lf 5682272791614206427148) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 7674755351953225105444) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 909834889216999492) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1026938369496236043) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 1103496268921569316) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 7453178241490100633620) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723245044590002182) (lf 3473717) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 9150422824656682041388) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630687883331) (lf 5534689829625983565832) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 7674539171474529533974) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238247673875) (lf 3457381) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 12482838586) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 7674638242969750470664) (lf 7449731147) (lf 7449731147)) (node (lf 16175194347) (lf 6494019610548032061466) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220749) (lf 11543085063) (lf 1220749) (lf 1220749)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 7674539165976971395084) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 891813892429758502) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3293455) (lf 1071975470918910040) (lf 188423)) (node (lf 125906229436549) (lf 6715389545532692463640) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421881) (lf 1103492971191943216) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321433) (lf 7969741118750436147220) (lf 15101321433) (lf 15101321433))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 8855401020266358947884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166964805) (lf 6124994647185017716744) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 828755799991205910) (lf 16712081637) (lf 16712081637))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 117660629778496) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 7453367386077380771848) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 7674728324857902694426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579287) (lf 1026919677798285323) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 1103486371437723656) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 8781415867995595816972) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105589) (lf 7969903258232626429990) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 548875) (lf 140753462083774) (lf 8191264189316566958122) (lf 548875)) (node (lf 15101075601) (lf 1116998269764829248) (lf 15101075601) (lf 15101075601)) (node (lf 855787295844221082) (lf 1103473178103300116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376087627) (lf 8191246158425383026700) (lf 6376087627) (lf 6376087627))) (node (node (lf 352267) (lf 3326235) (lf 7969930297422576746566) (lf 352267)) (node (lf 12416589991) (lf 1053925882802536472) (lf 12416589991) (lf 12416589991)) (node (lf 13624713411) (lf 1103503967650562116) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7305766418486741418004) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 7969687068957837836296) (lf 14698504387) (lf 14698504387)) (node (lf 1071986469458690250) (lf 7305766419586253045782) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 16107044936) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 891813892295540772) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 3227907) (lf 7674755358550294872112) (lf 1597579)) (node (lf 15235113123) (lf 15436144742) (lf 15235113123) (lf 15235113123)) (node (lf 35738356244527) (lf 1103472078994309146) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 7231799298206673846292) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11610988677) (lf 3326251) (lf 11610988677) (lf 11610988677)) (node (lf 1400875) (lf 9150638986443679940632) (lf 1400875) (lf 1400875)) (node (lf 15369543875) (lf 6051162634893771505672) (lf 15369543875) (lf 15369543875)) (node (lf 56631493189671) (lf 7969930269934786052116) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10182836929063844724740) (lf 3277149) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129756332376260) (lf 7969741112153366380552) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856929895) (lf 6493992588950267789338) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12550627475) (lf 837753102634795032) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 136354072559706) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 6493929530858903093260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 8191327236412815376420) (lf 2007269) (lf 2007269)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 909835988728627270) (lf 9463472261)) (node (lf 99517413499043) (lf 1035947770123173978) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309471) (lf 1103478676869480486) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070935) (lf 828752501322055700) (lf 14967070935) (lf 14967070935))) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 11543314476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821732469624815622) (lf 6272559592575707807752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 6493992586751244533782) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 855785093397463048) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 8781415875692177211418) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 103364428988556) (lf 963864887317676076) (lf 103364428988556) (lf 103364428988556)) (node (lf 12416639157) (lf 8634085150467459645526) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 7453223273088327909388) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1237127) (lf 3227925) (lf 7969885257028256448574) (lf 1237127)) (node (lf 56628540203047) (lf 8486276976612030644248) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575601) (lf 134702926594110) (lf 12953575601) (lf 12953575601)) (node (lf 15101272273) (lf 7453250299084138692628) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288473609) (lf 3522881) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 8486529189186280128556) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964745) (lf 7231799291609604079624) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549855972) (lf 7674611229068567592982) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 126456722931776) (lf 12148170915) (lf 12148170915)) (node (lf 62127843385361) (lf 7453376393276635529224) (lf 62127843385361) (lf 62127843385361)) (node (lf 202317723467824) (lf 7969903251635556663322) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14966579351) (lf 12214951990) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 1103496267042521096) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 7674638245168773726220) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007229) (lf 7453277332776530870314) (lf 2007229) (lf 2007229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105569) (lf 909828291610361904) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1138760) (lf 2885984291) (lf 2885984291)) (node (lf 12953559227) (lf 1103490770289606676) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 8191264172823892541452) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1400971) (lf 3260709) (lf 8191291228506517274698) (lf 1400971)) (node (lf 1368201) (lf 125354526933016) (lf 1368201) (lf 1368201)) (node (lf 14161600707) (lf 1103500669249847366) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7453367392674450538516) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 129207314768067) (lf 6493992579054663139336) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 7674728322658879438870) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12416393353) (lf 3383707) (lf 12416393353) (lf 12416393353)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 7010429357724455305228) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7305766427282834440228) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8781587024572645507120) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (node (lf 34638576148527) (lf 1103500666297057306) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 7969669061156398088212) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385041) (lf 3522861) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435608825923) (lf 828739306377019400) (lf 43435608825923) (lf 43435608825923)) (node (lf 13208400242012121219110) (lf 8781623037976501747732) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 129756332327052) (lf 7305676339897124077576) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897071) (lf 6272640667264605274138) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120409073868947) (lf 10201686040) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669463) (lf 131956428636256) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 7674521151578461880332) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7969759143044550311974) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 1071965575314260038) (lf 10000375941)) (node (lf 11611185285) (lf 1117015861950873696) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 1103496269055787046) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 7969732111551181389844) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695883) (lf 3473723) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 123156845821996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 127008023044291) (lf 7305577260705321746440) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 7969732112650693017622) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546404981246148614) (lf 3359083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030833297) (lf 136351925076026) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 936849886690279432) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994831) (lf 7969786158045244817434) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6375596059) (lf 1053936877918584843) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 1103458883646619656) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 7305658327697637818380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25233924214) (lf 7305793449980110340134) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 40133852274697) (lf 3211543) (lf 8781560010671462629438) (lf 40133852274697)) (node (lf 10847144912193109417990) (lf 98966247473176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953526449) (lf 134704134553680) (lf 12953526449) (lf 12953526449)) (node (lf 1859683) (lf 828759098391920660) (lf 1859683) (lf 1859683))) (node (node (lf 1187981) (lf 3195205) (lf 1187981) (lf 1187981)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 7969669054559328321544) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 7305703369191469744150) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48929945329673) (lf 3539313) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388627) (lf 9150548936441364922432) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 8781541966586139164680) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363537) (lf 8781623041275036631066) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1843359) (lf 1116992772475125814) (lf 1843359) (lf 1843359)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 909828289194442764) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249001695) (lf 882806693443436586) (lf 17249001695) (lf 17249001695)))))) (node (node (node (node (node (lf 155653) (lf 16577847519) (lf 7305793452179133595690) (lf 155653)) (node (lf 1843353) (lf 1116994971229945914) (lf 1843353) (lf 1843353)) (node (lf 105016045559987) (lf 134702523580428) (lf 105016045559987) (lf 105016045559987)) (node (lf 136354476007638) (lf 7453340366678639755276) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 9740205143287027277830) (lf 3408153) (lf 7969930296323065118788) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 9150422813661565763608) (lf 12282355879) (lf 12282355879)) (node (lf 4765294659) (lf 1103490773108179006) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 7969786154746709934100) (lf 6913024067) (lf 6913024067))) (node (node (lf 1450129) (lf 3227975) (lf 1450129) (lf 1450129)) (node (lf 8707709974640019669132) (lf 117659824472116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256455500754599946) (lf 6272586614173472079880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407546245323) (lf 882806692101259286) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10268893321) (lf 3252619) (lf 10268893321) (lf 10268893321)) (node (lf 29140480991253) (lf 8855464081656258527296) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353681) (lf 7969930263337716285448) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952529) (lf 7305676355290286866468) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 1597573) (lf 17248952545) (lf 7305793455477668479024) (lf 1597573)) (node (lf 11476967587) (lf 14362435670) (lf 11476967587) (lf 11476967587)) (node (lf 12953559213) (lf 1103478675795738646) (lf 12953559213) (lf 12953559213)) (node (lf 122060489244826) (lf 8781623033578455236620) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 9887652990688889487364) (lf 3309863) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515685) (lf 8265105198911463276568) (lf 1515685) (lf 1515685)) (node (lf 1613893) (lf 1103500669920936016) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 7674737328758622568468) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12013723795) (lf 3195219) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 12214403126) (lf 16040468655) (lf 16040468655)) (node (lf 15906463941) (lf 7674584199774221926408) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 7674755344256643710998) (lf 16175177957) (lf 16175177957))) (node (node (lf 50031738740763) (lf 117656804573195) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 7969660049559096819724) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7453376408669798318116) (lf 2023635) (lf 2023635)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 936853188446388286) (lf 4630585349)) (node (lf 55528894275589) (lf 16644137080) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575611) (lf 1103489671851704356) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 6272586620770541846548) (lf 15101321435) (lf 15101321435))) (node (node (lf 385055) (lf 3375413) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 102266124582956) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630687899719) (lf 7969624018563054534664) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 828747003898052630) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925125) (lf 3375461) (lf 12147925125) (lf 12147925125)) (node (lf 11216124835161333678096) (lf 8855464076158700388406) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666798638) (lf 7674593216869081333786) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403094669) (lf 1080947482513244184) (lf 10403094669) (lf 10403094669)) (node (lf 7010591510958326464662) (lf 136354743648356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 6272586616372495335436) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 7969786164642314584102) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 999913478834339920) (lf 13221798021)) (node (lf 99517413499013) (lf 1080992560946429963) (lf 99517413499013) (lf 99517413499013)) (node (lf 21475369022) (lf 134702523875376) (lf 21475369022) (lf 21475369022)) (node (lf 6510288977) (lf 7305658332095684329492) (lf 6510288977) (lf 6510288977))) (node (node (lf 1695903) (lf 3309887) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442438) (lf 8781316786604770230280) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712081639) (lf 7674593214670058078230) (lf 16712081639) (lf 16712081639))) (node (node (lf 118209782161559) (lf 3162479) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497320592) (lf 8634103149472806371386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 7453340364479616499720) (lf 16040845519) (lf 16040845519)) (node (lf 16040911023) (lf 7453340374375221149722) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302679) (lf 12080734260) (lf 1302679) (lf 1302679)) (node (lf 12953526453) (lf 1103475376321282056) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769431) (lf 7453250294686092181516) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 7969885243834116915238) (lf 141303956054201) (lf 141303956054201))))) (node (node (node (node (lf 548871) (lf 140753999085790) (lf 7969885246033140170794) (lf 548871)) (node (lf 12953264273) (lf 12886040640) (lf 12953264273) (lf 12953264273)) (node (lf 105015911276699) (lf 1103500665357533196) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570648) (lf 7453376395475658784780) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1138699) (lf 3244315) (lf 7674755370644922777670) (lf 1138699)) (node (lf 11879637157) (lf 9150449835259330035736) (lf 11879637157) (lf 11879637157)) (node (lf 5570650179) (lf 1103490773510832196) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 936849887495585812) (lf 15369789635) (lf 15369789635))) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (node (lf 13893198019) (lf 7305604282303086018568) (lf 13893198019) (lf 13893198019)) (node (lf 131407411962027) (lf 972878684648833046) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973740197) (lf 15301640264) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151171) (lf 5534689831825006821388) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107209818288) (lf 7453277329477995986980) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7674737344151785357360) (lf 1597575)) (node (lf 12013854883) (lf 15033524320) (lf 12013854883) (lf 12013854883)) (node (lf 1548461) (lf 1103492969447112726) (lf 1548461) (lf 1548461)) (node (lf 23354671194) (lf 6272568606372032331796) (lf 23354671194) (lf 23354671194))) (node (node (lf 1187981) (lf 3244331) (lf 1187981) (lf 1187981)) (node (lf 1450121) (lf 8634103130781108699160) (lf 1450121) (lf 1450121)) (node (lf 11953940559313576148996) (lf 5460866824533992112136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 7969903248337021779988) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 14027366541) (lf 7305658325498614562824) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 8191327228716233981974) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590957989897410068490) (lf 774702707851493400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 126458467762266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7969903257133114802212) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 936856486981271620) (lf 2483200005)) (node (lf 11611185315) (lf 1035945571099918422) (lf 11611185315) (lf 11611185315)) (node (lf 12953575599) (lf 1103500666968145956) (lf 12953575599) (lf 12953575599)) (node (lf 15101321423) (lf 7674539170375017906196) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187979) (lf 3522869) (lf 1187979) (lf 1187979)) (node (lf 102816082649251) (lf 105564659515436) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687948871) (lf 5682263782215928414216) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 7969687076654419230742) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830433718291) (lf 3506533) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460911) (lf 117660227125306) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 7969786148149640167432) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 7453250302382673575962) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1548437) (lf 11543830572) (lf 1548437) (lf 1548437)) (node (lf 9076653869361651826838) (lf 131957099724906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7969687071156861091852) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023639) (lf 909828290939273254) (lf 2023639) (lf 2023639)))) (node (node (node (lf 319495) (lf 3326223) (lf 7305793463174249873470) (lf 319495)) (node (lf 8412526040113556504708) (lf 94568200896536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575613) (lf 1103496269726875696) (lf 12953575613) (lf 12953575613)) (node (lf 15101321425) (lf 8781397857995132813332) (lf 15101321425) (lf 15101321425))) (node (node (lf 1140957193) (lf 3440961) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 9150548925446248644652) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 6272568599774962565128) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 7231889371298733047830) (lf 1974501) (lf 1974501))) (node (node (lf 7896026202252887867526) (lf 3309935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 7674728314962298044424) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723713616) (lf 7453376403172240179226) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 1103489669972656136) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882073) (lf 828759097855049740) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105581) (lf 8191264187117543702566) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 286739) (lf 135255903944894) (lf 8781559999676346351658) (lf 286739)) (node (lf 1008911880251703440) (lf 1116998270033264704) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 855787295844155546) (lf 1103478675661520916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6107586635) (lf 8781541968785162420236) (lf 6107586635) (lf 6107586635))) (node (node (lf 614411) (lf 3178789) (lf 8191291226307494019142) (lf 614411)) (node (lf 1450151) (lf 117657945423896) (lf 1450151) (lf 1450151)) (node (lf 14161584323) (lf 1103512763743715396) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7453340371076686266388) (lf 15504007331) (lf 15504007331))) (node (node (lf 3422740499) (lf 3244363) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 8486511179185817124916) (lf 4228243499) (lf 4228243499)) (node (lf 15772246211) (lf 8191047997842755108872) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690218) (lf 7453340372176197894166) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 16643981384) (lf 103915996881045) (lf 103915996881045)) (node (lf 12470404365078690807826) (lf 6272559594774731063308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 811059) (lf 909828290805055524) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 3260675) (lf 8191264192615101841456) (lf 1335443)) (node (lf 8338730055520019054755) (lf 15435874315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356244511) (lf 134702523695130) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 7305586274501646270484) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1417357) (lf 3375405) (lf 1417357) (lf 1417357)) (node (lf 58827831877675) (lf 9150666008041444212760) (lf 58827831877675) (lf 58827831877675)) (node (lf 15369543813) (lf 6124949611188743929864) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 8191291198819703324692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1243006692703223812) (lf 3162463) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 114362766885004) (lf 6494019600652427411464) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856929871) (lf 7453223280784909303834) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14698111123) (lf 864774700399067160) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 828744804203675660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 8781623046772594769956) (lf 2007221) (lf 2007221)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 936857586492899398) (lf 10000343173)) (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325111) (lf 134702523793446) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099679) (lf 7305649324896429572116) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 981879282807144492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821735768226848774) (lf 6493920521460625080328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7305649325995941199894) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 30238650327059) (lf 3424615) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686289) (lf 126456320278586) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 882806691161735176) (lf 14027448519) (lf 14027448519)) (node (lf 16175194319) (lf 7231916395095520575514) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302559) (lf 963864887586111532) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 8855491120846208843872) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 7969732107153134878732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1071957877524906022) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1368199) (lf 3277077) (lf 7674755366246876266558) (lf 1368199)) (node (lf 10846928735012479320070) (lf 8633850929201975492632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17248559295) (lf 134703329247300) (lf 17248559295) (lf 17248559295)) (node (lf 17248821465) (lf 7674611227969055965204) (lf 17248821465) (lf 17248821465))) (node (node (lf 5435957257) (lf 3547567) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8634103141776224976940) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 7305586267904576503816) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 7969759134248457289750) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 3441009) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 128655746220096) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502259728) (lf 7674737322161552801800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194349) (lf 8191264180520473935898) (lf 16175194349) (lf 16175194349))) (node (node (lf 14966841503) (lf 1008906381149601846) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 1103500665089097736) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 7969786150348663422988) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941693) (lf 7674638261661448142890) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 1106053) (lf 2105537) (lf 936849889374634032) (lf 1106053)) (node (lf 2886000675) (lf 117656804573256) (lf 2886000675) (lf 2886000675)) (node (lf 12685107381) (lf 1103492969312894996) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 8781559983183671934988) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1663115) (lf 3162407) (lf 8191327257303536304202) (lf 1663115)) (node (lf 12416589989) (lf 126454038577176) (lf 12416589989) (lf 12416589989)) (node (lf 15235342531) (lf 1103503967784779846) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7674728321559367811092) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 7896071254737473241142) (lf 7449600047) (lf 7449600047)) (node (lf 8634058124478159274122) (lf 828752500516749320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 7969876227838769135638) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563877001) (lf 83571943604235) (lf 14563877001) (lf 14563877001)) (node (lf 9002857885867424645268) (lf 123159664394326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7453340379872779288612) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 3326211) (lf 8191327243009885143088) (lf 1089541)) (node (lf 55528894275619) (lf 16107044875) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148511) (lf 1103473179177041956) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393488019486) (lf 8191029990041315360788) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647185) (lf 3178801) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 7896026213243641315372) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 47833655337027) (lf 7231754255613330292744) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 6051225692985136201750) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 12147925139) (lf 3342687) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672337) (lf 8634058111277509328950) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695823) (lf 7453250292487068925960) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 6494001596149522546714) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 8043618172539877081226) (lf 963853892201398296) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 7969669056758351577100) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 936859785516154954) (lf 11074117765)) (node (lf 15369347237) (lf 1053967664244621323) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 1103500667102363686) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 6272640663966070390804) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 7453151213295266594824) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 6494001593950499291158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517546408279848181766) (lf 3391851) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953460881) (lf 8412697184591615311930) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 972878683709308936) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994799) (lf 8781442897289941483546) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4228112407) (lf 1116987274916986924) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 1103463281693196296) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061472918) (lf 7453232280287582666764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307161176) (lf 7674728331454972461094) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 9739988966106397196292) (lf 3227927) (lf 7969930293024530235454) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559289) (lf 134704671424600) (lf 17248559289) (lf 17248559289)) (node (lf 6913040483) (lf 7231916391796985692180) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 3260741) (lf 11879456909) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 102266661453876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101460473106039095364) (lf 8191029983444245594120) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545428901930) (lf 7453277321781414592534) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1261056275853262868) (lf 3359091) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12550824099) (lf 8412697187890150195264) (lf 12550824099) (lf 12550824099)) (node (lf 16174948559) (lf 7674755336560062316552) (lf 16174948559) (lf 16174948559)) (node (lf 132507191877809) (lf 828753601907441700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15100797081) (lf 12482723851) (lf 15100797081) (lf 15100797081)) (node (lf 34638576050203) (lf 1103464381473275916) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930391) (lf 936849886958714892) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249001663) (lf 891813892698193962) (lf 17249001663) (lf 17249001663)))))) (node (node (node (node (node (lf 286725) (lf 16577847487) (lf 7453367404769078444074) (lf 286725)) (node (lf 1581201) (lf 12885426183) (lf 1581201) (lf 1581201)) (node (lf 105016045559979) (lf 1103489670241091596) (lf 105016045559979) (lf 105016045559979)) (node (lf 123159866687640) (lf 7305793435686459179020) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 10268778629) (lf 3490073) (lf 8191291225207982391364) (lf 10268778629)) (node (lf 15503581351) (lf 105563317338136) (lf 15503581351) (lf 15503581351)) (node (lf 5033730115) (lf 1103492972131467326) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 8781442893991406600212) (lf 7181459523) (lf 7181459523))) (node (node (lf 1712273) (lf 3260743) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488437388) (lf 119858847760436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328513094792527882) (lf 6493947543058389352456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245291) (lf 891813891356016662) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12416393367) (lf 3375481) (lf 12416393367) (lf 12416393367)) (node (lf 169328347856932) (lf 14362001480) (lf 169328347856932) (lf 169328347856932)) (node (lf 1080987069898670224) (lf 8191291192222633558024) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952497) (lf 7453250307880231714852) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 1138823) (lf 17248952513) (lf 7674728336952530599984) (lf 1138823)) (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (node (lf 1581245) (lf 134702523662358) (lf 1581245) (lf 1581245)) (node (lf 122060489179290) (lf 5682272796012252938260) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1206988890464952330) (lf 3326247) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1351817) (lf 8412697165899917639704) (lf 1351817) (lf 1351817)) (node (lf 55530236715075) (lf 1103503968455868496) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789637) (lf 7969885233938512265236) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161207443) (lf 3277139) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 981884780365283382) (lf 11745452199) (lf 11745452199)) (node (lf 13624713357) (lf 7969732104954111623176) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 7969903249436533407766) (lf 1974509) (lf 1974509))) (node (node (lf 50031738707987) (lf 125353386082315) (lf 50031738707987) (lf 50031738707987)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 8191020978444014092300) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 7674737337554715590692) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 972881985465417790) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 981902375571374166) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691372719) (lf 1103490771363348516) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 6493947549655459119124) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647199) (lf 3391797) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 7896044227642150830124) (lf 102815948431523) (lf 102815948431523)) (node (lf 47834057990211) (lf 8190984947447971807240) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040911047) (lf 7305604289999667413014) (lf 16040911047) (lf 16040911047))) (node (node (lf 810731505810817156) (lf 3391845) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 8855491097756464660534) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 7305703361494888349704) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 7969741122048971030554) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12684845205) (lf 1116976279532273688) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361651925158) (lf 128658296356966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 6493947545257412608012) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 855785095410728998) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1071971072872398928) (lf 1105927)) (node (lf 125906229502117) (lf 1117021359777448042) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028272) (lf 1103489672657010736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 7453232284685629177876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 8412679162496524402732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8486466157489704943750) (lf 5682272789415183171592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974503) (lf 7969741119849947774998) (lf 1974503) (lf 1974503))) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 8855464078357723643962) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 7969849198544423469064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7305793443383040573466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1564831) (lf 963869285364187188) (lf 1564831) (lf 1564831)) (node (lf 106115288703129) (lf 1103478674856214536) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 7674611223571009454092) (lf 53332287348761) (lf 53332287348761)) (node (lf 16711884985) (lf 8191246172719034187814) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 155659) (lf 140753999085758) (lf 7674755355251759988778) (lf 155659)) (node (lf 15100747921) (lf 963875882433953856) (lf 15100747921) (lf 15100747921)) (node (lf 105015911211163) (lf 1103512759985618956) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007576) (lf 7674737324360576057356) (lf 136354476007576) (lf 136354476007576))) (node (node (lf 106507) (lf 3277083) (lf 7969903275824812474438) (lf 106507)) (node (lf 12416508069) (lf 10201137176) (lf 12416508069) (lf 12416508069)) (node (lf 97322144410151951708749891) (lf 1103496271069052996) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 972878684514615316) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (node (lf 14698537163) (lf 7453178234893030866952) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 999900282413105174) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119309428007063) (lf 3473785) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973740181) (lf 15435874376) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151123) (lf 5682263784414951669772) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947)))) (node (node (node (lf 1204363) (lf 3195139) (lf 7969885249331675054128) (lf 1204363)) (node (lf 15235080355) (lf 15301640203) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 1103496267982045206) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6493929535256949604372) (lf 1826911) (lf 1826911))) (node (node (lf 11611021453) (lf 3260715) (lf 11611021453) (lf 11611021453)) (node (lf 1515657) (lf 8855464059666025971736) (lf 1515657) (lf 1515657)) (node (lf 11953940559313576148996) (lf 5534653800828964536328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8191264177221939052564) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3342681) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 15906513037) (lf 7453232278088559411208) (lf 15906513037) (lf 15906513037)) (node (lf 1941677) (lf 8781623039076013375510) (lf 1941677) (lf 1941677))) (node (node (lf 12550660251) (lf 810731504870522904) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957927) (lf 128657491050586) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907479) (lf 6124994649384040972300) (lf 65427317907479) (lf 65427317907479)) (node (lf 1108019663920054450) (lf 8191264186018032074788) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 972885284000301124) (lf 4630683653)) (node (lf 12148056227) (lf 1080981567373705302) (lf 12148056227) (lf 12148056227)) (node (lf 12953575583) (lf 1103503965503078436) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 7969687075554907602964) (lf 15101321375) (lf 15101321375))) (node (node (lf 1187975) (lf 3359031) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 8043645201829859950636) (lf 129205167055019) (lf 129205167055019)) (node (lf 98530627489893313900199942) (lf 6051198663690790535176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 8781343815899115896854) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 30238650343447) (lf 3539301) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686383) (lf 119859250413626) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 8191147077034557440008) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 7674611231267590848538) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1548429) (lf 11543085067) (lf 1548429) (lf 1548429)) (node (lf 9076653868811560468630) (lf 136355146301546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 8781343810401557757964) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023607) (lf 936849888703545382) (lf 2023607) (lf 2023607)))) (node (node (node (lf 581639) (lf 3178773) (lf 7453367415764194721854) (lf 581639)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 1103500667773452336) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 6494019607249497178132) (lf 17248821471) (lf 17248821471))) (node (node (lf 3288473613) (lf 3473729) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 8412697176895033917484) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 6493929528659879837704) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 7305676347593705472022) (lf 2040037) (lf 2040037))) (node (node (lf 7896026205551489900678) (lf 3342703) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 7969876220142187741192) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713584) (lf 7969885237237047148570) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 1103490769484300296) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769417) (lf 7305703363693911605260) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 7969930279830390702118) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 548883) (lf 2105593) (lf 882806693846089776) (lf 548883)) (node (lf 1335331) (lf 1105992) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 134702523645972) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6107586587) (lf 7674755338759085572108) (lf 6107586587) (lf 6107586587))) (node (node (lf 1155211) (lf 3195173) (lf 8191327255104513048646) (lf 1155211)) (node (lf 12416508041) (lf 119856968712216) (lf 12416508041) (lf 12416508041)) (node (lf 15235326147) (lf 1103492972668338246) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7674701299961603538964) (lf 15772442819) (lf 15772442819))) (node (node (lf 5570224147) (lf 3260747) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 102266795671606) (lf 7449468971) (lf 7449468971)) (node (lf 15772377291) (lf 8781343808202534502408) (lf 15772377291) (lf 15772377291)) (node (lf 1071986469458493610) (lf 7305793441184017317910) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857885867424759972) (lf 1008923970718318664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 6493920523659648335884) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 936849888569327652) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8781560002974881234992) (lf 1597587)) (node (lf 1351717) (lf 15436177510) (lf 1351717) (lf 1351717)) (node (lf 35738356211759) (lf 1103489671180615706) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938719) (lf 7453160227091591118868) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 139275) (lf 3391789) (lf 139275) (lf 139275)) (node (lf 58827831861283) (lf 98967589650476) (lf 58827831861283) (lf 58827831861283)) (node (lf 125357547602052) (lf 6272523563778688778248) (lf 125357547602052) (lf 125357547602052)) (node (lf 65427854647335) (lf 8781587009179482718228) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1243022085866012676) (lf 3211615) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (node (lf 129756332376204) (lf 828755799051681800) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929839) (lf 7969732114849716273178) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14698373275) (lf 83571943997464) (lf 14698373275) (lf 14698373275)) (node (lf 101717107859607) (lf 126458870415456) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 7305586270103599759372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 972886383511928902) (lf 11074084997)) (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 1103489671985922086) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 7453223277486374420500) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302667) (lf 3391803) (lf 1302667) (lf 1302667)) (node (lf 8633913991695816810634) (lf 117659287601196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217821735768159698950) (lf 828743704423596040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7453223278585886048278) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84022336846697872777953286) (lf 3457383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 128655343566906) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 891813890416492552) (lf 14966989007) (lf 14966989007)) (node (lf 16175194287) (lf 7453277323980437848090) (lf 16175194287) (lf 16175194287))) (node (node (lf 2080595991) (lf 1035922481624170540) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 9150639026026098540640) (lf 136901614297269) (lf 136901614297269)) (node (lf 8191327264458147414166) (lf 6272640659568023879692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 7305766428382346068006) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3326229) (lf 7969903271426765963326) (lf 1630343)) (node (lf 10847144907794593103878) (lf 8855211858086892765208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953559225) (lf 134703463465030) (lf 12953559225) (lf 12953559225)) (node (lf 17248821457) (lf 7969759133148945661972) (lf 17248821457) (lf 17248821457))) (node (node (lf 5436219409) (lf 3391811) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125901) (lf 8855464070661142249516) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 7453160220494521352200) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 828759098526138390) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 48929945346069) (lf 3457393) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550856883) (lf 131954281152576) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226540187664) (lf 7969885227341442498568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194321) (lf 8781559990880253329434) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302681) (lf 1080963975187660854) (lf 1302681) (lf 1302681)) (node (lf 16711622809) (lf 1103503963624030216) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210438467608) (lf 855785093665898508) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753864851644) (lf 7969786166841337839658) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1138821) (lf 17249018097) (lf 972878686393663536) (lf 1138821)) (node (lf 3422871587) (lf 123154362794056) (lf 3422871587) (lf 3422871587)) (node (lf 12685107373) (lf 1103496267847827476) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 7969930265536739541004) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1155085) (lf 3211559) (lf 8191327260602071187536) (lf 1155085)) (node (lf 11879620745) (lf 128653061865496) (lf 11879620745) (lf 11879620745)) (node (lf 14161633475) (lf 1103496271471706186) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 7969876226739257507860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 14027415749) (lf 7231862342004387381256) (lf 14027415749) (lf 14027415749)) (node (lf 15906726117) (lf 7453376400973216923670) (lf 15906726117) (lf 15906726117))) (node (node (lf 14564139161) (lf 94567060045835) (lf 14564139161) (lf 14564139161)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7305793448880598712356) (lf 2007251) (lf 2007251)))) (node (node (node (lf 872488965) (lf 3350935) (lf 8781623053369664536624) (lf 872488965)) (node (lf 29140078338053) (lf 16107266160) (lf 29140078338053) (lf 29140078338053)) (node (lf 11732417495893667069982) (lf 1103475378200330276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 8781325800401094754324) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 253963) (lf 3211569) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 8412535047308448284716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56629748359235) (lf 7305541231908302716936) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911075) (lf 6125012669280108625942) (lf 16040911075) (lf 16040911075))) (node (node (lf 10268876933) (lf 3490145) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446929) (lf 8634085132875273601078) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465227) (lf 7674611221371986198536) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 828753601236353050) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269909) (lf 981868290979348504) (lf 1269909) (lf 1269909)) (node (lf 105015642841239) (lf 126459138850916) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 8781325796003048243212) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 972888582535184458) (lf 13221601413)) (node (lf 12148056197) (lf 1080989263955099748) (lf 12148056197) (lf 12148056197)) (node (lf 7084410014100092207262) (lf 1103512761730449446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8265145767599913156766) (lf 6494001592850987663380) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1433735) (lf 3162431) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583311200390) (lf 7674512142180183867400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175128805) (lf 828753600967917590) (lf 16175128805) (lf 16175128805))) (node (node (lf 84023517546408279781031942) (lf 3441003) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174817457) (lf 8412724206189379584058) (lf 16174817457) (lf 16174817457)) (node (lf 16040714443) (lf 999900281473581064) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 891813891624452122) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375596055) (lf 12080021511) (lf 6375596055) (lf 6375596055)) (node (lf 12416639129) (lf 1103464381204840456) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 7674593209172499939340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924184) (lf 7969876236634862157862) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 7674737355146901635140) (lf 79791760533807327459983364)) (node (lf 11745419427) (lf 8264961083723387158552) (lf 11745419427) (lf 11745419427)) (node (lf 17248559281) (lf 134705074077790) (lf 17248559281) (lf 17248559281)) (node (lf 7181475939) (lf 7305703368091958116372) (lf 7181475939) (lf 7181475939))) (node (node (lf 14026940557) (lf 3342661) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 8264979113515059462196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101460469257547055112) (lf 8781325793804024987656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630361895557480490) (lf 7674638250666331865110) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10268893333) (lf 3391859) (lf 10268893333) (lf 10268893333)) (node (lf 12550824083) (lf 8634058116775067467840) (lf 12550824083) (lf 12550824083)) (node (lf 16175079633) (lf 7969903241739952013320) (lf 16175079633) (lf 16175079633)) (node (lf 16175177937) (lf 7305658340891777351716) (lf 16175177937) (lf 16175177937))) (node (node (lf 15101075615) (lf 12483387450) (lf 15101075615) (lf 15101075615)) (node (lf 1414164371814629418) (lf 1103472078054785036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622509721) (lf 972878683977744396) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248936159) (lf 909828291207708714) (lf 17248936159) (lf 17248936159)))))) (node (node (node (node (node (lf 548869) (lf 16577716415) (lf 7969876238833885413418) (lf 548869)) (node (lf 1843345) (lf 12886007872) (lf 1843345) (lf 1843345)) (node (lf 105016045559963) (lf 1103490769752735756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454570648) (lf 7453367388276404027404) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 10268844169) (lf 3162395) (lf 8191327254005001420868) (lf 10268844169)) (node (lf 15503646887) (lf 8412580072309605793816) (lf 15503646887) (lf 15503646887)) (node (lf 5570601027) (lf 1103496270666399806) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 891813891221798932) (lf 15504023779) (lf 15504023779))) (node (node (lf 14027202705) (lf 3293511) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063694858) (lf 828747002958528520) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 130307900137643) (lf 909828289865531414) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14563877015) (lf 3408249) (lf 14563877015) (lf 14563877015)) (node (lf 169328347856916) (lf 14630469704) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 8191327221019652587528) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 7674611236765148987428) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1204359) (lf 17248821441) (lf 7969876242132420296752) (lf 1204359)) (node (lf 15235063971) (lf 14630871130) (lf 15235063971) (lf 15235063971)) (node (lf 12685058221) (lf 1103489670912180246) (lf 12685058221) (lf 12685058221)) (node (lf 120410617757850) (lf 6051207677487115059220) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1206988890263601156) (lf 3162411) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416589961) (lf 8634058094784834912280) (lf 12416589961) (lf 12416589961)) (node (lf 55530236715013) (lf 1103512764549021776) (lf 55530236715013) (lf 55530236715013)) (node (lf 15906676933) (lf 8191246162823429537812) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013756563) (lf 3342675) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 15906463885) (lf 828753600028393480) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 8191264178321450680342) (lf 16175177901) (lf 16175177901))) (node (node (lf 10404224882845061103626) (lf 128651921014795) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512784544503578662) (lf 123159932829786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 8781316788803793485836) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7969885242734605287460) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 891820490707484740) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1008923973335646294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372703) (lf 1103492970386636836) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162959) (lf 7231817312605183361044) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647215) (lf 3424565) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 8633913990591875072044) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630151012419) (lf 8781280757807751200776) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911015) (lf 7453178242589612261398) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 7453277314084833198088) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 8781397861293667696666) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12684845197) (lf 819749699509993516) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651925142) (lf 131956831289446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631447) (lf 7453178237092054122508) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 73735) (lf 3260687) (lf 999917876880851032) (lf 73735)) (node (lf 125905692565637) (lf 1117024658043895920) (lf 125905692565637) (lf 125905692565637)) (node (lf 21475369008) (lf 1103490772168654896) (lf 21475369008) (lf 21475369008)) (node (lf 123710025179345) (lf 7674593213570546450452) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7600842271574581133446) (lf 3375425) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 8634040091381441675308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120453701) (lf 6051207670890045292552) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 6494019608349008805910) (lf 2040039) (lf 2040039))) (node (node (lf 6715326495144419672198) (lf 3260783) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 12885491776) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7453367395972985421850) (lf 1974385) (lf 1974385))) (node (node (lf 1826975) (lf 963869282075574283) (lf 1826975) (lf 1826975)) (node (lf 136902151184565) (lf 134702523547656) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 7969759128750899150860) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812229816) (lf 7674755353052736733222) (lf 9445854497302812229816) (lf 9445854497302812229816))))) (node (node (node (node (lf 286731) (lf 140753998954686) (lf 7969903260431649685546) (lf 286731)) (node (lf 15101075609) (lf 1008911878707740736) (lf 15101075609) (lf 15101075609)) (node (lf 855787295844221098) (lf 1103472078591655956) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 7969885229540465754124) (lf 1794139) (lf 1794139))) (node (node (lf 221195) (lf 3293467) (lf 8191264204709729747014) (lf 221195)) (node (lf 1368229) (lf 1008889885857742872) (lf 1368229) (lf 1368229)) (node (lf 13356277955) (lf 1103500669115629636) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1071957876316946452) (lf 15772475619) (lf 15772475619))) (node (node (lf 5570207763) (lf 3162443) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (node (lf 15772278987) (lf 7674539163777948139528) (lf 15772278987) (lf 15772278987)) (node (lf 129207851638955) (lf 1071957876451164182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10268876937) (lf 3506553) (lf 10268876937) (lf 10268876937)) (node (lf 99517816152213) (lf 15704342600) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 855785095276511268) (lf 974931) (lf 974931)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8191246178216592326704) (lf 1335435)) (node (lf 12013887651) (lf 15301959780) (lf 12013887651) (lf 12013887651)) (node (lf 35738356244535) (lf 1103500666028621846) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 828744804740546580) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1155205) (lf 3309867) (lf 1155205) (lf 1155205)) (node (lf 828759099600830600) (lf 8855491081263790243864) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1459221259681832964) (lf 5682227753418909384712) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 61029808365607) (lf 8781559987581718446100) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 15906414733) (lf 7674593206973476683784) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 6272631660065350516762) (lf 1957999) (lf 1957999))) (node (node (lf 14698143899) (lf 819738704125280280) (lf 14698143899) (lf 14698143899)) (node (lf 101717107957911) (lf 131956025983066) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 6272568601973985820684) (lf 65426780905495) (lf 65426780905495)) (node (lf 2040053) (lf 7969930278730879074340) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 1071964475802632260) (lf 4630814725)) (node (lf 15369281699) (lf 1117010364392734806) (lf 15369281699) (lf 15369281699)) (node (lf 105015911309487) (lf 1103512761596231716) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 8781343814799604269076) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 9150449846254446313516) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217785703672605851654) (lf 6124985639985762959368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 6272631657866327261206) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 47830836387863) (lf 3359079) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 8781442887394336833544) (lf 7449862223) (lf 7449862223)) (node (lf 16175194343) (lf 7969759136447480545306) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684796045) (lf 11543863340) (lf 12684796045) (lf 12684796045)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 7305649320498383061004) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 972878685722574886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122439) (lf 3195157) (lf 7453376422963449479230) (lf 1122439)) (node (lf 56628540137507) (lf 8412490000317058220056) (lf 56628540137507) (lf 56628540137507)) (node (lf 12953575609) (lf 1103512762401538096) (lf 12953575609) (lf 12953575609)) (node (lf 141302345441489) (lf 7231889370199221420052) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5435957261) (lf 3506497) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577771) (lf 8855446056262632734764) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 828744803935240200) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040049) (lf 7453250300183650320406) (lf 2040049) (lf 2040049))) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (node (lf 53331750363153) (lf 8191237149027105013768) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792661942320) (lf 7674755346455666966554) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12819095703) (lf 12214255627) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 1103492968507588616) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 7453277316283856453644) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007277) (lf 8191327237512327004198) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 548899) (lf 2105585) (lf 891813893100847152) (lf 548899)) (node (lf 2617548835) (lf 589835) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 1103489670777962516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6107521051) (lf 7969903243938975268876) (lf 6107521051) (lf 6107521051))) (node (node (lf 1269899) (lf 3227941) (lf 8781623065464292442182) (lf 1269899)) (node (lf 1515687) (lf 123155503644696) (lf 1515687) (lf 1515687)) (node (lf 13624729795) (lf 1103496271203270726) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7305793440084505690132) (lf 15772442787) (lf 15772442787))) (node (node (lf 5570256915) (lf 3293515) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 8855274924974350483510) (lf 4228243495) (lf 4228243495)) (node (lf 129206509461699) (lf 6272631650169745866760) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 7453367393773962166294) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 119309428007061) (lf 3416479) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002857885867424759956) (lf 1026940568519524424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134467) (lf 828743704692031500) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 972878685588357156) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1597603) (lf 3293443) (lf 7969930285327948841008) (lf 1597603)) (node (lf 29140078338083) (lf 15704342539) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356211743) (lf 1103492969715548186) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 7674521155976508391444) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 253969) (lf 3457325) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 7896017206044386557996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 8191327227616722354196) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10268876947) (lf 3277151) (lf 10268876947) (lf 10268876947)) (node (lf 35737416605713) (lf 8265105215404137693238) (lf 35737416605713) (lf 35737416605713)) (node (lf 129755929673868) (lf 7231889363602151653384) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856897103) (lf 8781388854094412939290) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073901723) (lf 10201653272) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802102669479) (lf 128657893703776) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 7453160222693544607756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 7453250308979743342630) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 999907981276201030) (lf 13221568645)) (node (lf 12148121765) (lf 1080987064931844192) (lf 12148121765) (lf 12148121765)) (node (lf 12819325087) (lf 1103490771497566246) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 7674584206371291693076) (lf 14967070879) (lf 14967070879))) (node (node (lf 1433739) (lf 3440955) (lf 1433739) (lf 1433739)) (node (lf 8633913990596238000266) (lf 119858310889516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127007486173379) (lf 7231790284410349322248) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 7674584207470803320854) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517438318590189256710) (lf 3539303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766673) (lf 131953878499386) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 909828288926007304) (lf 16040730831) (lf 16040730831)) (node (lf 16040943847) (lf 7674638252865355120666) (lf 16040943847) (lf 16040943847))) (node (node (lf 4228112411) (lf 1053936879865249836) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 8855491123045232099428) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 828753600296828940) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161176) (lf 7453340380972290916390) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 40133852209157) (lf 3162391) (lf 8191264200311683235902) (lf 40133852209157)) (node (lf 10847144912192639614982) (lf 9150359763266782461976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559217) (lf 134703731900490) (lf 12953559217) (lf 12953559217)) (node (lf 1153045214564909264) (lf 8781415872393642328084) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9731940489) (lf 3178821) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 7674521149379438624776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 7231916392896497319958) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 48929945346057) (lf 3482023) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 12396716473473078771728) (lf 8191246156226359771144) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194289) (lf 8781587012478017601562) (lf 16175194289) (lf 16175194289))) (node (node (lf 1581215) (lf 1116992772206690358) (lf 1581215) (lf 1581215)) (node (lf 9150449853405433594008) (lf 1103512759717183496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12691900403601495359512) (lf 891813890684928012) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249001711) (lf 855785095679164458) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 1204357) (lf 17249018081) (lf 7305766433879904206896) (lf 1204357)) (node (lf 6644097059) (lf 136348502523976) (lf 6644097059) (lf 6644097059)) (node (lf 1548475) (lf 1103500665894404116) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 8781587004781436207116) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887652990688889487364) (lf 3227943) (lf 8781623070961850581072) (lf 9887652990688889487364)) (node (lf 1450149) (lf 131951596797976) (lf 1450149) (lf 1450149)) (node (lf 15235375299) (lf 1103500669518282826) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 8781532965983954173972) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 8265006136212335362102) (lf 11879702695) (lf 11879702695)) (node (lf 15906513099) (lf 7305649318299359805448) (lf 15906513099) (lf 15906513099)) (node (lf 1941739) (lf 7674737329858134196246) (lf 1941739) (lf 1941739))) (node (node (lf 7969822186296669536392) (lf 100064618266635) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680295) (lf 126458199326806) (lf 34638307680295) (lf 34638307680295)) (node (lf 981902380672499858) (lf 7453151215494289850380) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 7674728330355460833316) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 891817192172601406) (lf 1409359877)) (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (node (lf 11732412989545260630046) (lf 1103478676735262756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 6051225691885624573972) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385035) (lf 3244337) (lf 385035) (lf 385035)) (node (lf 96218878664867) (lf 8855256905078282829868) (lf 96218878664867) (lf 96218878664867)) (node (lf 47834058006599) (lf 7453115184498247565320) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007367) (lf 6272586621870053474326) (lf 15504007367) (lf 15504007367))) (node (node (lf 12147957909) (lf 3514795) (lf 12147957909) (lf 12147957909)) (node (lf 11215908654132681342992) (lf 8855446061760190873654) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465223) (lf 7969759126551875895304) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666995246) (lf 7231871359099246788634) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269901) (lf 1008889888475185176) (lf 1269901) (lf 1269901)) (node (lf 105015642742935) (lf 128658162139236) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 6051225687487578062860) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 7453277330577507614758) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 999910180299456586) (lf 11074183301)) (node (lf 15369412773) (lf 1080989262411497483) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 134702523826218) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 828753600833699860) (lf 1843297) (lf 1843297))) (node (node (lf 1695879) (lf 3244351) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 128654404042796) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 7969660047360073564168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999717) (lf 7305658333195195957270) (lf 16711999717) (lf 16711999717))) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686353) (lf 8634085135074296856634) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 1071957875511640072) (lf 14966972615) (lf 14966972615)) (node (lf 16040943791) (lf 909828290133966874) (lf 16040943791) (lf 16040943791))) (node (node (lf 6375858207) (lf 12080701492) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7969741114352389636108) (lf 1777753) (lf 1777753)) (node (lf 17249018073) (lf 7453376409769309945894) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 9740205138888510980100) (lf 3293463) (lf 7969885260326791331908) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 9150404799263056248856) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545776) (lf 134706147819630) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778806339) (lf 7453277320681902964756) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187977) (lf 3162439) (lf 1187977) (lf 1187977)) (node (lf 8707655931444491223180) (lf 105565196386356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101460473106039078920) (lf 6051225685288554807304) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13355938164155175485482) (lf 7969786155846221561878) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 84122774184073) (lf 3473779) (lf 84122774184073) (lf 84122774184073)) (node (lf 6863008549520194945170) (lf 8634085138372831739968) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206673) (lf 8191264170624869285896) (lf 15101206673) (lf 15101206673)) (node (lf 16175177905) (lf 7453232293481722200100) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253521) (lf 1008908580441292858) (lf 1253521) (lf 1253521)) (node (lf 1414164371814629402) (lf 1103473177566429196) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043033) (lf 1071957875780075532) (lf 136903762043033) (lf 136903762043033)) (node (lf 17248936127) (lf 972878685991010346) (lf 17248936127) (lf 17248936127)))))))
set_option maxRecDepth 524288 in
private def p43306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce4ca89110a05463e32f8572920703248c7815690cb032443088651326260c42489032466133228dc09b0a3548e6039831f01cd48de27a8572a45f075c047922ea46b1da42ba5233800e01fa918c3a322e148be08883a3239148b607d8538a443488428d522b8cbe18ea914d1cb1155489629e806709124892913c067244b13bc2675223a312027a910c02b01cd459e8b380c890d721ac064521f930620c290ec0c910c2264c424807ea4371bd42845219a396247a90bc8610191458e8b18274a42b19c4879497d932e25f43cb5213813e47ae8f588a2a41b019c9065211a39622fa907c48f09b9020e0338082a41b010403d520b807a027a904c067230945c6033919d1272228c1398013000a45c28cec06710a221fc8ce518da31a09e2470c96911c147d608881d501220fec1d181a723ea481e8c8888a906b006406488351059481649c88aea40701c40f885bf02d1480608c91d69213239448451ff9272223a8c4d189019147f643180c8a3f70fec8bac0c922ea069a8fcd14908cd47de03380eb013e01f48e58858a3eb04440aa42b781220ada46ac99711a947ce4b488aca3e30ae48f7c09f23db22bc8f5c93910b945264c488ea907320e44904975819225d403e48d3a292234a4c4c98b131147a643480c8a3cf0da41c3510f914e443c19f51b3843646cc8af51e581660c128f1c2a90789452e230914b11a50a2e14583c4a3c3453c1c251df8afa1e2a8eec3690709476e1ff88d3133226143ec51d98aae039a8ebc07103de0ecc0b351c786d2471a8eac0c9106a22a28e9c993114d47460f980e6a39f086c359827aa39b260c44f51cb930621328dcc06b2371472603480c9231e05728e3c385045a0ffa8e2c99911a5470e08286710425470624885388147023417180a2a37f0e148ded14f0fb146ee4549197068144160299104a37300fc03d5153a2a61f6242bc99510ad44fe89f8340a36f218445380c903460af28b4c79722d2250a8dac09100d6086c8d091b3857246c644e91af932a22a28c6d18d113d46b603591a0a3570324050918990c2264c42a483d80a2014c0e84839819220f4435482b9136228c41588391092241c8c451a990ca03228c4d18900fd469e4c18902a34b226c8d051a3914624e448351a1843609d28cfc4890b5613528cec07b000605528cdc09f067e466642b9197932a22f28cac09b23271544073518ba31603228c8c98310f5463e43d918d930621928c5c86722020552460c8391181462600384cea30f264c43b518580f6460e064897592ea21228c0c969111945fe888833ea2db45b444d517d83aa05528bdc993113545e64ca888891ff264c47f5177819245d64448835932a218a417c1a911122234417883510c62454064800b0a05459e8b38868a2e704640b3487d90fa25a4450517182aa01ec8b7c87722db264c424516b932a21ba8b4c99912f5458604c9160a1eb026c87a516784e6459641c88a292b7265c4ad51639146032441c8868a2c30c9c16a41bb812e06ea8afc21b04e506ee09081baa2bb0cfc89fc0c9117625d64c98860908321044ba48d1812e06ea3a7c8170e9e2032422c84511a108b689f88d2845708ac11687aca2b7058c1e45159815614e28abc7b70fad44d689a88d2a2ab1f6c8a9c387229f261c462c997118924a63d9914e907f262441f88eb08c1211e4948847130a1f6a8a8c4290fe9453e1b68396a29b1f1c3d7882107b61f9a8a5c84711cd0fb620f813f07d9452642388e708c5451e23191458752450e47388cd933223321f6c7af06de0fb41cb51418f2a0ea289fc999118544f61b38386a12f17842619096a27705441d44aed8c522bb289cc5810f1544de3e1880c910b05440bd48439086221289ac999130944ce4cc8928a2631044209837b05a5231e4c588c6869f0d841a780e6a25f00cc01a8698a25b08c419482d2a2571f042f281510b6544a63cd90baa24f0c9c1685125864a0b4a891c591224312a400c88f7132620a288fc71f0a2a14c288ece0905c6409a112c2250446105288dc411082a0264111832705a50bc611182f105a1445e2af9116a23317342e2812aa22f16f487351158136156424b851aa2271ecc1f184210729444644d910f932622ea886c41d0829442e2af81f10b9a197246ec99311b9442640d84230fe9441e03a84df0f9e1372882c06f01fe063c0445103920a44064b4887ca1ff137c87ec6bf0d921eb287dc41b06de0e5287cc0d901be00e2113c225044e1eb22eac7cf0baa01d42ac84dea1ef01d42ac84dca1eb156c28d50f38fca43c60ce860ca1c301bc08290e0a1df158c07350ed823e167a875c7a10f4e175a874c55521cf079c32e50e581fe438e03790e18336022286fc1930c1924ce4c98932a1bb1ebc3e187e6a1b719ac86cc5550b09435e3e486f08bb7176c3d185d4a1ab19d43fa50d38aa6434603a848f09bd433e2a98584a19b01bc2a984dea19701bc0808088a193154c26e50c78b2e16643d5879d072a431613482550071430e3dd85f10fb54306396879d217f10ac3fa50bd8f3a42ee21287f4a1730ca416a50b784520b4285ac7d90d4242ce4c38945932e2512858c7ab0f460f7414383c8a15f1ee42f587daa15b2ee42f18ba2a1571eec3ed50a98fb61e441c250a786721dc2852c36b085e0ff2851c229064a0a22850c33905c9) (q (ReplayFast.packedGroup 6 0x59a444c08904ea22247a592891a754a3634a8038a5134a24945c1851ff94a267db81e300e2059c08c8e71007e04240b6806b03ae023c186928b201e05e4944528b81e2170c2df90092022152c06488611326212403f84ef09d640342959004a51300fc943c0f124ff46e493dc84b116f26544378132913f25dc45b488981220c3404482751112086c44f8171030a05f4426898311560af41fd8f5e909b21346ab8e8922bf03c48dc489f8436078c186807102ce05b401a8109023243a46868e4901e200fc44d889f1ebd226e10d806b0122077c7b985cd0b7e3dac7b884f100fe21244c9889b114e457c21d82bc913f343401f80f1043602441868071113e0ae416e82a31e65468629690d4915311ec3fa872907c609aa44fc21b00d6024445588a913062654418884d113e218c00c807f2342032425e86ad0a76137c7b54889811209d46968f41111206147e5488987f6075c0f180f900e2059c0b6810902323994444803f01e2019c0f1809108be084c0d3888b1306213403d807f02f23fa42e186711fbe13bc7f34889807e04241fd81d701e2019c07c8091061a069c4458889130626544268863117a01ec03f80c9068605e429d87670ad63fa48148fe6a4ef01c40f1818302cd02260448274a4bf109c39682fca49f0b7c6fc5213821243a2907c09107f60af4457893910ba43a4001809ea32f0b7c16e8dd0a1d302440eb83fb21d1221e8cb88a8811301c40f1818302ce007c038818301fe022213ac275110e47fe1569040910f221c7aa8fbf1fe23bec04781d707f6044418b821b21d343a415e51ef9f0a0a847fe51b381da01ac10b82e3008e484c13951a5857643a64578939111e069a443c631110e41b61568ffc910f0c344438ec70746086c048806b22be227c4c188ab05720b74446cf3305423d7a443c21b01220c341fd82bd1156260c44f806b061a457c156927690ef19ac874486985423f2a318c2ad1f9509d631888691fae40847b190011ac63c4c8d98887111a04440ea80f10436023c185806b007e46e44248993105221dc44d91b70032055c13a853b0902131c2d0906f00ea1396035906d09ca21243568993234941b603d8043241e41b2443c887236705cc446c1c91d25221e08881d501e2023c0e48e93237221244c98887035121a631888691f7e3edc6968f411dc202441fd81d70222069c07883fb01220c34445888d130625a442688ad057a001403381c9249e39928d8c1c91cc921a6318831710d20e8c7638eef011e0fec10d82bd115e24e444781d7011e07240d3810d1c69445e3ba90298ce21612434c31710d234347aa8ec701e2076c8b88173167b07247244869862e01ac047886903ae0c5c7f88eef1a7603c4471d17102e621ee0e48e708c6349fc31888e31f7e3edc6968f411bb60c34048887a91c70e8c93d8ec68c6349fc8d9927f2362023c3188fbf1f6e34b46ed830d10f70fec078803d05be47bc15d463183ae023c03583170c62351c7f88efb1bde0fec10d811101d600f415e88ab1152260c4ca883110f6227c431801902ba09ec0648481098e1684356853b2052237e03a84e48c630c5c035808f0c6221a61fd821b057a22ac4c1889f22bd18c618b81d7011e183c7778d3b1bc603c48b8817102ee403c46f863103ce19a48ff8213222e197408290090b42403429f922e8c63075c18b80f122e205cc7388177201e05c47fe803d00d6023c80886310ce619c4407900d0f86497c1fb886107020e444c98f851126085c17182448c634044434831700d6075c04788e3245e14ec3188541167a40349419285820a1612471c6330c5e032459e88612506264c59f88550672027a46fc111062e01ac0eb808f0c1e117c434901103ce19a48ff865d0b4210f40ae919111bd21a6088831700d6075c047843d11be238c4c1893910f621a40ae8633019149fe7eb90211ec640046b18e030616023c10d80f124fb00f48f8c2df23e146c693f91b123673d047aa8dc71e9601ac18b808d05be46ca8d8d27f011e075c93e81d7011e0c5c8d88ff11df60fec10d8111035647cc15e51ff80d614ec2af8563231a40243599012a363075c04791b1022247fc69d8de301e200f40d488871326215405051ff862e01ac0eb808f07f647fa8d8c31700d6023c7778db707f6457c16f91b105754a0e3a49281902e204293fd27f1e820e8c763527f811e075c93d927d9f7e3edc7708ddb061a0fec08882df03560aec8f9d1f3111949ee047831707463bec67a8eef1b6e03c41fd821b007a0b7c8f782bca4f324e447151ffa2be06ac451d1ff114549de7e583a31e0d49d60ed91709233239448c527390aa49c64c98886a4df023407682e3008e027a936c09703da4962935c07303c60ed40b3526983c6039a933c48f096947568ea82bca173026485c5265a346498e0358274a4c301bc044525f81ea1504064486790ce032292ec10d034d47d603591f4a4b7041c2a980e6a4b3041c92bc55501cd487e00c921f10b149561a680e690e725a44395253837e14d2928c0912391493e0b9807aa49b23fc424524b92f223cc4788466a49345e4480524787ba0f12919c489019248cc4315245812a026c29a521b8912486a8c6d18d0191490e188915ea4832404488c995122148fe04c831d01cd48f603380c910c2264c424807f000a458a91dc35901cd) (ReplayFast.packedGroup 6 0x3e1225fc06b04e622848b2910110a247a40ae853b0b4201fc41b84bf09021374804488d86160a848d98f84879710fc10d830b097202241ce83cb1b8e0b7c15c88ab239a44921e5c21b06160f2c15e82b907f60b7c70144b9887e02241ce906d111a10fc044889b1e9612e469d48639142238421e44b9861603c4471900103ae023c1ce81c91ce2043443184b89ee314ec35684c12012170c2714c85a342161225cc1c91ce200fc078830b00d609cc44e916510a247a429d8c8502f201fc416900f090212e47b89008990b457c43d48e3a002075c1ce88e31ddd226e21f888d0112086c048830b00d60e7407c889b1ac63d8c64280f1224a22748b291cd235e214415c82db05ba07247cd8e9300b6043401f915f105a01fc0b8817302f20734789904120ea078c89391a903b241dc33491632405449e240853b097241bc7b8c5c309b9226e1ce912703c603e410d8091061601ac892889d22ca45ec8e691af10a222ec15e82b907f60b6c16e8d0d186e072479980f11c92016c01f915f00fe05c40bc81cd1ebe3dc489691a903be226c7b981690cd2458e01988a9042544b661b80f9225a0d0c22f8213234219a47b785411ee544b629d87670ad640a47b7512784360c2c892889d22ca46bc15e83fb1a1a3b1c0e480f103b646740b98e48a24704344c5488d887e02241ce888d20db40847aa8ff106260fec10d8fd7857a0f2e45591cd04e50f0e1e187a507952236836843f061602241ce821b224a22748d782bd05720b748ff83fb111910fe7a08fd71f6e3efc1fd8313087e376c16f80ed0576481442e8fcb2246258c69651239bb603b47db82df1e820a847bf8219224510fe7eb8fb701120e748d88f41021a075c18983fb034e223c93c843e905f024c41745cf8612173a891c313241d43fe046919aa1d30234911499980d6458a4cbc06b231926562c79122932701d487f482b80da20aa2eac5d50bad262e18990e8930703cc91b49818126486a4bfc317245d25ee03691ce92ef151c8cf496d811a47da4b5c07524b525a629f922692c70234905495f862246d203fc06700fd01ee033807a8103019c040407d80ce01f20d3c08f034d09ce0358272814f023405342b981220ae20d4c08f035106ae04781aa89a301b426844cf80da133a04fc08d013d14160498504899b01b426644d580da1352269c06d09a509de035827684f701ac13d427980d609e20aec06902b9055e034815682b301a40ac415b80d2056a0aac06902a9140e04985028a0f024c28340a1811a0282052c08d01490af604882bc8a13024c28442bb81220aea4acc18524d5254e4c58952928f262c4a3448d932e123245ac997116920c64c18830912f260c44b4871930621c249fc993242d20a64c98828921f264c4b148f39326243a478c8f311e1236e47988da919723cc46548b991e622e249ec93f1279243649f890c92ab25dc4af494f92ee2552485c977121525264bb8948924b2664492493b93322562472c999129d164e4728592927323944b6493791ca24ea496c8e512592486472892091fb239447e4931927225aa491c969124523d64b488f4925f25a449b492b92d224aa41dc995107520b64ca882c91f3265447c4895932a22523cbc9810f2d249e4bf8796924b25ec3cb462b925e18aa491c9310c55164e493859291eb24942c9483b9246164a246c8f50919006641d8018906f20dc00c483390660062418c831003120b64168018905320a400c512580d6490a887c11100d245f287dc099225943de04c9124a1b7026489342f181320bc2864c0752191433e08090cea16f041486d43998f660e62144c07305110b6604c82d885a3026416842d381320b4a16ac09905a9428e04c90b685af026416b44df80ea137a0b3c07102cd05b6038816c82df01c40b7416b80e205aa0b4c07102d11aae3d886aa872f1ecc1cb439b8f660e6a1cac7b307291f9e3d787e689c301d427044e380ea138a26ec07509b906060c09200954f1ecc87d48af892e43da453c05721c9222603990a290df14b43fa427590321fd2064c32f23b1022613a808901923f5a2e7d10f057103260648185208103268b98e931ec647fc6b1803f204203c408681e32002086c047830b00d63214038816702da00cc00f81250246189c06480c503b241dc2df85cf20ea1eb40bc91b91092212c4c98995114e46dc43782b9154e04c416d82dd0d120e041358f9a819300fc078810d0436023c185806b234a05e483a85c30b7e41bc0649076909b1ca43fa408984ea0224444884d1eaa351c7df8ff11bde023c0eb831707f6086c07582bd115e24e4447901924ba483c73f82e103023e2c909c391242549fe03881e3030a059a909c05f23e304640a248618b86382a426c84d1e964a2c7db8d3b22e639c40f1807102da2184431c2171f0a0a8c7fe486181e201ac0eb808f007e043418691a502f2403c2e185bf20124044064c54b0192458c430886313262654424882d00fe12f400c51a581e200fc086927e909b45cc1868091109a39247a08d0d1b8e00fc10d80f123e12136048917303c60c3403881d707f6469410d82bd1156260c909816702e206144265213861a086c90951a58122376c73282df021a46928b9c1e300e205f48b9488984ea22247aa8fbf1fe20c5c10d928920314976047925ca51301c40f181852426))) (q (ReplayFast.packedGroup 6 0x117419791b5021a46de01f8132a36b49c48c38e351d5e0754088893f02ae06a42a1854f0b42183c75488771d594696078915f010646cc75584f909e23aa48698ea085f30be48d251b381e2457c03d80431d3146c60b3918d0e521aa429851a58392467e8d28e889aff03c418482dd1bb50be607c81e504360c2423782130392073469082f91afe21248bd8273073a20643fa87b30f5e0fda6bfc0f905f207340e4821301e2457c0418c1b233e1fd4754867309f23aaa690cd2105ba469472a4d7b924a230a690c0f104360c246ed82b91caa22ac8e5915e85ff0bfc69080ed197e0ab46fc4d21861235ec65f82df22c634826bdc2ad054a0c248cb8df922c63e4a17fc2ff011235fc07a843f1af6072466d8d5701f207940b8846f0426073433586750ce235f40ba8cf50766475c0b68123082a408622e87cb1fd70cbc4054d7f81120bfc004842d087e072466d810d0c62348669082a31aad1cde1d990208c63086c035830901220b74318804b12be0ae44558897239a20c4123824504e61a0c1b387bf08c623a44a2897d090e1a7a21fc0f902e2014493042ff8012022417f80ed087e32fc39b82a11bf135c624184ce8e6f03b410d830905f6465c15c88ab239a09cc1ce8df908de06648828a72887f0bfc07a80890e6e2fbc6bd81cd087e0cdc29687f508e62dcc3ff8714887f022400487371fd603d46bd80b701d2086c184895f05721ab445591911aae2fbc0f2846f0392336c086919f030a067467a8d7d02ae16842d285a71afe35c42aa8877087e237a8cfc1cd05f243541094feb843601ac69082dd12be3fac8bec1c919b53fae1848d2105ba0ae445591910d5a03d46bd8bef016e0244086804b1aae20c42408feb030a33d40ab85a1099235c42a988de9fd711bc0f280e91fd3084c0e691a08ef30fe4072845c8e6f072407a80890e6e0b7419b833b0ef20a847f44779839a311c7d4852d0fea11cc5ba8b730ef21c5239bc009054a1cda7f3c7cb10151cde10d8309057222ac8c8895f0d5a03d405b806b01221cdc0c1819b03323a24783905b1f264174086804b02ae16942d388310b42417c82884810aaa237a39bc05101d2498217fc00901121cdc17f44cb8232059a17fc21b00d60c240488fe7197e0b7c4af82b90d5a22ac9029191239a2174139839d05fe45cc67a81d50222055c8f485a1099614ec6b888df0902123c41b80491ad10bfe65f82ff19b53f9e8828feb22fa0a846fc82df04360c247f3519d88be493c2e7519b8ac2039a8bec21b0612466c22f91970572360445591cd04e60e745398199233929ce0f28a7303a21fcc20f917d0e29467610d919b06120ce47f3c2b9240a21747f3519b812218c42e782df1ba13fae10d830905b60ae4902885d05f60a847f3ce891bf20bfe022809e85f70bfc3f982fa8e6f072439b4d81861246ec15c4737801202247f58d5719b61cdc16e82a31a4122f638f87f48e6f11bc086821b00d60c24048895f057222ac8d79205232222f41a08fe7030a067467a8d7d03aa055c8f485a50e6e35fc4048d809fcf086c18482b9235e22f41a08bef01f2079410981cd1fce348417c87f521aa1ffc6bd87691b013f9e45588711fcd3fae8cd8fea9fd30b747f4519b85ba0ab47f4518d8066048c1cb826aa307449443e910ea2fb0cbc22e4feb8012086c18482b9115621c41568e89021a3f9c7f4c2a51f253f9e02581329eff1aa425a4ee187f2117c22e4ddb84320104696c2b9245201ea434c721060118c604882dd0432173a004c0890c62376c07682df03ca0c24048917d1efe3f9c7328045013e216442a91cb23a60ae400488691a5a01ec0b8817302f23f2c7708fe9076605b42df85c31fd63f7c0ec854b127d3f9e7e58ddb22fa3dfc07682df03ca0c24048846f030206441508ee11a5a01a40ea803d230604147f3809f10b2215442e91cb127e230403f856b068145be8b7807aa30700f403480ed05be0c240488213013e216442a885d239624fc460807b00fe0d040bb856b1fd219c47f3517d81da0b7c1849163808e086486ec2b9155f481442e809e8c6318c404490dd1f952a2624a84930f590be617c8aaf0e3e29cc19c8a88955f1c9438f8aaea1bb0e741d981c91dc239941568d2d01e205cc01f807b22de443a318c6311f9523863b485430ae9223640a90dc8c6318c469680f1011211bc44691b1085a458c0c288e11dc1458e23780f903ca10b410981cd11c23b84810d1d702da048c20a900188ba0cbc7ebc8190f96192440548e1807e04340ea817300f62124425918722d605540ab813106ce1f041c283a7119a230a446c0f10612010416e8219057222ac8e5889700f609140b8838103920fdc73287e502f23fa221fc59b0c4d0f2e44b88aa8113022421f83cb1eaa3fc4810821b06260fec1ce8fd6897f0c2c25cc0ed008e0b8c87f43cb811210fc1e58f4b0972378c25f9001073a223469d88e11ff944b68c1915e91c300f407688e1224f238c44e4f85913a215c05148e1830a075c185839d04e609e410b8f8511c2484c7385075872241b602f814491c300f4076808f061601ac8d5803d01da23847b8c84b11c7215c05048e180fe01ec7b88179201d22368f780ed0616011c10b82e304e6227442b809e897f40041e18eef073a03b418581d7011e04444468d3b007a12fc10b889b8546) (q (ReplayFast.packedGroup 6 0x2a2425a43bd87820ef43d64f8b865e43ba7a5c55f0b9a138a78bc6890e2d0be600482f91ebd3bbe90c85729ce33b5478b8f1d18d31aa493347798abe1372004c779001231a47df4defa4e206a26a3c2e122c531a67f8821b062237bc7388d471dde0b846344f4190e204ca777c03d01d64372738cff104360c446f782a11f16011c17082b9240a21740534de39ee201ea44dc36907f921ee1ce845c81130b7c86e400980120c2c3bc80891e96371c10d82df01da0ae4902885d10f6258c686487b8542458c799408980120c2c03587790112023c17c8de301da07941568d3b007a226c0b88f411dde0ecc0c0816d1ce205e480785bf0b86404480481d90a9624fc42a887a9e8305c423781e5011e07540b981771ce2403c8e18de3007a4034896893f109201fc27a84ef200a4024030848f096a1ca429a489b855a34ec01e80ed00f6212c42b887b813e0b8c44d40099e8200247db477981120ab443d8fbf0ef2351a7f5c385118a23a42304c6985463e2a3bccf551fe246e40e48efb1cfe05cc01f877892af055c88088328ef3023c0ea895702220c4410d9183073a11bc0f28c69039a173c3bc8c859e4e03e46424f278f061df43fa495788de03e40f28095206203cc188806b00f6212482f893f01ba3faa43dc2ad011240cc7db8d3b10f63c9c80680fd1e960434078808f061601ac04a81e523723bbc0ea817322be21248c39271127e055c2d091c72026153c808895710ed471e29d832f01ce01d440490090a964042896c5430a82404c40490109e4f03c47a5808f061601ac04a80f91e4e46e477781d502e644b28dcc46f01f207940c28213039a1cda793cf270a7e01d480451b5808601ea819c0ab206546c682f8848a06740cc8d851a589f2020a819c1712066086c18482ad011210b417c8d0d1afe06440c28e491d8e00fc8af810b234946ce3f28608a36340cc10d8309055a022421682f91a1a07942378213039207347248737007e3b1c0b9810b1afe457c8d2c8491096474c8b582bd233b471c098519782ae45068c3886ca06700247a04feb8a823fac0f99032a06b16ac0ae4feb8a76150c073832f20693c9e2a08f2703e64042793c53b0a86039c19790129cab00cc1354e198276093401c4e178a5a385640087f49a433fac22e4a738b7e05b2430c1330c6321cc419448d8e2e1a2434b826a85ff123c46f42f985f20bfc0788009061202240f2848d01a2041431881710416417c424807b1caa00f40c88df88c6303c410d83090c6221846908df890c321840f280f1061211bc0c0905f10aa3c9c0f2821b00d6024470a8db703aa04442e783f908ba0e74892916523d215042a18a731c31218610d830910c237e416f914123a60ae2430c1e501e20c24237905f109245046cf8e15007e05cc0bc807f1b6e385c27783b310c205b28a0c85501e23c9e16f89628c6303c410d83090c623c9a6e8c07b007a37e2318cd7f03ca03c4184846f20be212403d80831caa00f40c08db71c2a37448c184f907220e743188e16a0bf086c8bd91d304e60af41ce8fab87f2117272ac0f122be01ec01e8d9e891b0be417f80f10012086c1848089091a39540b881911e4f37e4696c2df007a34b272ac0f104360c2472a8f271bf2079410d806b012211bc0c082131b6e197c0ea81771c2e19c43348e151c3215048f4886722ca24bc13981510c753c9e10d8e551afe37441518df894e7202470d448d85f20bfc004848d02e23c9c0b880f1043601ac1848091030a067453982df1b3e36dc70b810d007e457c0ea8849127e461c8bd88290a76055c8d684810b42169c35688df1c1529ce10d830912be0ae435688ab23964692246c08905f20bfc004821b1caa367c246839d224a4594428915f1bf205cc1d98db6891b002410d82ff0112395417c8a73091a37e272ac0f106123486048927c891b079410d830908de084c0e887ed083e10a422e83f7065e1f0c405866b0546465c72a848c94e702240048d211f560744215924f14e53eae078821b01224672793c21b061237e474482df22be395691482b89a430a8c69049578c1e06a2318c7e507ed173e0d391f305790be617f800901120be472a81c902e203e40f280f1043601ac1848091085a3a24086817302f23c1c63b905d0c623e4c0e685cf0426197c33886690ce6416c82f87f503b21504297893f12ae41222e7c1e500b60734048845f08e6173c3fa82db0e5214b48d8918d07820ef40b483970b763c8e113826a9cab05c407c81e501e201ac184809108de084c0e481cd0e6e395401f817302f230ac79286710cd219cc7918f270fea07642a0852f1e2e46a427a8eada39601fa72ace3502ee3aac3388ea91836197c0ea81771d5619a43398ead0fea1504297893f1d32255e48d8982891b05c4078842d1caa043401f817302f201fc8d984f5091a13bc16e8ed51f563e8c1d985c302d9123610d806b061202444af82b91b0222ac8e6883104e61a0c25e87bf0ed21adc4a88957091a21148a051b38c623ea272ac0f10436395475482dd0082257c6c0807f0d5a1da427a84ef1d5e3a64750919f8ac2434217cc1c905f246cc8cf48e181e213e447051b381e211bc0c88185033a46d48b2885122be020c8d98eab09f214ac75451b583ca03c410d806b0612024413991ad073a1ab48d288491096474c8b582bd07f2) (ReplayFast.packedGroup 6 0x20763d7881d20094a5638d87f4a527125c26f5291903a1fd2947c8cb07094a363d486aaa5170dbc20a528984ca0e6293ec36f07310f961f2839aa4ef02cc0da81d0a4d7058c934c7d30bb9497641187f4a4b710843fa525988420e5a92bc1b5249f145431352438d121c4291dc5150c4148de0da8622923b23e448e522f8f622132913c8250fe9488e251869ea4371a3434580388df7024c04886faa42f0d2491d5213883a1fd2907c80b24171d543a991f6a4031d5407351ffa292118a8fbc20703f2039a8fac33905cd47ce1978764a3df097c1ca51d5840e039a8e0c42d08c546e61648712a3630b24207519d86d210028c1c22305a5459e049809121b9448e4c4895ca1df201c20850dd8cfa1bf284cc7cb1025423e0358907234e45948d4800f24c5422e0498549127d41e604a80f901cd41de24784dca0e7470428d4df181e603ac0788df0a0df133c824d24d00fd41060f3810524ad409e03485ab12ee440c0ae500fa30e2152806c68f0e213fa6076804921d13eb602184eb099e493403e4fa99f4640b427b90229f4713ac27890269f37048493b464f8c9e3e4e2ca86209eeb1cb429b4f7383b60e8c0aa4f6f9afe0c4410d803f22be042c424884b22f6474c8b59125057a0e8c8ce4d2d81e20c4410d8d2c9ed7165431f86208ef3123c2e687789e2f1c7478b4d8185ba08646c04f67811e01ac18b81d722cd3d8e33987f49e67010403f4ed58d2e4a32744ce890a82152c8454e89a13214fc8474e358d9a1b4c3d64df99bf205cc0bc8f249bf338d40bb8eaa9bb70c841b14ca18c9219da24dc49b09321eb261bc091062602d44358017167b242426640fb81220c4c8fd40b988520e5205ac09106260fec8ea4009801202d41548ffc816b03ec05b80b901d2403c0048ca101e603ac05a8f6f1b8e2cf404a803f186e0c8423881e512d6417c7b58849010213ac2958f66986f3d8c6ed8ec71ebe078c61b8479030a3fa26edc3a30216449443e8154816b03ec65080eb001202d41548df8816b072407d8ca1201e002405a80f305523a2482d832103ca02544b580b908e2417c424803f01024144275852b209102d607d8ca101e602d405c900f0012376c1548e89021a00fc76a904088ef11f423b87f49dab086c03583fb057a22ac8e591cd106202048d68481097a1ab470390509ce302cc1b14e078aa6137a6edc21b20e6448c7544dd18b4a055a650c00905560aa46ab4c2b8ea6202a17bc07501cd03ee07d900d1ff90a9e10b920d22da09ca14ec36d072903ee8078009053a0a9c17b80fb1b8e00f4188821b00f621248e98e0681f70bdc7af80fb06420c44236829b1e664834615884903a6417a615c321062202440358ddb241a0b6c4248363127e417c7ba81f31ee513162af88de85ef0bdc15484c503a60c8418884711da90bde15484c503aa07640e98321062202546e8847120be212403d80830076010c615807105ee40247388f9a85ef3eb465082f698573e4c61582f69ce303ec04a832109de39c4749829f1f5a157c7d14f9b9f52327417b4e1b8d6613bc41591ac9ba3074c1908311241a2124238905e9837150c70d44c5983613146e8884b10ae37e4789c03d01413b5682f88491ba1131610d8311098a0af41fc90dd08da0c8418881e520be117414d8849073a48348c18ed49d2701c40f780e698370c84188847103ca46c4906807b055200fc7c982f70392306a701c66b04250a9e1538e030011381e15c82e11e660a6c7af4e0385523d7a4c5c7cb1032192440742a78012040c1534789807a13d47b8807c89cb07c40b342a7853a0a9c0eb84e503ae0724749810d007e49ec03d42a7a01e0a74188821b054e131415e83fb09cb1e2470144c58622024403588ab235e472c8e691fd00f6020c8d6853b008600f426086ad1c0e434470542a78012403c14e82a721de1312263c71f0e2d131604a80710622086c048806b03c60724749810d007e01ec424917b127e20a48d6853b0902131c073906f0646139483c85cd0a9e41da153c2a721de3c4a153c311237245c41d1904102220a9c14d8f9a854f0c448b883a3043602440358041241a21248c3917b127e20a40ab91ad0a7612042d084c50d5a237c837429da01e002414e898b054d3dd62a785411eea1dec7b7498b8206262a8e7c46d08b9262e155898b19ea355c0f7846d21ba0614109841f0e6d43760f7832108da0ecc22e4fb78e36358e3a487149317079423883210622086c0ea81110b9e0fe422e839d23050a76004829d054f34341538f5e853b403c10d80091f6e0a746b1898b21ba000c8bec85501410a761888d47053a0a9c7c94fb7a01e086c7db8d63197e262c086917c9f6f403c188821b239e380c1fd898b23ea0af40848db7115649dc8e68fb6a39f0024153900f0392410410d898b021a3a228e3c07124d146e60eb81d51e251e2601e8de28f031e243c087f4a2c7206c406512d83e61172877d0dd109201ec0018005131543761fd831324e2474c808801305790bde238832101f6073417b836320671c94818c8170fe9404e3f2860ca0230fec0eb81a6a01f3f2c806c2a90011402619081f324b1401639287f49f1707cc7c543cb84320ae41e582469fe3120c26642f98e96039a004c00905f24062064c1ef00e203227dfc6ad09bd3ede1ce912485f3002417c8ffc8783)))) (q (q (ReplayFast.packedGroup 6 0x240c6848043007e369c6cd85491a7b14746cf4d0981e201ea557c15710f245ac6ca91b7196d25b63b3874490df055c880884f10de331c66080f51b9121be6f88de9007e457c03e8ddf09f237720a9c11708de1eac0ce87a5030a175c2ec81910332054c20181e5071607440f280750abe115483c415380d20e740f2838b101205c43cf845d060e0cac19083270ca2200443781cd0fea14bc293897502a63d2479d8e451ea63d54048821b021600fc4b6497580d2332c6868d031a0234240858093043601344b6c48510c1054e078806912da391c7268e4f1c863924720804309ee1214048821b00fa21248458153105125b6078810b007e4a1c01f8f451e7e259627b927b00f921be6e18dc51b1a32bc6e68dc11a7a3dba1c5c1270816194446842bb83ca21ba08bc39d03ca11bc3d5819d0f4a06142eb85d900ea157c0c8811705760e2c6d8832110df1174201840b03a10e2e3d287ab033a06142ec80750bae157c0cc81e520f20c84676838b01e63bf4357c79f039a385a1c5c1850f4a1eac0ce85d900ea07942eb855f20f20c841958edb033233b401f83271dce0c1c0b8838b021a06fc760438b8122086c035807b109245ec41491ad09023efa15dc1e51c5a362c1909078822f0e743d5819d0f4a06142eb85d900ea157c0c8819902e20aec183832b064e0e2c7148d8b1c56332407888091c7a157c3cf8365085a06fc0e68e25022e1abc70a411780f6045c42546af808614bc71841178122086c035807b109245ec8d686ad0f7e1abc1d488cf12fa045c416848109bd0e2e1ce8191030a1eac0ce87a50bae17642af807505760c9c195830703ca20240cc8171085a25d432888010716122e09388d087171e943d585d906ca122c0e6886f0715122e6568daf091636b21c5c79f0fea0e2c6758ebf007e25921c5c7a50f5617641b2838b007e122c75e8965821a49ec01f852d12d9122e01f806722be086c424884b23a645ec8b591ad0f7e0ea44678845118a23542458d7f057a4774098810d07fd122e04886f30d0244544b286f51d9a1e5c086848b10512596763810d02650e2e3d287ab0bb233f4674821b0a5a33dc3b4854307161bcc37a911519e90e2e3d2879f0f561d0c4b291af05724adc16d8ce7044e016c1c5872904d521be3cf80f501e233dc4378cac85770794237845d0806102c15d49758816100c3d287ab033a06142ec80750bae157c0c88455057525b68af807d1dc613e477242bb83ca41e40e840c38f5606743d281850bae18b42ec8191033205c42d0846f03ca0e7406580d101d2041407c810308ba194440483f90812102c1be837b12ea030c15d8d8b1b5e32b46dc8dbd06123cdc3b485431092243c3a186f30dea44546db42bb896e01d4713804505763bc467b8f2906120b7c4b6809f09ee215478c91d3091e39b401c80631dad0aee022807505763bcc67584f90f1225b477582e3091e4b0c76742bb808a0c2416f8e3f155e0aea71fc2df0de6445471f8cfd0dea33d271fc0451c7701ec425885712c5389e71d8e2b1c6e332427c830905be00f403e884923a639b415b8e2704360a3471440c38b42030c6f4808d1c7e39cc7258eb506120b7c0ea811102ae240c43c8549235e3d0c7544e3f811a38fc7218e7703aa04441878dc89c7f023418482df1d5e393466584f9007a01f4424885323a624847368f471c7e0a347204eaf83aa04440ab890310f2150c29e91af1d5e3d0e15d86f3222937a66c98da71b1a3684048830903aa04446e4c5431205030e2d0810b018637246f48de51b860c3c2a1808f03aa240a6e4c10b01220c246e481d502ae240c880884f1e6e33042a18cc69e6f00fc03d4dc9861232bc6e48dcd007e01ec3b485431092243c3a18d3d8de61bd488a8dc6818716840618d3d1d0a340c68a830905be1da48dd8ef79cda0adc67f821b051a3402481c06912053a160858d4f83aa069c90381569a7b01140858d3d1d0a343a061c5a10186353a742c1d505be069c939809e9a9f3a147bb8f4d1a9e0c3c16f821b22be48a415b4e85808a3bda6a7c2971e85030e022810b00f62124428885323a6461c460892102ae030c0ea8d4f1e8e3a1414688e11e6e39b47a84f4791c23d4416f821b056d3a164708f469a9f3de47a7876905be0d024bac9751a9e019c742903d1dfe3fd481b8f590a860c54085809103aa45d26a7cd051a9233b46a78d33011e04340ea80690a860c548ba4e85807e3d5c27c807d109249c47428f491dce04340ea81a69eaf00fc77e8f571def042c0ea8f411116069a742c07523a63a1478083151b6239b477e8ef71da2123c961c06300713a16487918723a6042c0ab80c3018a07547ad8e85057a1d1c10d86ad05123cea742c6f30dea44547aa4e6d84320b8415b497599a63a0c7168e811b2a3a147368e4500ce13e4046803d0a860c540ea8974a58311741978649257f206440552bd8d224aee3e887ac9def36c43c48ef6a57302b4180488786120cfc44382b6a56f0c2410c82dd05714ad61719199813e46641a052b38ed20d0a958c1e9024205ba957c5bd255b157c27152938ab24a4a71dce391c7616f471952ab86da10a41cb52a983d61034193845ca54f103486d52a58f8e0f543f352a3918e23aa950c44106ea103a94fc67b0d414a7609f8396a537095c1ca529990421fd294bc5950c45) (q (ReplayFast.packedGroup 6 0xdf493f8cf508120fe43d480e9020a03e414b88ad1a062024328800b1dfa3f0481c8ff303aa044443783110436222c8c088670b9e473439d91ac80171684005811110de353c8c0817710b6343c2de8f131be5002e7738db11db63c0401e83110a86002c77d8de91c363be2458c6190a0522b623783f701f2041407480d324fe0e2c1fc8d0510121944456897503aa22c24bacee31b723bc41858d009163019c2d0886f12ea460442d8cfd007a22c267ec86f111647348c08111011e387c6ee8de51a1a086c8d688670e76173a458c09f05be0b8c739906d1f0d22b6458803d19fa22b44374cfd807a343c2de86e709be123c67e8c1b89f213d478d48b180ce306c0ea88b11bd2343e3f285d89837306c686808f235247f48e6917910de36bc6d68dbd116246b46f486b31b69306e29f8543183637a47094d0d86120c2c6ea4c1b8a7a306a458cdaf1b5a36f46db83090436150c3b486f5057a1d0c49c88b092eb04344ba4d0588de0fdc93f8d0292eb05cc6a74403814a0e7423787ab0f4a00241c5836f07ee0df493f8cf5081610241fc87a903ca100c10980e9020a03e44ba8d038fca175a680c03d05be086c04f91ed056d33f67b8807e99a31b5c1444975901219443f285d91bd20a8c14b8cd112ea37147aa8f491e763d6c79883110dea351a4bac97506120c2c79c497599fa370c7a88f4d1e5e00f44ba4cfd9a0200f467e4d019b9a372c6e38dbf0dea05dc6bf4cfd85be027c42c88552396474c03d8e6d02ee3cd2668cda91d9a3afc7608ec91d7600f418a89758ed24ad2201c39d08de1eac3d2800907160dbc1fb837d24fe3342052c39d08de1eac3d2800907160dbc1fb837d24fe33d4205840308120ab43d4879f03ca029408b8caf19ca03e40e48213199617ec40f87f51a22175c2ec852f02ea202431f82971bd225d267ac1e5020633ae1098cd18bf6331e32485d68717079422e92c101a2084a08bc08f055a1ea43d287ab08de07941fc840906de0df408b821301d2041407c8cad196e32d4660806903aa21bc184918110ce15042a18cc51012331a08bc46f07ee16842fd85d70bb2157c404863f0cd60a8c3738de90e32137c0118481091e051408b838b19d633dc6788cf919fa33d427986f5171d0e2e0888d4f10de223c448920512320e2c0ba8cd119c6336c66e854319ff1bd4282438b9b12349469f8d7d0dea4ada08bcced1a96334c08881751a9d029600487a90f4a1eac23781e5073a027408b81a1014a4b04204840306de1cdc1fb85fb0bae17642af88090c7e19ac3738de909be06662478532814b0e740048117055a11bc0f2821301a203a4081845d07f21024201836f06fa49fc0cc838b014a33b46a1886f009222b68c0815390b60282052c0e905be0c240528153056e39b442a821b24e221bc673828d19d10e2e074839d01a211741fc8199071600ec03180a110aa474c938886f19da339c1848e6c90df075408881a68717068404e82bb828a07420cccceb03aa04440d3918110b6028401d8045028a33420a9c0e9115a48148c0885d013e00ec0018045034e07540a28cc8822f0ab408b846f03ca084c06880e9020611741fc84090816340c68282df061202948f68ef6822f1e943d5846f03ca4b04204840306de102c681873707ee17ec2eb88090cd60aa41518d151a1e341467f8315018703bc3b48089808e4ad2004c7a90f4a1eac0f2839d033206740c881850bae17642af8075018620241c58aaf022e02743288de9057600246868ccb1a06345402283150dea054c19583211a02341410d80ed011100260b88199033a06440c287ab0f4a175c2ec80c3073a079423788090716045c32887a90abe01d45578de9057621bc2d08009008a385c66d400983aa04440ab887910ae07942af8075155e0e7423788091c4a336c69d8e85014e0fe4159845d06560022712c1d50222055c43c916b073a04cc70bc1d50222055c43c8911235e02346688ce3062a1bd42a485051206005c07682bd19a60fe470ac32108b921be0f2855f00ea2abc6648ceb19ca011408686af0142029c07682e119da0a6c67346af9e822162005c5490dea0c5407780a110aa474c47985050a0e002c00b908b03460af215dc11701d600f40b88de282a711bc0c882ba822f07943d287ab033a06142ec85d70abe01d40618aaf073a11bc1c58809032206640b887a90b42045c0a9808f03aa04444379079060e385470b8e251c4e38a407889030a921abc75a4e2980ea07942af907906421abc7404e2782e2055c43c916b236d3896079853d1205385e70a87a90f4a1eac0ce81850bb20e740f2846f0bae20242af807501862abc0a9811703aa04440b885a102ae21e48bc81a90c1e37a40c88199071621bc83c83212202213c8b5879f100207343fa852f236e39fc74c80f1236938561ce81e508de1eac0ce87a5030a175c40485d90abe01d40618aaf0f52054c08b81d5022205c42d0815710f245e40d4860f1bd206440cc838b10de45ac30b8cdb0f3e20040e687f50a5e35a46e0c04d02652abe04c832701cd21be0b885a1022207540ab887f126221e48bc91af2322023c03481e51012353c0d483f90c1e1174183832b06422abc4378dc1198e32cc65a821b1bd232fc37a854905721d0c19d91a89bd344546e4c71f0e25370608881d502ae4404427808f01e2) (ReplayFast.packedGroup 6 0x22341f88a1ca5c701d40378d8709de4252138d20d109209c449f52e187ea22327f5c3671fd53eb62418faca5bf01d4039806f09da13e469552d99af60e1295ad2b507ea4b6296ececd253d427e03a806f1b121acc6ba507b80ea01c4794909107461acc83d8809213d4b6696c8a1d81b603341094a1ba5ba287452385ef143528762f285e914394b764df89b50bc226ea96dc8f909514b661f892b4a5af01d4038806f1b0e33ec2d38d76a5ab09ec43e815ca5a705cc78452d19d7e1fd2967c0db019a4b3621282129d7f037c0668ebea597036c0668213084a037c964cf270b094b1e4628386936326b48ee89b0a58b01cc038845306ea0f32960c72b04ca4a369468394a56b00ac00d86ef0dda12d406f80cd0b0a01d403790531ab2412c2758a14a5431bb425a4ec181be0334760528f8616423a943c30b133120ae4159262a28f07540eb9146a287450c231527b883a1042939c1e90b86062c0b4525b890613a42665229842e481e18c9262a3db15cc756cead123d03de02880f724c143e687c84dea377158426f4c2b902e30aa8dbc10d035146d63e6880ca2770c3c07691a88c3b187446850c18a0a1d044988916a0db107c3fa50398c3206aa800c1d5022205727fbc06903ba47a27f9c5971f83127c3d64f8f819a032c248806100713e1e0be81689ef30c4413d4f7783b605727b7c50d0c9d3d6e02f86aa9eb347fc3ee4f5788b647527a9cf531fae262c3db87bb065e2ccc51e8a39178e116c3b091d49eab1e443c686230c42068428083ff1c7e1bda7a9c7b917453d4683985349e9f10649504f4d80e205a401680e69e93261c4a2869e9e8f1f244054f458fa61eb27a1c7c707be1f9a7a0c67d0d3d0f4e1e992aa9c8b1f342248e449e7f165431092930bb93cee0f28aae9e73145429b4f378d120b0c3894f358fa6174a798c7eb0a1e14d2797c7310d021bda180c42b0e5a02cc1804f01a09e357c27590589df7349c7e384eb1f913bde7da8fcb0dea3f4a778c94712e53bae33e8edb8d423b36947894c9457231c1c24a27812a02643958265060527c612b839a857708244f882bb14851d3e3e4874e944710b440642bb94560aec4ed8629144d0aee15d8a229d93026c04b86249d8f0c4449f42bb857620843e187e7040216843024ec18eea161275ec0d90196026c04a8031003a3af425a85330a6e3afe3be85849d7b0364065809b012a1ca43748a129d7317ec71549f193e23ae2757c09b01323c5c04a8031003a1c7c7574ebb8e5e20426b1c71b1ac53ae61048a2a93e327c404d8097040218a44dc8a272186276c3128627130a288c3168587226644aa75ac987118a479a726c7251c993abe25a85369d0b1eec85a4e7f9292232273bc9870fb139ce04a809703a139b63a2893123d1393e11f90b49c9b026c04a857d0a69392e04d80970c861892724c2b30df1391e3e0913a8577109404a802d003a025c1f783e30575391640d880e9c871af43d64df5884e37d271ec423012a026471e4e418e4e0c0271fc95511b1358e04d80991ac538f61a883009c5b19f43504df584ae0c0a422c7bb1089233e46a88ce908b0ea43ed8845132129963d9925a9427161429a49db8136025c2ca8626891b27f401680d502ce051c246820113b527e63d9915093b727c450587bb06d610bc8a3448d805a03540b38185030e27f40b780d71c5a1fcc3f6842b084a10a422e809b012a007404c8e2b13f2284c4ed842f1fee37d415982e114ca12347c74e2d812a025c8b981d09c571f143f34e298e921e2a713c7c50bfe20843f3422f845e08c43d64e258fda1fa41bd87ad0462105270fc091061247a270dc06b042e20a270bc54909121acc26a4e138222240a6fcd2970a3537a60498547127d375618b81df2351091610b82449b9b05041cd4dcb82ee056a6e3c6610c75371637982d29b87040c6dfc1e501cd36f629187f49b6f040c6d6c1e701cd36a682684f520c136062b084e29aff0c741758d4f84460b4269dd017207e34560f2832108e21172687c47908de407a264c11103aa01a48fe91a9239220b48e684c904f5343623188e911d623144c490a89a0b01549304d03a1661f62456c07111591dce2ca923685ef2abc07380970829045e08b83f705ee079421487b3042640041518399030206f420a83270f96192440c880b0fea1c143b987610d8a2abc2ee802921820b4a3b9c7730715339689186f899971db439dc84113191cde8ff90aa87171ca437842f78f4a0dbc1c5411783ca084c3e285fb103e0e2c3f3841f0e760bdc3d587a900120dbc205837d0e6e0aa437385d70bb24a4c2af88090e32137c011814503a2027453d81171a062cc208bc40b055a045c6888ce502ea332a17bc73b0f8a0e2c0f28213103e107c2fd87e7082a025c0d8927f05ed340e6fc8d0302e605e479686f51de5340e68081771c561bd471e4d019cea1bd475c4cfd9b4605dc6c54cf582e605e477f4ceb923200624bac08d12050bde22a8649101619dc2ed855705ed1cee0f28213103e17ec3e280990c92202c33b80c90e7622b603a85da8e7720543e281e504262abc2fd86490bb6100e2b0880a814b041407c8da0801714fc277904909a5002623781e5073a1eac3d2800907160dbc1be83f724fe0294201800b19d5173e37a8d808017023c033846f0f561e941c5836f07ee))) (q (ReplayFast.packedGroup 6 0x208c1548a0d149a35342958339060a274296fc06f00ea35dc6c384e91ade13b46c28bf5210b072c29487f48d63399433890851cca338403792df266636146ae84e7032e35bc97388190d614cce3348e64a6174b9c3584d698a7e01bc6b48d3701221ca4392930a9ad30374037802926660b4c38d871d0e0e4c2c0498d68a6671cac39382f52616023465d5327804e006c3d98144a64706d41ba8410a58b1f3496252dfa10a01bc03a8e650cd235da842ce65210a13ac27a867100ea19a484950859cca3384334802b00364c8c2778673210a064c96f84b4a10b19c4842532380ea00ac00d908120ae12d40cb867325bf1ca43584eb38dd61612753c987118a44f274ac07500e63f8c96f8fe09d1f3e9c27c8fa499c33a5467080751d1e3a8c74392ef183201cc73180db019a3a9c15182a9259e084c7298e7d08be11ec25f87f50a5e3672753cce100ea3a3c7518e8700ea01bc66c84f9033a3a9274acce100ea01bc66c8e8f1d4613e475286691d4d3a3e03a8ce11d4e19ac732ce651451338667084f109d639947598e95182e037c06680730b0a3b044eb8e8f1cbe1acc3728a549d2b13c427780db019a01cc0388e371d16399c7589323042611bc1eb8e95074627ca991c3ef1cb53ace67084f109de3aca75bc6e109693ace9918eb70ce23aca991c66b0cd23ac2670c06f19c24c8c9938a1ca64739940378ce126464ccc9938cd5266a337427690f319bd4cd60378073199e01d40388ec119c61acc0ce8a550f9e1b6c3d385d8a6674ccc99389bf0be62962999c64900de183466f532380de33849919327143a286c3058cdea64f01bc9935331811a024c655852519b54cbe0378073199e0c2c996c2a919a5087610f821d12494cae3eb9329924a2612993c6690cd64c9666f84ed19b94c8e0378ce100e2332466a8e65033a337c27685a719ba19ac5234a538f921b6a352c4a30cf21a9434f8a529ccb197c7325305846a01cc03782ae921b0b8c87446b1804e006c4fc8144829324344c74113861601948fe91e9250e20b48b286b50d62044c08a8273124a05244c287d713894306488889ca1130c5c9184eab80e63fb418580db019a05c410981c908be12e470e4e9fa1063b048444e99883e1172737ce5b259e489a735d2cf244e084a732c56f143a4c5c51f8e5d8fba263c49e86649caf0a8c72b4e5b81b603349824d0185523a0260bc02b00361ec425a8c1693af037c06685851d823afc4eb8d01083e3c9a680c0731cc23a7c35983190a9a1d9c06e80291a023a6424490c10de61bd416c8e6e9a0301cc73087871cf603c474f831901ba00a42908f271b3610ac1688e6f05be46b48f5896293af1e1c28e852b1e4e107c4eb8d011d5634b60ce92ce9a03107c06e802908560b449678171033a3a0c6d18d011a5a39d24ebc0731cba364421580731cd6399406e802905a21c5472d82df0dea275a990c03d23094c66829928f89d6412a7bfc02b00363dfa533d28f002213522b7ca1d00ea01bc9818a671aaa13e482a856f21be3a1a2b7ca6700ea4c0c0378d5509f241540388f050ade28740b9810b26322124425918710ae4c846fb81bf1eba075498a8156a64301bc03a8d55007e028298cc06f00ea355401f80711e0a05cc03d4a67a622299c50e856f26064c64990860302e213d427c807500e601c4015801b19324b8c83f8f211fc63a9401f810b096a4b9c3548fa7241a2124425918710ae3dcc8388801263b1fd40e6931ca6434c64533931109f24c0c50e807500e2182c7908ea5263f05cc4db531994ce4c4427a84f9260615b450e80db019a01d40c892cf0426182c23d8c9914bb1fd49178a5c94cf4c4427a84f926064c640b88a1d01b60334967821308f648bc98f4a61a0d625fc7b24a5d8e4a29845338a5d0cfa3d243ee531f80ea00ac00d860d096a41fa98cd31109ea13e4981856f00ea00ac00d9319136e4c7c25a9320a63f4c7c27a84f900ea4c860ce907ea63f13e42d086a9033a01d40388f211d4a3e9c01f810b241a2124425918710ae055c0ea8f6d037e4c760508e0ea63714543885319832226da988ca1d26224c5e2f68a3ea6234c0c03780751aea067498853158b42180a989c07300ea01bc6958319062e35e44048d60a62301d4981806f1aea01cc695807119e615a42b78a1d01b6033430585a1042611bc6b081db07460c5c4bf8d0b037e06f465e8cd9011a042c8e4530f8e5a02cc29c53038ada4c0c51c530d88de084a985c6f105520a8c3568d431a3a4c2610b9286a60f065c3065305833a084a981c4e709de01bc97e8d5300de139c27784ed21e635b2980c4890a05384e0ea8e12a5ff036c013906d11a14bf6015801b0dd612d297dc67b0d3d3ad675a87dca5f3036c066817104254bce037808d012632e42928d56a54301bc0388cef03aa0704683477786320c2c6af87771a81287695a8a1d0fca285403a806f0056006c9798d5525424baa979c06f0056006c27784e725e54bde9758d5493eb27d44f9506f802e00148374a618e4a1c7c53044ab808601f425588f910954bd627a8f14a5e74a846a952f180de354a977c07525de13bc27a8e96a5df01d40378cd909ce335a976c6ef149927d62b689f4829305340a48834a5d713bc27a9046a5d3212447f84cca5cf00ac00d86a709694b962779056a5c31cac3fa4a1da5c2) (q (ReplayFast.packedGroup 6 0x35bc0c886b10c5a01c43f0866f0fbe1fd426185ab038a3c1c76186250c321b8452847e181be033475947df8cde4c2c2fe8a2087430e4c29581910d62037c066807300e201947178e5f1b2e077401e80eb1efe39442608e790f0e40a21c9c19107420e4c74543a1874201bc0c884ef072633523c0c8810c7724dc31d43a1832201d4743839383264c2c33987df0c190cf627884e91aa50646358862d115a01cc038806f0f020cf499c8eb107261f842a583a11a96360c67c8d3101ea0c2c2d589a305463fdc6929165042e09cc1d18d650322206433b419181b603340c8930c87431f8431688ad0b464b7c45683a08fc301d4037862d115a01c46b98d7519e619842d28a47074319dc3f08191149e17cc4dd4393a67218b4456807500e20e4c1d084f91e3e05dc2d2819113750e8603a8e9500e242448168f2101e6150418581dd05463a3c020807500ca07244868e0e87274ce431688ad00e601c42a584f109de3fb47949037054607742d580f112c63ebc4d1817100ee085c75592870cee12f43f08112867b1ac4038833d072622a41d084eb09e24d144e18e391e36072c9a549c38d620e842d58781067a0e4c45484eb09e2270c9a2862d115a27947418e9d0a520a8c72c90d5085607344e882e31b4527960ee84f109d64d1431688ad01be01940e58a0d1f4603c44b1807705463e8464284c11c11270e0398e6913863f721d0c6b1067a0e4c454807500e60e847f18e6309ee072c5068fd887431ac419e8393115201d403883a118523c8471984f703964d2c78a43a18d621e0419e8393115201d41d08e7d1f52270e0e58a0c87431ac40ee833d072622a406f80dd00ea0194014830b074205dc7528c9903964354294907f190a147c7ba8e0f211a1c7c2a382d31fd20b7c80543a186160cf407886b103ba0e4c454862d115a45c491883a50742270c2d289bb07ea0fa4527915313c9270e03a8ea5193241c40e588190fea064423789b30efa1cb484989c2915318b445680df019a01d42c288a914963a9464c8a4c949718b445688a901be03342c284eb268a3c9c0e589d692c7152c03281dd0b56268c001c0f1061624fc4818849000601ea454ca1b25da17842f383f514b10e4e19e86b10c5a22b406f80cd00ea01c41c985851d8222a42788f050b4a4bb2454c62d115a01d4039807120aa3c2c7e790690b561acc3728a4a87270cf403a87810d6218b4456807300e201bc03288a91d1a41547858fcf203a152c275934d03ba16ac18580f1209a268c49f82af10aa1aa40e683931bfa0b6c4b148a980ea1ac431688ad01ba036c039807100de13dc27890471d0e405c7828fc918ea14a407881dd02ee16941859171246226ec157839d207e083c354845d21aa10741c9433d8d6218b4456807500de0cf44548d551ab62f9c2d184e91aa614a497681cb21a922a619e86b10c5a22b44548cdf25bf064450d4cdf80de2fcc06f80cd0b0a29360e58f2691530cf43c086b10c5a22b406e807500e201bc00d8029039629345f98d4b1aea33e42d58f27199a1cb438f852d1b0a274416988a9198533360378bf304e92936358833d0f02072c5268191264e3c9a526c62d039622b406e807500e201bc00d8029149a2fb46a28cf30b4a20643fa872d0e3e14b44e88d8505a622a465e4a4d8c5a22b42d18a20915322a496f4a0d9ade4d2a19ec7810d6218b4456807500e601c4037806519a6336466a8bdb1992333c66f854b03ba16ac18584e919ae14a49a98a0d25da15f4526852b067a0ce465590e90546011c66652ed81be03342c28a470ece17b49768a4ea6a7037c066934f26a3161423a8f26a69f209c992c4750fe91e060378781264a0aa466a53258f024c9427882a91d194c9603a82a91d0d3ac603a93251d623a9427c8ea29d6313c42778eb0a64b01d4037932519b11e060e580df019a01d403782a926724d3c6aa8d5b17ce13a43c08d53269616129a7d33901be033403a87870b0a4d3482a8c7509ee4d2c823534da67213ac2789345209a4d2e29490d4a67301d499c9341a68213c49a4c4ef20c14d0682a84f920a5421664c84f71915399664b84f519153536396836299c30aa482646b199c239943588d4d210a072c9a05347843626621c9c01b00520e4c13553439cfe1a8a9a0c4eb09e24d1440c934326814d166b78c8ea68713c427587f50a5219ac843534189e213ac2778ca321064cee97387f4a10b338473286b11a9a206403a8071210a4cec27b84f920fa414c78f8c97054605dc7d2819103961fd4154902b0e5a14bc4d582e31c194cee03a9055212213d499d907ea67f0c448d650859cca33843588d4d0cd64212849c33913553df6503833914713766078807500e63df46ec804105c638ea842c81900ea425464d84f709f242048429092a67b419c154903a9a9b1ac47328ce100ea01bc6a69339267e35d46b984f3267a359a99fd33900de4cfc6c184e7267a35b299fd33900de13b42748d6b267b206499dc19126154ce603a806f1aaa356c2768d589a9b338473286b10cd6353299bc4e91a891306185821705c643a404f84c110b24cd68e69262a6670374037802905b60b4496f8cb105ba32d296fc2df05c6345a6c2ca4d141a0ce44e84d6f8056006c3d884b49a9b01d40378d871aba35dc45692d709da13a46c28d6f05464b7c3f587ed104e) (ReplayFast.packedGroup 6 0x65c87980df032e0334124858500060714358807500e601c4037806517ce33546aa8d2719de354c2a581dd0b56120c76087871e02350435984d5121222a465c81cf1e4d092600181c500ea01bc1248d551aa6139c6ac4249838a000c12481970b5a0642260c4e71a5d08766a184e71a91065e00181c503221ac406e807500e201bc03280290cbe087441c81970c76359c6798cd90ce213040ee8d730392150465e808d009203bc1548d4506161f7c874876905b60b7c6bc8d390e0a0b4a31dc19700e201bc31d8cd719e2077433884c11ad607243f28cbb01de35a231dc67109ce152c32f806f00ca09242d481dd0b56072466082a91a9218ec454c08d061603b44354839800607140c8807500de35546a984e70ce235623f1c2df05c2351414d8d1e8b5301c40378cf109ce33da124c06f25de33720cbc06f004e006c3d98bdb032e051210ec003038a064403a807300de34ac69484e70ce234ba001c19100ea01cc001821d09ea09247e48e631fc2065c33890128493064412486710492064487985a88b5b065c80945a98006064403a8e8718ea064c96542498492087427a8003038a064403a90531d4639940cb87e50c1a13060e58f62897b49747374249800612f4124821b042e037403a802905461cb438f82d31f0512f610e84f5038a064403a83a126310e2e424807a849306443f282a30552087427a8003032201d41d08fa52056087427a8071000601d40c883a11e3e010c2ef86b10c5a03c4185872507161ab43709263113a459442b82491fee151c7448527014638321d0c6711d7d09264d489a50fba261c38f895b22ce269a10ec003038a064435880cd00ea01cc03890471d2e322c78a8fd9032e0774124907d01e615043f283a1039619cc3fa821d09820aa43929023061612f41399263073a0e8c356906b0de211bc39581171b09130603a807309823f6210ec6b1038a000c03a90471d2e092483e854101e601c478a81dd00e63f6410e81510552408c18584bd04e6130610b82a31f3912f603a80731fb20c2c03291cd235202340e48e04843b0714001807500e23c5435885a90b5a06448238e9704920e8483e8c8b0ce6072c3fa87e50a8207740cb80731fb2177c4e287d7130a0874392899b00ea03cc0398fd90552408c94387290d5a1bc21d0c07520fa1f942a080f3032e182c2d0807500e63f640388f1501b60334109846f037a2982124c075038a000c82381911d2e065c25e9012822726343ee4003838a064403a84ef0742000c33893188007000c03c817109de13ac358854b038a06442ef807300e2130478c8fdb1d3607742d587e50492268c15182a9022513061d084bd8ce206421d0c00302e213bc27581c50322404c0b88075263231cc965400389de13ac358854b038a064406f80cd00ea01cc0378065074207742d584bd26323f1c33885851d821e1c78090150d6603c45338002897b1ac40c881c509d613bc1d085df00e626dc0cb8e61097a17f415489631cf512f660b89d71d350e860388f031c62065c4db4393873a265a089cf9f204a085c089424989de13ac0e280731fb6412c2d08027003605141c88f9f042e1ac427784eb038a01c478c81dd0322412c3f280731fb6152c2ef81bd03920aa47b48df1204a023c089c113097a4a1a0e2c1c503220e4c0c883a10fc601bc124867119b909260c881c50fca1ac412483a10fc620e42d581dd0a96177c03982a9098222a429585251cce3a0475480930912044a454c6711b41130641c81dd055219c42608e80907301c43388e368fc70e840378249038a35bc25181910bbe1ac403887e30b5633244eb8e368fc70e8435882490a9607146b784a30322177c03980710fc61f944eb8e371cce077441c8da10a4a3aa424482a91d02024c089c30b01e2019400191a902e201dc8d3811309aa004c13791c8907335bc2ef84a313ae3404260c0eb007a01cc73380650982395a3f1c06f0a9601c466e8cc92662147429581dd19b632ac06f80cd0b0a01bc0398ccf00ca3b043c38ce319a6385c8d3913a87431ac4124854b038a0644038806f09de33242d583a10cbe43ca1d0c06f26624cbc0388cc903ba01941d087df01ea4cb23efc8390aed0e862b8806f265e01c466481dd00ca18ec4354249838a35bc25181910bbe1ac406d80cd00ea0e843ef8ea30fca092432f856d033a084c967847b14b9092603a806f19b222a43f280711c6607742a080f300e6398c03287e3235221ac8e58897239a248412485770ece1bc435682a324c6085c72942498d361aa47298041042e4834124827302e20e041ce83a307ee11bc748490d842e09ca454c07300ea398c18582a91cf91f8e03a808d012636742928ea08fbf07140c88393832e4c2c40c83928cdf0acc85243a1832219c403a81c503221ac4038851d072638cc75081dd0a8e01d41c9852b1b3a1f94037807519b202340388e3300e6398c06f80cd0b0a0194306860302e2168400187871cf90e4e0cb93070fc64c2a0e2cd6f03221ac406f80cd00ea0e4c28e83a11d0e19c42c2866f038a3c9a337c07520a218b47ae86250c3228921d0c3930a3a14a40378d6f03221ac43168071074233546778d570b561f7c33787f5261607142fe8d070fc3189430c8a448fbf01bc06f80cd0b0a3dfc3c393051a350e861d083930056006c28e84b50a52))))) (q (q (q (ReplayFast.packedGroup 6 0x405c81f8471141e119623287e3a2921f72319c07900e601bc1998f7f055d13ee03a852b1bee03ac6f141cf8322000c038807500f23c140b98c7500de04b49a09055033e4b2c33588ad039e415a03cc191000601d403882a90c6601e427d8cf5205a13e481580750a5637b4075803f0fc6212c03d47e381d600fc47144fb80f218cc6b78003032200fc03a802b003613ec0b987e30a563a548af884b112a0a8c74782170a5e12d434d8247039a1fd423d86eb1ef91f8e27d817301e200fc03a87e31d2a457c42588570142383427c8e0e8fc71474085817301e235bc01f807501ba036c03d88491096461c42b82a31bb20c2c7b980a11c02373c3f1846f054e42dc1ce8e991e4d1f8e03a80651c22382c0ee8de889f703c401f807500e23c8427c81791e3e01ec42588570a5636d404f82e305463b4a03cc63300060644154803f00ea04b403887e5054613ec0b980791df23b4c3f18f11135e36d44d381bf021a3b124d7c07100ea01cc0b98edf033a00fc4d6c2e3042e0c2c25c80a308be216444b91cd048a09cc1c0839d07ed269e038807500e63b7c1858d6f11523c7c03281bf134e3b148c0808f03ae219c29e85251e39269e038807500e63b7c18580dd00ca00a40df8ec5011e075c80881a71dda0fe429282d11e3a0b6c17a853d22ba117c35847e380e201d40398edf05463b4c10b830b0fca06746b7846f134a0e74139889d10ae028c6da852f0d6113ee0c88003055201d431982a30fca06742ef803f025a01c427d80f300f621248c389a70fc63be40858f731a1e407c72d89a50cd20e7481789a983ba05524d3c07505461f94154803f025a01cc0388edf1f7a042c038807500e63b7c079819d1336019403d8849230e269c7ea830d03b624fc29e8dd90a4a3f7a4d3c07100ea01cc76f819d08de269472d839d0cd205540ee8fe48fc703cc4e2899b007e04b403a80710616457c424884b10a2461c8bd889511820a8c3f1839d0f761f5c4c68991129e23c44d289a7042e498c4d48f110216386c34186b708c64aca4d4d17b0616085c931899b00ea01c403283a313521adc341867b1c36091c08682e31d8a06fc6da49a9a566150c21b893e934f01d40388ed31f32042c7b949a581ba036c237845d07ee268e20f927c8fc701d403889af054e09cc1eb83d11da6004c4d989ad1ee6343227dc19100ea18cc6b788a90fca06744e285df09460aa40398fe1205613ec18580f11216263415187d71f4a1eec153477d8fea11d435885388c67064403a80030c661f8c0ce931f0ef9211e19c84668efb01d403892f51e3d18ce1548075108e22a47d489a30c661df439682091efa272a319c9a300ea211c9a78632934701d442380df019a3afc2c286330f064c92454c0df019a06741d086711cde1612423d215210918ce154803f00ea037406d807300e201944238fa901e242144548f211fc605cc085915f06162124425918724e2215c7b990711346435433581c1212a3db40ec808f221e24fc0ab839d0c6611741fc81aa934701d406f80cd0b0a1e0c98e48a981e200fc03a80df019a01cc038817909ee3c547ec810b22be2124425918710ae22a42c287830fea02840e68e04915301d40388f1521aa19ac0e090811eca07646e848478ce2396a41cc0dd019a1c946a647e38fc613e427b907c8fc741fc27a90908d63396c33985b1839a1fd22d6c1db211115a63dc88470b6113f606f80cd2591073e2d289ba832301d403780031aaa06440e744bd8122086c41641cf80ea01bc0e78d7500e233cc0858bed033a13f472d92cf08f612f49688d72897b396c037807500e233cc2378d6103b601cc69584791a8a0c2c1d180f5097a47244bf808d1a1606fc65e44bd833a4b3c037807517da15a42b58a570e4a12f227ec06f00ea073c6ba819d0fca182403a806f039e35d40ce867100e233cc3348d7703ba35cc2a0810b041201cc69580cd09fa342c04785ad0552351407a897f239235841ce81168b5b01bc03a80731a560c2c1548d4489fb01bc03a8d7300e634ac03281bf197a023402280ef01420aa442a8d45061624fa0e7c06f00ea01c46798175039e13f465e85ad037e342a2d6c1cf00de01d40388cf302ea042c0ea815710f245ac27e8cbd026601340258d671a3e14bc037807517da07343fa847b0536351440b8f7d0166272a27ec06f00ea01c4679810b09fa342c0ea91970fbd13f6022806f00ea01c4679810b00e634ac06d802711a204cc4368871230e21647b981571ac202dc206809f0fc634e20e7c5df00ea01c451085db0c7e071650e931714510646001806f00ea01c4679810b00e634ac6aa8191038a35cc0e78d7502ea16942798d771ace19b427e85ad1ac23dcc43c916b0d611f7e02281328d6301bc03a807119e6042c0e68133008a32f22d6c5ad08ea01bc03a807119e6042c06e80db00ca0704685808f0d6211741ce9313101235e42a181cd231603bc65e46b18fe601bc03a8bed20d918ee438888a8b5b01bc03a807119e607540e08d0a89fb01d40378bed267509267638854839f073c03780750b4246cc6aa41cf80de01d40ce8d54838b0644037807500e233cc33586711aee16946ba419180de01d46aa819107ea01bc03a81c5262a35d20a4c7d7029213f20e2c5e10bce065e50e8a588323168403a806f143618146ba40038322) (q (ReplayFast.packedGroup 6 0x1fd40e0842b083e344416881d5236e34fc44591810436464441984bb02ad13ee0018045021601e425ec191116e21e2179c06f17e60bca1d2c06f0cd622b46c385ab0743080c4dd415580de2fcc04f807901b603340b881551ada139c6c183a1042619ac4568d870b5628821d0c47b08ea0824968415580de05c45f9809f01b603340aa8213259e11ec99d433d8f461eac1e64155813e01bc5f9815508f611d499d415580f201bc001817102aa360c124c1cf25ce33320e7c53f00e601bc698810b01ba036c0328029039a0704215841f19863444168808d008a03bc0ea8d3f0622086c07d84c910f635920aac06f17e614742948d7d02aa19ac86a88ad1b0e16ac0e087e11a21055629480df01b6033419e409f800601bc04f8155039e05cc0ba8d5a839f055403c807100de33bc2788f0a82ab000c04f817100de01e4038815519de309427783a125a50556001809f02e605540378be7013e05c403c92f109ce0e846ac4155839e01bc04f800302e62f9c0b8807900e60e846ac853f1efe055497c86730cd235740ee92f304921fd441c82ae849301cc0378d2701ba019401481cd0856107c65c82d101de02841248d3482ab01cc037809f000605cc693817117ce0e846ac8f7f1a36085c0e78209013e000c0b992f3021601e4037806502aa14bc2918cb91aae03bc0508489243d055604f817100064b3c037817317ce05521d0c0df01b603341d08671067b39ac2c24155a44e01cc037809f000605cc6938be702e201c496787f508e605520e7c07300de027c00181731a4e2f9c0b880db019a01c4022804d1972354c0e6852b0a5e1fd46ac8673042611cc4128155878635441d189f4813f01e4001807100de0554677810b039e3564273853f1aa60e940ee85ab09f6350419e856f00de0554001807119de042c0e78d5900f214fc2738d53074a07742d584fb1a8212f443c885700e6349c5f380dd019a01949738f7f1a36085c41684891aae149423b8cb901de027c48182db0eee0d8a2b7c15500de01e40e78d5909ce4bcc6a944fb80de01c467780731a4e0c2c07a92f312050e960aa806f00f2073c6ac84e71aa64ce42ef80731a4e01d40388d5d0cd24c0c1d289f3078620244038d5f07921acc3d486db14a90e9650e8a5900de35740388cef00e6349c03a83a3074a35443eb89871012201c4a28d5f0d66295435286da897b05540378079039e35642738d532672177c001807119de042c0398d2700ea3dcc6a881911aba19a49818a1d14b220244038d5f0d66295436d87a90d4a0f244a489f3131a0e943eb433d80960a7c68d41cf80f201bc03a81cf02aa0cf46ad86711d823c042a680df019a16143c38d4100e6349c3bb80031aa601345f3806505e632e404680ed1e4e4a848d542f381be09be0e68c84839f000c037807102aa33bc0858be700f2037c066852b1972011428e8d570a8a12240e7858505e621e413781d51a0e070479342f3811a01cc0378d2701ba0194014891110ae20b425e8505042e34d43798d1b05a60b6c175809f01da3502137c15500de000c0388cef00f2073c2b3810b02ae16842d382f31ab5073e0aa8079000604b4038806f0ce219ac6ad819f115a35742d189ba82ab055407880eb00f213bc27581cf203640542958dea839f0554075807909d613c406f80cd039e1e1c2c2826f0a5619c4826426f8ce237f20e7c15501d601e42778c791bf6073c3bf87850b61073e03a807909de4c640aa80eb1bf631e406e80cd0a5e11dc7384155800600fc03d884b02aa073c137800300f213bc42b803f0a4a02846fd426f800601e427780711e12042c0398fcd109200fc82d80930912386c7bf8f94839f055442588571092243c001803f00f213c406f80dd019a01cc03880290a56073c76e8f0b1b6619c42c28ec10a3a1d9c3c38f0f013e3c1c77a854d0d660c3c3a086f505b61bcc1698ee8839f14a46b78849230e000c01f807909e2037c066810b039e19c42c2851d0f063c9c27d815702b202f406281d504de07047af426f909223cc47f884b00e60194244850309aa20b4307826f25fe3cf227dc07909de1684179d2b50c05073e0378079000604b4038819f259619ac45690670b5626ea0c8c1dd0b56055a0aac07909de13ac278904d209619c403c84eb00e63f1c277904b10a22304424890f22f6037c06e80cd00ea01bc01485851d821d9c3c38f01202a1534359830f068246b43a082db1b8a3fe203cc00301be033403a807300e2064401f807918ea3f247828173039e055497590530ce216143c3901701e2457c42588571e4e02840e68df682ab000c038807500f23c140c88173007e13ec82980f3071601e40c8800300e201d47828173021600fc0e784fb20a603cc2b7866920ae07742a08633085a19cc63a918702aa0e7417990171a7611c441c906c85e701d40398fc900de01940148333061624fc048808d011e3fec6fb8f5d055e0bcc953456f80f20644001807100ea3c140b9810b039e15bc82b81dd112a055c2d0802b003612d43768602912b064403c8075000600fc0388f0502e613ec82980f32202213c9068f7f1f2118ce03880751e0a01cc7e48065078640fc18b83a3133e462a2b7c07900ea0644001803f00e23c140b981cf09f6414c2ef80731f9218b450e856f14b218cc44a842d07460f0c4f9489580ea) (ReplayFast.packedGroup 6 0x5562f285eb1775028e02b9260813f1edc33d8f490fb101e651485e31441019699487d880371acc903400380e601c40018079013e019400d819709e200fc27584ef1dca3c6c794852b055236ec77f80eb02aa3b0479686b305463b6405191eb24510556038801b00ca01e4001809f032e13c42778f2902aa19ac7954155832e13c403884ef1e5213ac78d8529185e18b445680731dca0aa477f852b1b7603ac28e8f25007e43541518ed905c6055421581c1135a274476586250dce130c30c8a5082ab01c4039819709e23b941518ed9042e18b445682a91dfe0c2c0b8915f02aa21220cbc07100de2f7467c84ed09d233dc67885290a560aa46568ced038a19ac4568cfb0b46065c527881f0fea0a8c67382e3085627420cbc07100de33e42f983a0803701c40378065013e01e4039801b074a073c5ee8ce91152101472d819708be11e467682a319ce1fd425f852f1959073e27581cf01be033496484eb08ea073c0cb852f080a1fd223ac4eb039e037c06692c909de01c40398ee31b720a8c72d82a91dae117c25f8efc874b006c696809e839f01c46b78c26803719c40328079032e4b9c03281cf00f2065c6b7807100de33dc04f8003055233b40398ce90546339c10b88190fea012c07a802b0036073465682e3096a028c34d82f390b2225c1234155a2f6498c3568154839f01e40328197013e000c01f84ef0fca01c40398ee31ade0a8c3398ed7042e0aa477e80f10616073c39286a70de214bc3568db91f0a498a0e7c0f100e201cc771819d0fea11d435889ad1b71065e03885a909d613bc78c4065800601940b98197136d01960cb8065013e404c338809f00ca065c80991b300ea01c433481cf043b1e743cc85dc839f000c03c809f00ca065c179812d0216404c8d98669039e16843f280df00ea01c4037802b09761c9415487290e3e0874378830b0d5a1f3c15185dd0b2a262c28d89a50a660e740df8279114244041d244bb8ce61df2179c02b00363adc25d80650bbe0bcc251800302e613fc485898d00e6027c6b788a900de34bc3f2807914621ad43eb8a3e8977027c0328d6f11521f9417981970bbe037401489c513821edc3eb898713222314478860d0ce64b9c3fa84750d6226cc2158429083e26ac16889b108ce0b741718de488f7188c28d42f3832e019404f901305e601e4277819700ca027c00186730cd214fc6b7807300de1f94151847b0e4a14bc29186a705521bc46598cc5196232dc65f86ad03ba085c07a830b0126266223dc7e50a7e01cc03787f5055211d4358842b0852107c0e08cb3196232dc1fb9333195e012c10b80f506160e744ce84c885e701e40cb806500060bcc04f440588f6396a179c0ef008a02742778d6f02164b9c17990130fca18242d0806f0ce619a46de84750382454405083f710b20e748c883a5a00205740ee8d1285e7159c973853485e3199c307865c854f10141784249873a4aa20e7c07300de1304694419780ca067404f41559442130c51840db8b3e1eb2032c0030216027c03c807300ca13c4277817301b63fb4154903701e2457c1858849230e45ec1518faf054e085c931819120f6427206dc15501b619ac456800300ca05cc03c84eb09e201cc7ee908719c2258c7d141558006036c335865f00f201940b9810b0a3a14ac0aa81dd0a9616ac3c0819082ab01e4001803f09e2027c0398fef1c42426c99e808d0912457c4248e1b05463ec206dc00300ca05cc03c809f02aa065c31685ab115a036c4dd419780f205540cb806509e2000c0b984ef0216027c0398a1d138a19944a088f1039e09247f683ef14220aa481b915f1092461c7b98462849313c4275934509f9073e23a8a1108c6107c501842f07ba27da0aac0df019a05542c28767000601940b9807909de13ac27880730f0e073c7d18fdd1d3e457c185854d0d6621244878744839f037c066815525fa16120aac00300ca05cc03c84ef09d613c404f807500e2420c0aa85db0c5a39744df80731fda00ac00d84b507ba1b844f9907b14a9055603c806509de13c427590830056006c0aa84c30b5616bc3eb898f127a12d433286e114a90556001806502e601e4277803f09e2042c52387dd131e24f425e866480cb01940e28065000605d410189b681b70fd45274065813e000c085815500de0bcc6c180790a7e0e9403284e7049235b2032c09f00f20bcc27d8003021605540378d830a7e0e9406f80dd01b6019425d86331aca15bc352839d08ba0fe40e78867120646042d085ab25ae21bc87381b51a21073e0378003013e042c0aa807905e6360c29f84e71ada18cc6b283a5039e2fcc0ee92e310024cea352c09f00f20bcc0378d830006042c0aa853f074a036c066821326220f744f944fb80e601bc698830b09f515be037856e8c6701bc25d80731a62019418b83a303b6462c2b7c0f509f70aa46a544bb811a023c66181bf1a210e96039806f1a62019423c846f1a96359418580f50746076c8c5899b07b2267a179c0df019a000c03c8155074a161475f807300de34c4085809f05e6330c02284bb0b4213ec43c887f10ae459405080ed1a961dec6c4909f053648a469244fb80de2fcc0ab81d51a22070481844bb80de01e4066800302aa0e9406f82f31986023402285851d7e2fcc0398d3102160374032802909f6361c43b860f102e))) (q (ReplayFast.packedGroup 6 0x2f6c8984ec586ea114c3e68e8707993b063f5880c9d7f039432e4eb9881e26dc3d64eb39036110c4074eb18f621c8c8184eab8f620dec34687ac9d4f158426e4ea18f621ca48364e8f8f8e0dd420f840f082212fc0d681b11d1d389e4758466888311047a787d31c4d2946750894114a23a9c5db4d099a12039a754c37508a61042753c41f17962b7c5df8b73047e0ce473481b5246e1eac208842d08a63fac5984ea586ea114c2074b3b9bda2cea751c72f0ed93a8674f87291b713a7e5db8e698c522eb2291c7c90a45386640a8e1894a31064528881b1cd13a7619c8e9b847e3faa6bbcd7707113a6625f92469d2f1e447664e95916a261a748c34d055d3a3e1e688b707c205a2745c7d11d131a4c3d64e87897e103a741c41508220c9c1694e81a1661f5a73ec7cf0f59373e1ee8dce990b32141694e7b965218a45954e6195ae18a456c4d898b122b526a4c83f0fb1340e3148b6a882f0dd420b4cd99a063d02669cd4916d533465d88629177533265d48629176525067308cc919a6341c28d8037092233643aa82d30e4a205c20f906d12821e7c66882f70b02456266cc51b09221c9440b8d0701364a0422a845701ce1604916878a99a71c9440b8c2b0f3241b2664c725102e3984683809b083a484c66c8cc919a21e6422a8cd31b1132163468c849cf3018c25a4e7185621052737c3672655373e1438dce9cd71f143d64e618e4a3982734c4431281398e26185e71cc506de0db84570c461e8c4074e639cc61f6a733c8e51309398e4c6894f0d6d398640b8dd89cbb08fc72dc67b1cb31edc85a4e5786ce1efc4924e53930e23141c287932169394611f8e2d129a2524465898d215136e620f8db90a1a06d44cf86230f4e1eac88d84110d560c9c25982d31a1200a479d4e3b8fa20f2271cc23f1b5336a48554e3786ce47843ed4dd9883e06d46ec4d09815634240e84e27897e389a719c5951c631f4c0b185d69c4f0f5c45b4e218afa19da70dc35f24a938663e1880a9c2338045714e0b8e5e1bda704c7b70fb1380611f8ded86ce0e124cfc41f133d379624e8fc09bb3188c6eac79d0fe9374620c8375088210426e7c7d1116d371e03885dc9b8b0ccc17e4dc3893e1a626dec42d08c136ee2a8855d0f1536e62ce81b90c4536d622987cd101d25064a0880e9b6707840f284129b530d9c8f04d89a42e4ae40734d878f961eb26c2c5510b0935f6069851a9af30f0c0c582ae982f1f3c36d44238846305a6bbd14f0fb935be28d85510a7135a62118cae9acb10bc39b4d61902a293a50fc003143d334e20e82c11a0e30ac407851b0812115c24882f7015a334a6abc8d5034246726a6c035004605126a4c62916d935162b387809a0f00ac6834d3b8f5e207c3fa4d2d8b2e00e2694c33308cd346e1998d13a3f21f5a688c93b12dd343e3dd87d89a1b07440a281051a1707d40734d0983fe0512683c0df0a35340624f851a99eb114c67a4cfb90323d1a67bc81b1015019634087b700c933d63e6881299e31f2434386da99c3338458247858f6e1e147974ced8f4e1e842e94ce9a3c21f72528c44314a1339e4c387dc99c73fcc28d4ce18c522c1a66fc5e30bda2e123f1c7e308cd337601c837d19b716643d64cd99856205c6624cd7a546119a669c5810a71334622b8cc8999f36a46ad4ccd8f5e4a42664c817101e33163cc87f4997f19f485a4cb38052037416c4a5190362942657c7af253108b68ce822d23b932b626186b6990b088c3554c1786a20c125edc0dd0071299e031853894c33a9c8554a5d8966099c3554a5983c2039a52bc4b30a7128560018a1494ab15b43b8422984520c9416c4a519022203c3e486b0949f1f0c4074a4d8e62425a525c5e31525291e1a98304948b03cc8f64a318be23d62513c25d1c3103ee0eb80fa816b075c05a4a1b82324632508c0ed21fd283e0358dd4941b15046e3400b81e6002a501c1dd204d0e8639083a08fbf04343ef4a0183b240e2122c041048927de07780a093eb0c846e149f3883e49da3c4c0ef0f1126062a2898092f70c544bd497780da25da27dc53d09f52796214929c93af1c8479b49d183c63e1a4e2c12124e5270e1968cd0912b206c44a487b86de21ea4e0c71d248516be0f685ae854f0c9c15349bf884e289a4ddc81f1d710f4e09f83d287e70fcc71349b78e1643ea4d9c815226d26c619290a2935f016c13549ad8dca137a4d5c99d1401269e35986a6934b06d4312499f836a188c3d58414933b023c048919c9337158c19480e692c7157c2de907692831e94207491d847e0ba2485c9890fb122de1ba83c4912b11248da487b8836103a41cc7cb22c520ae00f803509691f8624d8e068f0b448c3ed47818ee21dfe39d87dc8efb45b403d411788de045a3bbc36f0836104235ac48309a11ac62ae83290e1a1d92353d06f10551a9610d8f788c8f194494b46339032203a30ec41505d6446a25ec03d097916be094861c8b53062c07b456f842e0c5c13945238f5a2a2427fc693007113f624790c889f7121428144c98d8a46ea260c20323ee191c0b444bf845243da25ec0eb1c7512ee21392c088eb1c7c34a85130e21101601f8d08874b2db42f18b768443088414443a185920bf20e2c4f3009214fc24181c524b6073e96d8900838b13cc02480ef0bca12a448e8572832f023c08881d51069) (q (ReplayFast.packedGroup 6 0x16ca06fce9f083e3a8440a80df06de29f440d8eb11b8e1ec4514862917622ebc5128ad716d62eac67885e30be217b45cc82551f3133c619c8b870ada1e02514c41f1d42205406f836f177628a47768399027e2a5c2f98b8894533a8440a80df1452206c5b68ad9083e0dbc53e8dc717563ac45dc833917761ca477683990d5612c43ee8781131a26442b3884111e21db4230872f0e6210b45da87771e5a070c67891150a693e7e2f78b929f330e6409f8a8c9f2b21044764eed9d42205412f80de84ab3de412a8eec9f0b110c43d8f8505a53e46397862d1c313e1607283291f093e1e2b1865c9f0b206c41c865d10213e0e3e4880c9eff1cbc21689b29ef3165c6c34f7386de3db61f489e49ed3107c1b78f6587d647ba7b1c5970f593d7e88d83948bc317842f78a929ebb0e0478d4e8f836a107c7474f5b975e0ce456b4f4f80ba074279bc3390ed92f6e010803317b53a3e3d5859d1d0600845ed49b7902a107c1ba84531d8a3a946da89b31d1e26dc2e38d8691cb23944b74f1b8dda037a763c4431d8d3c264c6894f0d713b8e0b18ec49d570f748ad4e278f4a203267ac7b10d0e4aea5d5c68d0d163bb23b9c6510ee5102e19c8d4881bf037c205864719c2102c06f864719a2102c06f8647083e3aa46be87291d621fe46e38a150dc21ec45d585870f2a33d46c34bab883e037c754840b0c8e3ac4750881b175533d67748f370a4712c435540df836a338420f8eb1036a148c750840b0e521fe46e380df0962206c3e58a151dda3aac2c386e119a22eae78f87d91312398473d836717562ee47138b6c8a473a842058729083e3ac43fc81b51b8e037c2588523035a206c3e587b1258a0dd42298ec51dc60f7477687ad081e171c1658cf50dc21d94069821299cb33943ec4bab8c5239a40328baa8a471f2c20f87a70f521a3434385231e12200420740df836a371c394841f1d621fe420587b101be3c6c776868b0b2e1aac6c3836506ea1b846688f37846a3c7c8df8ce09e3f1eec3db8b2e94af1ca40578a569b8f1ca401180af096635ba6dcc629170d35f63d4868d1d0525d64ba8b6c804b107c2088413004a0dec7844bdb828a3c0a509cb11136b2c1c2f68b0092eb17b45b345238362025c75590f91b8e3bb2205cea10e52107c20581b50a46200420884130f561ea41be80990c4e2f6c05784b31eb607422b2c6b3250d148e3948db91349102e394841f0f62102c25884b31d62159409690ed0ff228547748eed00663cdc29187b50f9a33846be8cdf1e1e45541b38e7a8ff3025404d80cb01b2284a2b2ca1512ea107c7398ea110363ac420584b309623bb44da8f3705961ed43e687c90ff21fec3fb913107ee13840d681ff01ce15946704a518c522c122b2ca510aca159c6be8cdf1e1e3d243c08e610c520ce45b54d7d9afa2eda528ccdf0a0229446be8f0f0fba261c4ad8f491e5e3be63148baa9afb2e6c5dc8bb517762e24686c6810e62398a4dac41f1dd23bb420787fb1e6d25d62058ea11036180c4ba806f00e24be40cf8003136925d620f84b1096639cc7718ea110363ac466f86031dd23bb40198f370f921fe43fd87f709c23cb4780840f1a1a06b41658f1f12ea084c6be8ef892eb107c0b881ff06c6039c29d89750aa23be67468f0b20ba4114833905520d23f3c0858ef90d66280a4bace8d1e16418480e904520ce41546fe810b03ba03bc18685ab12e93c7e05585250a5615940734ee388a61f3479688b6804b025c0128f0099bf3b8c66f8f1e9e9318a45d74f378066167c7554f2d80e612fc795cee9081d3c7601482330596039a78ccee314962a840aa8ba49e1f18a45d84f099e123bb2771cb9b1776179c5c44c858ee22ee253ec097005e3a0a285c10522b1102e750881b083e3ac4394860301be3214285803500461a2c551814502d61aac1fb828f053e0a9453e840b1e562a3e7858fcf1ab640747469045062e0e8c0b980f124e929f6551803502d6180c2058a7d151e2eea53ecf0b1f9e356c7469045074605cc53e440b8d163a8440d841f0e521ec422b87fb1dae102c3d6849d037e14da06fc0cd01bd142e20f8eb10e523b8c6428031006a1a2c35582a3054a142c686819f039207fc78e8f0f0a713436958816f01c244c2285c023006a00c420f845508ae05bc0cf81bd039214dc29c850b1a1932167508729083e35bc78c8095015e1e943fd8c85081d3c663948d6f1e3202540578eab1dd93cae5258f1f974a17845c94f1d883e14dc29881bf0b0a03948984d078c522a5206fc0df1a0e16142984f1b8d1a093c3554c85990a03741658eec9e33107c3d387ab0b3e1aac0d8911a9e2b156c2ae8e189e231a0439886f89e1f142c2c24f0981ba0b4a781c41f1dae07942084f018822104c04c8ee89dfb025c04c8412949717c45254ef9885a0e8c20784bf1f9d3bd606580d504253bb620f8ee900722e560d88e829547107c75481b11dd92a3e54785eb0be62e52547ca8f0bce2a8a776c41f1d523b140d681689c4f0ce47134ee3883e3b8a774c37b06fa00e2771c3751d33114c3e68e99081d3b7e3ed8b1b8f761ee458d4ec78826104404c87a51d8d3b5e0e880f9042535be6b785369da703f42c24ecd86721182765c31d05a53b1e40d84432262104c712c32910192cde3dc87bb166d2f6e0da841f1d4214443fc88011c4a) (ReplayFast.packedGroup 6 0x1792012c41f004a3b1c0da8079154a01645db8bbb15b22e6c5d38b2b0cfa2cdc2c48a291caa2c1a525c7bb1cdd01e6012841f1d8e06d4514807914962942552c443083e1f3455183d90bc9292e5528a4b1cd12a963148b9894971ee42f18d07154928a6012841f1d8e06b40da8443074b0dbc0aac87b1f0a088c8894079883e3b1c02c8e86804b05540128059176e2eec56c8b0700f22e6a012c15500b23da4012837b074a18a45288e611cf62e6411f87bb0bc638da1d2c817083e114c3e68ea91b6a20340d683898ea619721bdc817197e1e7c684402580b205547b480250c5229447348e61173201e611f867d0f7242d2012c05902aa0e947b4841f036a3aa468487ab00f2189c04d851106f6178459d802513be27b421689cb1efa3a6a1bdc1b51a121eac313809b246e195c1be837b083e3aa41098a29015604147c7853907123d7203cc1b50f56189c04d80791676292a684c1b51a113da620f8ae3179a2c4411f8e871d522b4c59a4e87836a3c3a209cea9166a3fac6f6842d1192104c44f82b105c90e965bb8b6915fe2b2c5b983a50f72341e11f8b258fae25868598e2c82ab25843d981551a062ee20aac96115b22db41b783391eda2e6c02c841f0c0e2a8c54b8b25165605540a88f0b05523bfa681c817197f1c94836496186de3db44b04a31997e2dca4b0c96106de016420f8aa314621ddc73d8f0f0f7639a433e90b5046a06f41cc4a319546258402c842d1a063c3c6838e7b0be21cda4b0c36f083e01640da877722363aa41cc813f12c210b45dd8b6d16562a5c5cd81550e6d258620f87b32066016420f836f036a446c1cc813f0c0e107c0da8ea906de446c1cc813f1d0600a420a877708ae10b47af8aaf0156041407f810312c22cd458c8a3114f525861b7841f036a446c1cc813f0eee10b44b08bcd16e628c454e4961836a107c1b7841505621ddc216896115422a145358a9f15261eec5768339214e178c66c8d4b0f1237ca4b0c1b512c243742808627134a14cc2c3862d09463d044a1894d129244cc478898d2256118c8618b7892c325744b0898911e2430c2318b768303081407340598302016406f8bb28303060402c8bb6936f219c49786368bcb0dd474388b68303060402c87af136e2b645838f691655060620f8181103a016456c8b6d17720ce47c885e51c593e464a6894511e225c473fc4611efe1db272ac23f06ce4b625cac41f00662e526bdc7c11af637b25edc815149e3d9432e4b9787d61f9a5bec7c3102a0fd40e881930fcd2dee04d9220967706d420f85110bc23ba20c0c41f06de0f9c5ed8180964b4ac40b5803306fa3a0a58ec05f1ca92bb656689788bcb08d42f24a4d8a022932566c8f1108d2a963148ad69453107c76b80e103ca44c250ec0370066167a477c67d0df11dbe71688b91299178609e80af03a101663d780df083e2054836872500b23b1c22181b5035a26cc592872f14a23d247968db90ada1dac4b88e6107db251411f8e2d1cd10e1e88a853280b320543d7906d0e4a01641c38f4901be1ebc4db805907da0e1c5288f2d159a340a1c3c3ed083e06d47af8d090f5628a431392370826026c32b8455143a07fc0734059902a1ebc8368725136e037c02c85e1070e3d245668aed067218a45cb8aa50ada17bc23388ed11de210449e876f1f221992566c629159a3982569cded1cfe38b2566c23f06722b342b690a712e225144628e2d16752b3666b8ad2870f0e0440a87af20da107c0da8d090f560d9451486270826149c21681d1025a0e1a2f0c0590f5e26dc06f85e1159a18a45bd4acd8c522df458e8acd1ed30d9c78dc23f1dd5178602c88150f5e41b44db87730bc20e22747d24b0ee136ce19c90a7128f3e542304883928e38b202cc88314a2016420f836f07d62f6e0de839697573a8c4d94a4d8ace14ca02cc41f149a2f6c1be8a291b663b5c109814500b2034c01180610a3604142994a2986f610245d548838ee606d43d789b714523d721c4c41f07023bd406f81b51d1e2f6c313923706ca149c32b81d1042604b40689131085a0e241c3c46325460e1a1c4cb6f15962da411f8f1b071223144414a2986de107c0da8a289ecb20544d98563149d34267af841f14fa3a0c20a8411004200a4019832708ae34227afc6550a1a18927aec41f17b60d943d58ef5246e195c10980d1226210b453c8b0315fe2be40a884630f8245125edc41f17b63a0a796c62917513c6e58c888515093bb62ae8de50a3535f622a89b3065221ea592c44306de0f9c43d8f8504460e52569cb251c022b4a678ce83082a00cc6784d0d8936237a678c0370b3e08ba5d5c9b306520b4a526c41f06de28a688d85e587d62a9a0c0c36f07ce3d7a06fc1811eba2c1c20f836f01be06d488d8399027e2a5c3bb842d15b23b1c3238eb116da2e6c5dc833908c223ac4c490af1eca2eea0c0cf1b0302107c1b780df036a446c1cc813f0c8e17862f08b850bca2a320c0c41f06de037c0da911b073204fc3bb8aa70302105425f8e83006e10b46be8ec70c8e3ac47b486071d421ca440087ff0d560ab437082a90c4a138428e8a2920763f0c6a58f8d205a40f477f90370d6601042d5800a945328a45b98adf06722f2a514ca29149a2f3c5188a9e949b0ce456a8add149a2b42514cb7516d22dc45268b66944b1ee468642558c5a)))) (q (q (ReplayFast.packedGroup 6 0x20fc56b89cb156a184444244c19d3600944118b95083e29f476287cd258a36d474384c0907f0df420f8a7d06f606dc74d89270cfa009441f882313be32fc39287991d0e3a5a493c0250eff208c3d98cbe8c2319243e58e5886f70dec1be861117962b847288b0e8c2306dc1bd837d0efe18445868adf047e33a43c981128c23009440c867d0c222b5c55a87dd130e256c44286491fae36d43978ab90dee184c52548859b12292c5518ab88c2319f419c8611107f08fc0894611804a20fc7eb872f0c2120fe012881916061ee43eb898d13222104478876d0e5e1cc458587c91b7a20323bfc37d06f62bfc5b98e5115951cde3dc8d4886f70df40db837a8b670e941ca439f959a26421bdc37b17962dcc56f833916e60e7c598849fa3f242aa1bdc41f004a0e7c1bd849f1fae262c397842d0b661dfc39b8b328eff0ce4308c77f0ed916ce58c87bb146208d41038e6f0729127e1cf837b1d36107c53e87d5004a127c7a98baf16662e8c51c90ab0b1226147b69133153e05442d9862d1d31127e1cf849f0f6a1f243eb8985132244cc478884716d62da458c8b71154a16243c281510c2216ca24fc39f1d36009440c87b3172a107c53e87d519e200ac3d68d09085a11544428339107e27b474c849f0c96146c7128c85165e128c04f483f907e42aa442c7b300561eb474d87d516d2281c3dc8e99093e3364325851b094632121bdc39f1d36009440c867d0f66107c53e89cb15721eec855837b216a33644c3898f046a128c4ad8843073204b444286491fae1f2c72a872f1dda23bc6428e70910b2ae44428ad4873f0094229898b1a0d0df61cf8927004a39a41ba836f06fa1e943d5841f0c923f5c4c5845508ae081c1018dd902ce177450f919a9cd30dd41b787ab004a3b8c58885e5974a2b8c5e68b350bca2ec26ecc01d028a39ca493c02506ea249c5d5cdd91315249e493879f004a207c65f837506de08244b7cb7317962b7c5868b31067208fc7348feb119210b44208baa924f0094104879f004a207c65f837506de0d94787867d12de2b5c6c48ae115aa2ae43e08927129e1b9c5688add195b1cc4656496f8cfa239e7968edb161e2c0c57f8af9067216243e0892511ce25bc73f4f2d8cfa2c1476dc23f1db517962c485e49e1f00943d58ee38c8648da650c443131528fe40c8ca0873f28fc1cf4ec7a23a3e82737c203022d28fe20f8a7d004a20643248fd713161f2c6da872f085a110c6ec8ae3147e2ddc72c8947979e0ce44a3876c9bb326ec680c203040e045a320c725004a208c20f81b50c8200a474146458ab641ca320c41f036a37642088415040e19043228aae92a7107c53e8025036a3a0c103802901ce143432089a4873f009475c820912a635ec5718bcd16ee19f44bc87990f6a1f343e48d03166a2f241cf8bce92f32f3433e8b77147e2b8c74d81b7004a20645ca841f14fa39bc58887b319e200ac6818d090f5a3a645e7842d08aa192c19c84611a0223a464289452445254e0db8bb0873f0ce4398876d12e225cc4bc897d12a623c435c839f08c13ae60db8025172a107c53e87af0f8633c40158a15093b107c01288190f5e1f0c6848455093a1eb22f2c67d0bc93aae8b4929e9d37107c22b81ad08213a6640c841f1caa2e6c33b82030c113a5e2be8e590c96039c0558f509d0f11543aa880c9cdf2e945718bcd154619f42f28b349547107c74c8aa2893b06b43d781b7083e29f4012849f1c4a1a6401084b5093939a67008b309cb320649074e5588aa103c19488109c4b00947128e378c9647da712c81910161d848fb4d7b8b122e9224fca89093e3212684ceb91019341e1e98aa2893b321478a851a805706b440c841f0f46167c0158a89093a3214673c4551c4a103a642cb9b174f06fc2994b9b8afe15e407341b7804a206420f8a7d036a190c2088e83036e115401482071ebe039a5ccc6810df12cee2f18b9c966f3a5c3504a958f9e1eb427fc69109fd044e08986a0949b178c56a45e5847e0d9c6bd444188a61f342f243a5849a097401c437b9eda29aa0aac7d31d55037e392853880b3165c95e402581be00945d9802501be107c02c8ec7036a3cb202cc059004a037c20f8b6f15b63cb40da87731d522e7459687b90bc642ac4c888f102aa0dec6898339178105563d987771a0610b47668bc080b3009402c80df178501e63c88eea804b2a540128155176e2b6433e8079074a2c1c220823f1d0a2caa1d2c41f08863b1c0d68773074901e60aa8bb70cfa2b6454a841f16da01e4583823f149a2b4c5958ea505621dbc5dc874f1cb22ed23b7c76f2141293656c8b07047e114c5698b2a80f305545b68ad9152a00943e5841f0f660dbc59b877710f60ac46818bb90672293403c8b2a949b2edc33e87bb216a33643ec82350946261c4c6839912b621040e186fd149a321259bc7b316da10b42298b2b0f76340c2058bb8952b055402c8bba945323cc42a4883846a220a089c94902250fb632c880a82ab00943b9841f14520554730862914a239a411f8ad316523b8c54a85f107da339a0aac0250ee6107c1b78b371d8e110c0d68154966f1ecc51480250ee61f2c20f862916d6340c7ad8b3b166e01e45944b3796d63d6c59b4b3b8c522dac2298e7b166f1eec8fc87d892c325843ee4aa59eda2a12514c0250ee60164787407987a2) (q (ReplayFast.packedGroup 6 0xf3c14e513180c63b6a895c6511f25447616682c1004943fe0f08097020a464a87dc0f5246943de2e585c5045d43be033921ca18b1b2c8684fd983523f6403e50c383ba169475c50bf8a96496a854c099064a039a851c54509121332118c2d505a208c43884965807e259284fc47308d61fd281ac1dd2069427624184e90951426e3448712a10f421c47450978e921c4a822cfcf0746411284ac0f100fd40e63479038a1271e943d181b5246e107c877508d836a107c208508791aa0da41ff50858de61d9239dc73b0fb142063d487a1079141ee1b489249aab349c3598d54948b14fc5225073902e46d2838c36b085e0e9a837c41d236140e639091b89d0f205c7434f7581663dd2594c429165129763968a5c874310741d04f398e3e3ce2527c815149d3c3e20d8f0e93a304644e843e18f8e207c1f0903884e301ac1384c3783ae30da835c0692315417e188905ea0cf1acc70b91a304f1416e27a804300f93e7e450884f00f600149314e13811e384a66bcf9f00490d5e66b91e6868f0d5c1a380e6949f1f0c405832f149d415e396842b1a7541460299260a097109c94d47638f921d8c406503b903240ea823c4270fe940ee3e190398c021f9a818c373072d40be08291d8a0570cbc8fb502784224042106c20d0ea5409639690bea04747fc3ec47538ea6480280fc50d0c41404e1918db6a023113422580e69fdf2e3c2f68bb69fd73a346ad81731e153fa638989b10db53f9604a809b0a6d3f7e04b809b0c4d3f6e1e3828d079937666848dd88d1b1a34127827f04652a4e54985f317093f668bc884a8dab1b543d6464f8c42189c32781ed01cd3a6674c8b349fab07844684fc180c205127dec1b3026e07427d8c03903623c027b1c7d31ec53956181830506920b62134c2691ca939263408e489ed31d347b4878a85cb0acc1724fa3838218fe31f92969f3f107c92e4f9985ba11827c7c2dd1135336e3e78cda9f1b025c04c84149f133ffc80e82df1bf93b6e04d8eda9f0b07cc2084de7885206c409d81d09ba7374c7fa8df305c23e326e9cdd305ba0b8c6f34dd39ba60b7c7c44f7d827e084a29cc1b30a713d162ca8f4495db2bb479a4f69863a0c8c3894f5d85660ff27adc1e902d13cb602489f69e1f0dbc1cb4eed83d204840b34ee383d6234276dc49100713b167128b4e9d73042c0ab4ea587920f140f781689d332cac2f68b229cab10a472a4e978abe137a73fc5df0bb6337a738c36d1e8939be6bd8bb09cd306bc3114e55a18a342c09d83969ca300fc03e4e4f92761be271bc48f1a1538962f68b489c170f2409287ac9bb31f4c66d4dbd827600e2685c37106e600e2684c37706f200e2683ca8d0be22e22681c1e71dad33c65508f9f177510de21b8b76990b07440fa88d0972f1f4c8ad4b95816614d25bdcd5b097a37f2594c13f07352bb6306926b0c0525d64ba8b76959b06bc3134aa5823a047c3d64aa381a6038c1094a7d86f20f1251cc1ff1a1528c60c981d08c8b048c2ec40b5843602d229cc59d0c450df639082c9085602cc12d830280f3161429c402986fa00a2015c67d047e01e485a402986f6177c01580288c8317ac54f443796d217ac542402b883e0dd453e802510323a9422991b51d360ca421b402986f6177c012802b104615f40148676893b191429a4029804a208c65f879f0c8207e410387990afa1c9420f8e870c962dec9298028805700ac24e837a943f29e42f98b0091cf2b442f98a6a915b2e3c2f98a9c907f17cc549449d893a177c012841f11ce19244c588ad08ae1154101883f140f00b46ec48e78406239c4f6cad50bd629aa473c8e70cfa25e65d085eb1539239e4738b03164e08fc74248e78f7217ac7278a78893b107c01285df06de29f474d88e7093925be56a85e715a1239e40c89ec8bcb2e3c2f38ba0893b0dbc24e85e70be63db4549449d970a17ac7b68a8c88272d9c2f38b68836f147c3fa402b80562b8c015802510320dec2ef87c317561f9c5688ad50bd20fd4535402b92f200ac0db402988223a0c0148414836f009420f8b1116ee2f3c59a823f06723fac209842d036a262c2f2402b92f225bc4bc867d004a2eac50a802b0f560d9477188e680571f0c3d7841f036e00ac24e8cf092f3107c1b78a7d06f6177c01288191d3625e44f6c6491caa22b441f49df974a2a842f48b9292f3009440c837b0bbe25e43e18b9692f32b8c4bc8bcc93bb0a8c1cc497993be0dbc0db8bb11af60dbc5bb8bcf06722bb43b689790e6227724efc36f1d7127763e48bc8805706dc5ca841f14fa00943d1802b19e1272e9a18384932b176427285d2910b0ac4442492785c612f2014c029155d221628086fc886f10dc41fc81917361bde71b86768c23123c27045918cfa1bda2c7c55d16f515c62948676886f00a4169437d841200921bdc02504120df41bd836f06ea10dc41f44c182a23c2a21bc37b06fa1eac1b2879f06de0dd4260867d004a3b8c681843715ae2ad455c90ab1496261c6c4861312b6382c7eb44378c223c6c33e8b0f13c2277457c83390f7642ac5928cd90f02261c4c68991048208e44be884111e2163c2c889950eda1184416856b0ae21cd421b91fc8c232c1471c8b2889832bfc5658e3916310dee1bd84c106fa249c308883f961a2b7c71c8b308c2306dc1bd837d124e107c53e80250cfa) (ReplayFast.packedGroup 6 0xf743d887f10f5e1fbc3d986f1052e0a8c15486ad018e10145c98b0116ce2e2c50b8b230bea1eec1b3865f0fb22cdc7d28987130a264411d869d15a223544ad88cd11e20bf46e282b11c4a0e847f788ef12fa48a408783a6880b1ab46458c5518861b1463791ea843f13dc27c8c8c8153311c005843502c205c43d887af186202a427b86f10d961b1415182a90d5a31546498c4318ca48a48b68404815305c46238161187a0204427892b109245ec618855300161ec43f887af0fde1bc436586c505460aa4356821f18a22e445b385f50672197c054421f8f621ebc637926304f2087c10b8b931d0a2e2a637c319061631ba618cc47001610d40b08c3d02e21ec43d783370102212447f917b0de20a5c15182a90d5a031c62b8c4518ce303610b88e18616498a063c6b509a6134462a80c7002e498a21ac1610bbe1e643ce8435030a42dc2eb84fd11c110d621a88e18bbe1e643d7879d030a17643bec20319bd10d60b08c3d0fde4b3c02e80630a6a4a4c0b88185086a13e404088491096214c8c3917b10ae24843be8c211d721b1415480c5189e43ec61f477d8d961ab436282a90efa31449148c6e8efb49bc4708c0c886b1ab46248c090d961b141548c59194e31ac93592288017311c0b08c3d02e210d43d887af18e61bc4356877d18ea13c4005808118f2212428e8c308efb1ab496786c50d9601740318c7f18a6300c620922901d61df221ac12d0bbe311c0b08c3d02e21ec43d787b309ee2e145c98b0116ce2e2c040927510921bc45918b3711fe45ec35692df04761ad421a8c7524c61b2c6294c4798be311c5f38beb17be05843d887af0de21ab461e8171052e0aa45f08be500d60c2c10b9263113a228445288571256242482d926509e62fc4969926f17b14b4e2908bef01261214416810b030a2f72932c7b10f5e1bc43628bf717ca1fc43f787b317222e145c98b01171617d43b484db1f4a197c5f880a995a202a42c2505b97d62fb419b86b4988f317c5ef81610f621ebc37886ad17ce0a5c1548be117ca0c2c10b9263113a229442b890924de2f6402e8c4724ce2fb262fc2a317cd311e62384e909da2fac2958bf0988f1ec435a84d117d6120425a4c3d8f621ebc01d8005007e0114026804b17d62f645ef86f124ce1494147829f0d5a14ac5f68bef17c22f945f88545061613b493284d291ef23fc47b4c3191fe428c63b4a1383b63ae24d7c0f320b512363cf87f101ae3e3422e4337866e322c63984f1055a2faa19bc4e909ee31d41568bec82c3080c96985df025a1ec43cc879f0fe21fa43d787b30f3a337c95e86e5091a05842eb85d91d2e4a4c2af8037006a123c96480e7060e0d3467387530ca2203422588d1085a0c9c22c897506023a640e889af18be0ab496f8a1315c630f46238c43186230fc6108bdf066e024402681d509ee43bc2a48c4ea5bf1eec8114c5f8f361fbc3888c4118be31dc63f8a130dea3fba0b0c7af19be1e640b092d98cb230aa0b0c6e502c24a4c86892d90eea1fbc29852d98dca05847a592d78f321fa44054161a5a6177c3d78cdf091a1ebc66f81610bbe4af4073834d0f5e337c3cc85df02c24af407383070fd21d4c406832b030a060c63a8be718c631fc62980f109e2269a246c7990f3a00c406c89ad0bb2058c24652d381a6034406680cb1471284e3d987af14261ec4571823f178549d61ee9274a5a317b45d952cf8f62499a965c3d707894b263cc879d03ce078c2eb52c582ce00cc14452c1825a1fc4739448d8f3e1fc424652bd8f321e7403880750bb112367c6848ca13b013484e52bb86d20acc20052b98e421a3c3894ce58d021cc467252b58d1e1d5c38952b3873e1f626e2c42f214a11841588dc4815302a41824f9186723e42951c2b30edd4a862de88aea53b10a414e529b845e0b4a948c33925214a6619c87d9131a264442088f125231db42308a238e5e288a7d2c23f166d348e69184f11f4949f6078920c9bb3376401c50138ac6404a93bc7cb0cb6203a7c2c1ed1f0933ce033806900da33ca19fc33f241949d60b1819ea4e7150c87d526b913a215c937525587a20a72929c099065240ba4d3c54d134d492e075807ea4871d942b1880ea46b0ca416c522d8aa6138a913d0a5085e452a911c81b2022203a3cac7950b6948868fc844523691cee39d877085e7011c17182f324dd487e020807ca43b04440ab5215822206a2908c22f05a1483e11790da867f484419f5207862e24fa900c4890a8a133a8ffc03d00f90ffe1b583fea3f307c40b6488784320b74443437f806e00d41bf8a88a3df024418482dd22b947b635691eb842e498a8f0c8fd10bd474621587211a7546fe07f81e3042546e60f18ed69eb704847ad51b380a605128d8c0ff042546b62ac849711bd004600891ab802e266284dc71d21351d1e2a78746a33701a403583aaa32f03dc15743a7a30e0eac1d380690b1620a28c9d1911062162c75c46238c86188a8c6c11902d5394e0f7816c966f394c3c68b369ca7394c3ec518b8a7a15d28b1c06304d5457e685803902720e5a8adc41b0731455677685dc874f0e9c1d581db02ad45463d587a50bad453e53585f115b124d64f68ae28c6f18dc0d4917912693bc638f8cae9b771dac778869e8e9736ec3a58710a29316048e85137884244da8a2c5190c4144ee1e78928a26f))) (q (ReplayFast.packedGroup 6 0x363435685a10436368c6e58d99064236541978da70f9e039406e80d717f2176426c8f2325fe367c37a93051b1e089c01c81271325372e18380d103b60e8c13d88a12202056c6e5817124c232aa791c6ad0562037406b8bf90de61d6c34792b9260a426c3d68d8f1a163c8a8f5c6ad1b460c1c02b80631956363c67e80f309f2487c424917b267a364c19291eb1b214cf66c786ad267a0a146c8533d84320c44931533b97f214f429f85411b3e36746d285cb23593b860b38d8a867f0c2416e833f1dc20ada7b3c5a10b563d9a99cc5cd1b494cce16c872122114cc63b48340a39f473c6cb532f9b2e0a346c74e438de60b62150c2a11b1d385e70b8e432606367a996c4ef09e236843338da2a65706146cb52c5814a4b0e29f853d0a8636746cf8da70d8a46b2924ca8925853e6e0f88168921f085c18580f50ac615746d2890f1b3d3d360c58da2921f024c29f806d264e3d3448391a722ca46a413981dd03b20e746c58f9b1b190efe993806d1b2a03d4020807f109223fc8bd83bf1b220c2c10b930704e6369c1ce85630aba36946cf8de9214607740ec85a11b164ac46c643bfa64e365407a804100fe212447f853b121e1ab49788da70ac615746d28d9f0126428c2d085ab0b46362c6d18187258a3d6c1df8d8d1b32075c924490fa44a367c2ae890f1b4d432e07f80a519564c9c02093289ecf05bc6c54f4d8912151485184cf1e9a369c35982991b213d362d0932b1ece362c0f18f4c9ecf16842d385ab1b4636940cd86690c093d3607f818302d23d6c0b68f4d003e36341ce8323065e0ca419690cb1b2a36646c98d911b4203d410d8f66a657168407185631b4a168c2d58da31b16066c0b4801f21c94ca6079807ea64f13bc27684e71956368c4538d9aa64b0b741a0531f876a365a487c4ef121d34366868d9ca63b0ec46cb473f915e367230ec06b10d6266448c80170a110a9e20480d3054e0c9c175861d06c61bcc3ae87670e7e369a98cc091268d4c5e9548d8ca62b09e44cb917b00020e2a989d30725f14c46359854d234e4734267930b802e006a983c0f5063213bc4d3530585ba257a981c51d1b354bfe30f9114a5fb0c2c035899923d24c2489f8215043624c46c782db1b261d0415392a721b61bcc2048e82a5f332ac150c2a11b2d48c66c58cfd24612006400906c921f14fc487830f0ed214fc3a252f5a5a6365a487c90f123643ea978cd95061e03d427789a71b224bc4979c28d1b2d4bc66ca84ef0a7e03d46c7804100fe214c49090faa5df0a5c6cb52ed83de4b9c0b681670b7e007c6d184ed09e236848658caaa5cf365c971c189031a32ac2788da2a5a7074c93f8185024604840b68d8d03b2075c6d28d9908de045c068845d0c923c0a964c8091b4d4b0600d8d9ca4570ab46cb50838636150c26e84df0b4217342e186ad1b4a368c0ef8745141a24bc4b34e438d66120c2a684d4935b16842e689ad1b4a16142a781df24551b0e3618e429b07205c0738753185615543c54d6d9b0635b427790829b07139c2758d8299e333c4683cd071da317cc2f68a969b6317c45d94dab8b8216e43d645cb8b8a172c11542e19b560b8416e8db09b5736ac16f8ed0a517453c57152758ba21eb2932c5952475492618690ee9d5b03cc756918aa42706345f351f18c9630aa44cc873113120ee41d8ca2a3cb017496751bd892212d28d1c10120a145b62748a8ca2d300dc25a513580c247c2886c13f1ce5416e1598f1d8672489a744d0ab226a42926fac095013237d2727c72d242522ce17282b31c9e22ca720c0950132390268cc5891cad32de39487f8996b026404b8375221932c665a8d1919620b7465b4d1985be0b8468c4d3381ae035415d845c94cb209453244178132025c22984169a2f026404b841b251525de4bb9249140132d665a8d1705c634ca742d2931c0e14d2740c257165138963e48e8899670c0c1828cb3247d37467408f409b8b026404d8f16994f109c12b82fc988f19447f34c3d8f621e6c3cc87af0de20a4c36d4c3381fe3412618c4ef18892a4e287871094431b6c3784a17821607740ab483b89de326234ec61f21cd17be07980f118d510d60858158880b085c13b43a78f7646f46f643a18f260e121c1c1b51ba1058604080c7a49a428a005c0c70f5e058400580c70f5e2a842f68a8c82c317bc2f88b92818f177c0b0800b0f5e031c54b8bbb0be6341a0b0d2bd1441031e00592c10bbe02a43d78a93174902a64c58fd7147e0cbc964902e810f45a434f406f847e4b72005c2010016021403792cf0f6212d424882ad090205843d786f1054a0a6415586ad1882314c6318c7518ee085c185854524c6468c26a406f80160ab43d781610016021c04280a90f621bc415282990556310403787b10fe21fbc3d98b9d160608fc8f28ad480df012c356806f0f361e7c3f78c7309d213cc63a8c7918a6318c26d84d9219e01ac10b830b03f63f94931889d22ca215c9378c030a4231dc7b58093090a20dc084810b021a00e46128c331e3a06ea054c00b01520ab463940a9801605840b887b10f3e1ebc3d98b8517262c045c58b3704761a741c182ad0de20a6415586ad18a62e5c6318b2306161eec93187d9113a22844c3892b12fa17d4314810f090e20ea005c171188e058461e800b086a02a410f8081109e24ac424917b11fe) (q (ReplayFast.packedGroup 6 0x1b642e886f30e1a36946cf854b0c321872385c1d7017e042401a821b07f64c6499f81ab0a8a22743078d9f235e146c37982bc8ba31b6438591aa816b00b4013819901ce259c8c08189072604846c681d7085a0a546c881250246042401a8033263e174405a8d9f26b61b6487a8d930c1e4d0205ac035031217441c981211b1a075c14a8d910246049401680270332039c98f8967230210b40848033016a1b646c983fb0c2e06aa05ac06b17f21bcc40187ad0e1602d22e8c189072604846c6808f017e075c14a8d9100d600d40918125005a009c0cc80e7263e21ac48c8967230210b4084803317f236949b88d9f0c3228041fd8d930db21c2c37987ad0a1212246ce85d126ad4dc66c6847b26b701ac379870d016b02d46c9531f97f24c7c6d2854b0a8e36746cf9275a6ae4dfc93a531f97f24d546ce853f1b424c7c2a28d9ea63f160498f53558b9a4d5a4b3c189072604846c681d7052a3644035808f024a048c05f8027005a06645fc88670a76039c4b38da526aa14fc29e8d9d1b3e173471a91aca6ab06240908d8d03ae023c05f82951b2201ac1c98867005a009c0cc853b268f0294073531f8eca49ee38491ab90061eb24b3c54101490e4e013802d033203a49bb80e70aae36820c4c1211b1a075c21682951b22048c05f8109004e00b401981991b4e0624074937701ce36842a985550aa236746d28d9f0d6618641c98967122a1d1c4c084c58de61b646c94393a6ee36842aa8da50aa2367c30c9181035106266d381211b1a075c14a8d9100d6023c05f931f2232219c8d4892f234e06242d083931b3a1acc8d584d4872716840908d8d03ae00d42e685c31b4a368c5068e071b4106260908d8d011e02fc0eb82951b2201ac88c91e9126200d40c48da507261acc2708d9c872702fc3a386f324f5062688c8035098a36746cb82951b221acc03581211b1a023c05f81d72352472c8d3839323f205c40c492e326e232aa1c9c2951b221acc0908d8d011e02fc0eb8392a233048c090854f0a9a15246d28d9d1b3e44648d6531f8f924c7a93dc1211b1a075c21682951b22048c05f803324f54c7e3568da7024236340eb842d052a36440928123017e00cc5fc87ad0d1e49ee36c8d932632048c09080350a9e150c2a68da51b42367488c90c88db30b6493d82d2852b4c7c14a46d585324bc46554295824a048c0198bf905120a546ce86d18da21b643d6429597f20494091803305120bac6d381211b1a02fc9ad829519564d1c36a81d91b4a15546d092f185264bc2721c50907f2390a36acbf905d60a546558da70a9a01b404786d526a94d6e9af802d004e066407380e917f20494091803305120bac6d3854d00da04846c6808f017e1b549ad9355a6aa46129adc02d004e066407381d91b4a029498ecdb725e11b565fc819902e205b43e786c10f5902fe18386d51b4e00cc05f931d0d8e0a2298ec0bf05223654186931c8dab4d6c05f46cf8e3e4032175c6cf0da902fe013802d1b220c5c1858d991b2a02fc4fa40c19012369205fcd910632369c2ae8d9f0ac2367424485631b4a0c446c9830b1b2a0c5c6cc80c1017e0c1c08480330eba0b4c16c82eb07f210346c78d8d042e2804445883100824d829bfc55d0e1237e29bec1df25a60ecc6cc4f23863216ac3598f22a6f7150c18d91a8a6bb1b1495751d98646476288bc18723851d168b286a483334d840cc91171b424ddc9ae8d9d25de364407184f909ea368c6cd90d120ee258c35686c50b42170c6d28da71b164da43a2831904f6384c6cc81eb1b19066688b8da1033215040f38da4a6f3008c9304199a22e36849bb819925de36440e9922b03c207946558d8d1b32023c18b923ca6ef03cc9b041998d5a4d746ce911701c6137c9498198a6eb43446cd537180fa001c267535da6e24d729b9c4e71fe14dc688b8da10a7e4bbc6c8922b03c2079c0f28cab1b1a36946cc80f30b5625fa9b4c54b26d2367288bd361222e07946cc53698a9e151c6d38d9f092e132288bd11726bb078c6c5511781c6033c9b4874526ba445c6d35369a5de36441d1936910fe45949778d910746074c844856f01e2363c14f8d94a6df1dec2c2536d845e0b629b5c0f126c14da60f181e11b16443c6c6531da63a36629b2c6b51b354d869158caa8e8b1d149aec1e319f91d169b2806703c607840f381e51b1636346d28d9925de365c6c8936105524d743a253678b8618223a2c31b011e074c071886b12fe24e42d085ab0e8a367435684e2a6cb153c9b18da503e233f29b1c54d0a9e15246ce8da52542367a9b0c0e3019e1d9c1548d950ed240a46d0535f852a32aa9aec0f11b294d1e0789346a6b70c3c9a342918522365a9acc0f321dd4d5e2b088dea6ab010499753538b4e06746d1534f87ba365a9a6c103238d4d2e29e84850a094d1e1498d94852b0a546cb53459b2a4d0e1548d96a6830fec0d550839b4e1da42a180f50d5a0c1c07285a12106362c03481db04f636441928d931c3e4cf6498874484f7076c03483a325aa46a48e491cd002609ea96ac00d001e4b52888c76901ea0c1c19583271b22364c9898d8f267e4444992508389b2420a982c09104364a1a90fc307063e0c846c88d9904360e8c791c27b10fa40026e5cda70a9a153c2a48d9d1b4a367c6e5868f1b91372e328911481bb362c0ee8da503aa) (ReplayFast.packedGroup 6 0x362c05f8109006a13742d0886702ad1e0e6cc8aaf1b251b4605a8d8b004e00b40cc9009020e366491c83a31b21045e01a811709bd0a863b492c8822f05641ce80b51b1602fc084803500660394069853b0abe15642a982891b4a367c6d08d9103ba024c9bb83a31b32365c150890302e2045c27042a1806a16842704159816a362c05f8109006a056429d855f0ab2154c6d28d9f1b42077404993772392168427081590abe369405a8d8b0a7607742a98da126ee02fc2ac8d9f012601a48f491650d5a1b2c13c8d9082b34d841508d950f06368401a84dd0b32168426f80b51b1604240cc8bf902b216f46d281dd02ba440436881711b2e0294338935123851b469b586ad016a362c05f8bf91f3e364436886d7024e369c6c6854f1c2505661508d9526d600d426f86ad09ba166488380b5017e175c67e815910cf44047cf88038d9636423c1d22b19561e0c1508d948f0700d426e87831b4a16f46d180b502b2440467e84f9109e1c2a3c1d377006a137c35684dd0b32168405a8d8b017e04245fc81dd0a82472404792d51b1a364409386d08e174dac04145d18ba201fa30ed0950ba300141394159816a362c08485a10b7a33f40ac42a1816a362c084803505420c7c190831d1b2236646c984dd09be16843568f7708f721f435242a1804e00b40cc82858206039a0c2c28911be0e742d0900082bf222c8e6821b01930e8c13940b5817e042401a8bf90242048c0928d8d011e02d4064815f1b4e0c8c1978329065a36546cc8d931b224dac1fd806b054206146ce93551b4a49d46cf8a010a8e45da0c2cd97030a02d40af8da7065a364414283291b2603441918d95065e36648928d97073a04846c683fb26d606640b682a31b1e221c22f898b04250a1605a815f1b4e0cb46c8806b024236341978d990652364c1fd821b064636549b580c901ca023c05f8109006a22748e691af22f246a415e81ab0a8a1bcc14242a1816a057c6d3832d1b220ca46c9821b064636549b5832f1b3203940908d8d024a048c05f8bf90d5a38d46ce870b1146498a0afc0b502be365418e831f1b263644150889d08f61ab499f447b8542227405a815f1b2a0c7c6c8831d1b26086c96080b501ca00d426f42a18242363405a815f1b2a0c846cc831d1b260fec18f8d910436032407280bf021200d48d79179057a06ac37986f5050b183c28d8d9e82bf057c6c8922b1956019c0908d8d016a0cac6cc83251b264dac0848285223203ea0afd36b019202d407281211b1a023c01a815f1b4a153c23d8cab099e36747df936b0541133e9b586b305434c24150447b819201ac0908d8d011e02fc8d491a723d245940cc847b1b3a1acc00d8997002e00141ce84d5230a16840b8816c88f702d40728125024600d45fc8992852b48f487786ad00864dd20afc03502be150c2a68da11b3a1734864415fa6d64d84064806b0242363404780bf235202d407280350332057c6ce86b32622265c278839d1b2e368c9718a7282bf173426e40c9816a039406881211b1a049409180bf006a009c0168199016e07640eb8da51b323e2c91589f50656369c6558d951b2203246ce89a7260e13c49968da10b0a368c2df8187222e1e0c91040c997f2057a05ac1211b1a0494091803517f203242678d9d016a07646d2815f8b9a11ea05ac02d004e066406480e7014a057c6d3934d1b2a1da42a180e9016a366414a8d910242363404792fd099e367406480351f7d133e0af8da7005a009c0cc80c901ce0a546c880bf01d248ac05284c5a64e269c655447ba1fa237a1a7c3f91401057e01680270332032407380e9016a366414a8d9100d604846c6808f024a048c05f8109006a00cc5fc880510121eb46d281d902be367c2a38de90c32219c8f4886b1176460449791651232280431e83f90b4211ec16c8d9326324494356839d0eca11743b3845f069e0d0c6ca447b8de61a3c2849357091236720afc70908f5032614a8d910ba2057c6c9853b00d604846c6808f017e03246ce855f0ab215846d28d9f1b4e076430c86f510d6246426240c98192368414a8d910ba2057c6c9853b00d604846c6808f017e133c6d385630aba36946cf81d90c3248ca267c21b0a7604846c680bf003e006c35988a5263224240ec84cf1b4a12242ad8d9e819317440af8d930a76034c05a8d99052a36440908d8d017e00b42a980c90aaa36746d38da50d66076498c45d1a45632ac078934482bf02d46cc815f1b2e0ecc969415f8a760a546c8806b0242363404780bf003e219c8f491a910d646048b291a7123206246d3815f0ab215446ce8da10d664c2c267c53b01a6133c4b484ed19563d34930415f8242363404780bf0a760a546c8806b10ce460443589190312369c8d491a701a602d46cc8109003e00cc6cf85d105b20fe45008da50abe15546ce8da10d66122491284cf19564bb40af92608ba3367c29d808f017e01ac43589190de6131430c8da50abe36742448504898b14ec28341898a76042401985610ac615746ce8da51b3e186450084891c8502d614a8d9100d604846c6808f024602fc0848033085a075c0c4839312ce460405a853b0ac2158c2ae886b1b3a36946cf89190c32280424483fb098a142205ac967230206241c981211b1a075c21682951b22023c0928123017e00cc5fc80b50d5a38d46ce870b1b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369408b8d8d0176367414285a10b4e368c33482a721ce367c3078980850b48ac6558001063e36549b580b51b160cac6cc81db064a364c048832d01ca03440088da5022e363405f81090332240c0b88cfd0cd206cc10988390cb900060088da5022e36340948127016a362c05f810900662fe40dc8001050a369c175818905120e748e4829b83b6057a142c285053232ac05d92f11b39000614280bb1b3a000436a8da6800302d46c58001029e00446d281b9022e363409481270176367403480bf004e00b4019819917f20bac0c48563051224fc073884910121f347ed90cb1b1d00069af80bb1b3a02d46c585a71b46168414280111b4a06e405f81090066000414d81db1b32202417880d30022369433481171b1a04a4093803303322fe440387ad0d820a2444a934f04250bc605d8d9d1012369c013802d26390a9e2ad869c800302ec6ce84ef0022369408b8d8d0332024c0008d9f00fa156c30f88530cba24848c7429b80d241ac4359209073a242400382890d5a25a2142c0111b4a009c01690411b4106e6013802d033203a49bb80e70aaa36820acd2a910363d1a008c01102574bbc6c840118256365405d8d9d0372369c359829b016a362c0cc8285002205641ce83a3239e366214dc0bb1b3a02d46c58109063a0c846c98d99074611ec81a4285822e06c46c64011817636740dc8da70d6602d46c581dd0b5602fc00841b98256365405a8d8b03ba02ec6ce85ab022e363405f810903320c8c1c9818923920e741d18d9908e206c422e4189822e363401a80330122024c6c981891b3d04ae095936083571acc008412ba6d602d46c581dd017636742d581171b1a02fc01a803300221acc6d3812b0122024c6c98d9f065206262ae870d05b206e428d412b816a362c05f81dd1b2e02ec6ce85ab022e363409381090332240c8e4817119fa0e741d187e51b3211bc1fb832f08ba0a8c8ad4011a11e004426a4117822e0a6c6d38027005a0664191839302560a120afc8091b3104ae14d8da7016a362c0ea808f0176367403480bf0a7615742b1855710d6367c6d28da11212057a08bc29b1b4e02d46c581d5011e02ec6ce8069017e36549b5812b10d6242408b855d0ac6155c6cf8da51b42057e24485ab264e133208bcd9526d602d46c581d5017e023c034812b10d624dc8fe91af25de364408b8d97074636641ce815f0536369c4048da50312364c9778d91043602ec6ce80b51b1616ac14d8da703aa02fc01a819917f21ffc31e860f0c32367c28d86f30e060af41fc845d08d21fd20c4c0bb1b3a02d46c5829b1b4e365408b92ef1b220e8c6cc88091b4a16ac9b581d5017e023c034812b10d624dc01a863d0c1e18646cf870d0a3504ae05a8d8b25de364408b83a31b320a6c6d380bb1b3a152c06041179b2a057c05d8d9d004e00b40cc81ab1b2a045c6cc936b0536369c05a8d8b03aa023c05d8d9d017e04248e485ab0181045e0af936b0536369c9778d91016a362c0ea808f0176367403480bf0066066415391fd12fe045c0959179122216842d585a71b260fe46d28da303120b64379870d1b3e1224284860f0cd21972153c0bb1b3a009c0168199035714ec29f934682bf4dac14d8da725de364405a8d8b03aa02ec6ce80bf021200d4072832f065236646c983fb02be045c0d585450c1e367c3af851a85374bbc6c880b51b16075405d8d9d017e1acc2a6829b054e36549b586cd0746219c6cc42a78536039405d8d9d25de364435980b51b1607540848199063a0c846c98d990436487c1fd83a31e4616842d3897b0d9a36946d1889d26ee45e46d082f103550a6e05d8d9d25de364435980b51b160424013802d03320a9c14d80e926ee4dac0ac80e71b4236541d185550aa236646cb8da51b3e11b47d58976853702ec6ce854d25de364435980b51b1607540478069017e47a4435916512121b3414d8d95099e006c6558017000a13540a89184853702d46c592ef1b22365c05d8d9d0a9a075405f808f00d247a48b286b3053648a46c746cd817636742a680b51b16075405f808f25de36443598996854f02ec6ce854d25de364435980b51b16075404780bf073a265c0acc0bb1b3a02d46c58109004e00b40cc80e926ee039c6d085550aa236945018d9e825702d46c5808f03aa042405f806922e9045e05a8d8b011e075408480bf00d247ea05dc117100602d46c5803517f202ec0ee81d51b4a36342af81270252264a05dc035005a009c00f80b51b1605641d18d99017e045c35680bb10ce0e740cc8d970d9a3654236845d1dd225ac6d0937700d24c646c992a91b1a04ac0478599133247a410b89311b1e0a9c26e46cd816a362c0ac8d9707463664237811710fa1b343698561017e02ec35680b51b1605641d18d9910ce0e7401a801f004e00b4019819917f2117466e84dc90fb02fc9b580bb022e1ab498c8d93016a362c0ac83a31b32219c1ce8da7110e4bf443e808f08be4c5a443c1170d921afc6d38159073a00d400f8027005a00cc0cc8bf90ed23684864859919ba1174999920e90fb4dac97e8343001e4cd445f486786420c9c6ca8d9326d64c6205dd3610a76045c0ac839d016a362c01a801f004e00b4019819917f202ec67e93631b2e369c4e186d30d9a36441d18d99065e11bc073845d19ba4b1205dc0bb018a14ec08b86ad016a) (q (ReplayFast.packedGroup 6 0x4364557874e8183362c9a292ef1b220c2c9158cab26d6019c0608da70d6615340d58a331332265c49f800502a20e2a060c073017e3682039c4b7268a4bbc6c8830b245632ac9b58199260e01cc277853f1b4e03046c980990652039c0388d8b07622684033893f235243bc4328849239a0014041815104e50ec60ed83b91b3103069778d91245632ac9a293071b4e12dc03983b11b320cbc1db83b91b163a4c04b8d8d03b203021dcc1dd01810ede9778d910436024429f922b195613bc9a2830b26d6019c0008199127e46a44328849239a1684041827302e205441da43b1a5de364410d80910a7e48ac65584ef268a0c2c9b58067000206641d8893f2352219442491cd0b42020c139817107460ed60b48d8a876314fc9158cab09de4d149778d9106164dac000819903b6362c1d68273114a45ec42490950106001c0b881690b422cf21d6c1db1b160e7497a4343861e470c22f83430e621412192c3251b2d0e4e1849324864b4df40ee8d8a8543010c27a8eac852313bc994418989ea3ab424293290e6221244798504830b05c40b3415ba672362a05ac53f09ce35c2039cd9d1b2202d46c780731b4e4c1c9b040b5861601b49bb853b000206649898da70aba158c6cf8da50126122499380b523d224fc8d491651092469c2668f67073a174497c40b5800206640ee8d8b245602d465590a3120e24248b28853010617440b882a080e70ccc0728199121e0efc655402f85224abc6d184f90abe01cc033819917f236540ad88df0b9a172c6c58cfd0e1621248e59187031206146c68097005e039a0c4d37706560c941968d991b26369c0ed809126f5056e2478d9b0086125c6cf92af1b4613e42af937700fe3ab43b48da7065a0622017c3930bbe00040cc8d951b2e00bc0b88cfd076a059a017c001005e25646c5402f9092474c1d88d99230e034c5fc81db005e0e741db83ad02b616842d38d0c805f03a4068802f05124cec05243b181a20a346c780e903320ec41448889042a0cfc6c94393a65e0c4e02080e900fd0bc62ef800102e233f48eb8d9685d70c2c9b580010332472c8e680830c3a05c467e82a1873a059a14dcd9b008613e41508ead050b4a4c6cf42219b16076c918418990a6248442488f30a7a43446cd80431d5a121487d85050ece42146d3415d89e213dc6ce90d31b35045e34486aa817f4d0c6ca8d970372368c082936b0eea155c08b81891b2621248e9815d1b220cb405f41b9820a1dd42ab9028831348ac655855700022fe42ef8189010601fc67e803b0086010493f8d9b1b1e0ee41d786a90781062627b84f11b36367436290d082bb00040cc917b267e4494356839d24fe362c1d18d99065e11bc3b286f320bd045e9158cab020a1dd42ab819917f202641949253238e01d40018d8b1b3a22a46d18cfd0b4e020c92690a31b3e1ac4356851d26c902fe0cc80730d8e42a414787651b26363c37992b68177123c26440b5800206642d085a302d2061c6d1402f80ce22241108d931b1e02441898041230900b64688d8c804f041c8ec4011800200bc00e80310136367c2a28d9d0d8a43e2000cbf9006a02ec6ce81171b1a049c09480010a7615342a585451b4e36946cf861f24f6146a000c027005a06640088da502ba00046d3856301ce029405d8d9d264e00046d380111b4a48ac65580b51b1602fc034828502ba06e40c4829b10c900060ae80111b4a009c08b8d8d05d636549368da1017636740008d91037202fc91584c485d702ec6ce80011b2200446d2815d004e00b4915904119564c1c6d0415d850a00046c880bb1b3a02d46c580bf02ba0bac6d386b304f6366419083271b2a364c888933f1b4222944848e1682bb039414280011b2200446d280bb1b3a02d46c58109016e4ddc9b58da11b2a1b44191831d02ba369c6c9887f0d661d12175c2850002364405a8d8b017e042419783291b32364c0ed83a324a10a160008d910022369405d8d9d016a362c0cc85a10b4e368c175937726d606e46d08d9501ca199c3688323063a19746d38d930d661a94860828485d702ec6ce80b51b16169c6d185a1000236440088da5022e3634013802d05d6076c6cc922b0cd220246558da705e241046d093071b2a36dc2388aa326a6365a178c66901ca06cc87342eb8002364405d8d9d05d636641788321064e0cbc6ca8d931b4e024410d856485e30e4c0c482f11b4d0e4e05a8d8b072605441ce82eb1b3202ec6ce8069017e46a48e583fb0002364408b8d8d016a362c03480bf00664c644cc8d93042e103495392a91b1e35fc16d845f22ba36521fdc4c301064d821c9c2eb1b3200446d2839325910bae05d8d9d016a362c0008d9100d202fc1d182eb0726369c0c491a9239647341fd84c30ade174497c8d8e87f702fc00089971b210e4e0008d910176367405f86b3132e0bc605d8d9d00023644359872f0022369408b8d8d006a02440498a331b26367c2ad861f0a361c3c52942eb800236440088da5022e363405d8d9d006a039417580910126364c6cf83290c3e146c6d3870f0d66294c51942eb8002364405a8d8b00d202fc8d491cd05d6369c19491251b250bae05d8d9d017e1acc13c4285822e363405d8d9d0c1e187c4c08d9e800300041928d93012202fc18f8d9526d602d46c58069065636640ed886b12320cb46d380e50022) (ReplayFast.packedGroup 6 0x133400b8273073a49fc6cb40bf82b6212406e8d91000a16849158cab09de13c46d08da3018216fc05f8da482b748ac655800301d200040cc815b02ce05c4973808282b748ac6558d9501ba364400285a1000603a406680cb00022fe41ce87d302b636942e385bf1b4613c4189807f0106363c02181ab044e49246cd415b861648ac65580030a96029499382910c3a001c59e88a481bb00044ac8d96817f152c47f8003245632ac26984ef014900b60818d948023178c5b44005800206641c540038006367405f80050abe0c946d24005800636749a292ef1b2202fc0028d8b03b636640cc81d51b1a025c03a81dd1b4a3e2c6d3802d1b421da45578d9306164dac0ad885111824c946cb82a31b1d001606e802d1b4200440018d9d00ea4d149778d91061648ac6558001033205bc1ce815b109245ec892827304f2364c00286ad013246b417f80e71b3e366c19481891b4d056e06e802d1b42000c6ce922b195601cc83b8d9a81bb00b46d080031b3a01d49158cab268a4bbc6c8936b0332056c6cc8aaf1b260574356933f22f6212406e85c31b460bc48d240dda45632ac9778d91005a36840cc80031b3a01d40ad8d99155e364c0ae86ad267e45ec42480731b3602fc6c581d503ba36346d280970b8a16f407391eb01b905760ad8d99017e00b46d080031b3a48ac655934502ba362c0ee8da50b7a368c868829a82bb00b46d08011000636749778d91268a4dac9158cab0b8617346d18da509f21984175891f0ae5056e05f80031b3a076c0ef815a817f00b46d080110006367403a934525de3644185922b19564dac0008199017e364c0ae8d9b008613d403990ef1092024c007917b1b3e09cc2ac839d155e36641d18d9724fe362a0aec0031b3a123c05f8d93013200b46d080031b3a01d49a2819902ba137c55780e709ba3664194908282bb00b46d08011000636749a292ef1b224dac2b085591b4e367c3b4809302ba1384356818525fa36620aec5a1268a4bbc6c8830b26d648ac65580670022000c6ce85591b3e024c4358939126e00b46d085611b4e1da489f82db0abe369407280bf1b262fe450687431b461bcc2dc85c1253502fe0168da10022000c6ce934525de3644185922b19564dac03380912632387c8d486ad1262472c0398d9b091e4a4c8dd8d9f1b4e1bd43b4874280e7010c27a9328805b02fc0018d9d0aa601d49158cab268a4bbc6c8936b033205741428aaf1b2600b435690d31b36010c03989132396473403d814d224901ce0018d9d0aa600b435684df090201cc6cf8da7033201d40ae8285155e364c37a80110a0900b60398d9f1b4e000c6ce8553033201d40ae8285155e364c37a92ef1b22086c00893450616000499f889d235e244415e83f90a0e183c0d1802c82bb01cc6cf8093000636742a9801100ea4d149778d9106164dac0cc815d263206143c1415da68a4bbc6c8830b26d601cc6cf8093245632ac033801110d624646d3908b1176000c6ce8553052a066435690d309be05746cd84811b46010c8c2817106850616008934525de3644185922b19564dac0338001033226644cb8005073a0e8c8c281851b150a166cc81db03be362c6d28f4b0e9e42da039c0031b3a4a4c3568da700e636640018d9d115e00449a2936b25de364418585a104f6362c2e484970aa648ac6558bf9132606ac7cf892f135906ae000819902e2059c1d78d9680e7000c6ce84970aa6004403a922b19564d149778d9126d606645578d9321924a4c356851d267e4c146cd917b0086212484a84f71b46170c9508d8b03ba3692008c0031b3a00440398da70a920a12039c1990006367403a80111b4e15246cf853b268a4bbc6c8830b26d648ac6558073035608846cc8aaf1b9622ba008c3ad1b4a4d149778d9106164dac9158cab00e606ac1108d990006367403a80111f150eb69a292ef1b220c2c9b5922b195601cc0d582211b32000c6ce8075033215042a785471b42369c6cf832f232906ae29d80031b3a01d40cc93631b4e06ac6d285410a8e36846cf919525261d4481441aba6c6369c001935d1b3903163628d8080e7000c6ce800103324cac0b485cd26d23692001c001033201cc0628003035616841c5d32b02d101ce9778d9100e636840609345061648ac655936b0002066435384f11b460ed41ce838b1b16061c0b3438b87160ed41d68d99245632ac9a292ef1b220c2c0398da101824dac35384f11b4606640ee8da51b2e4cb40ce930c829b0e74000819902e2053477043b5871601cc6d0922b19564d149b592ef1b220c2c06080bf1b4e1a9c2758d9b076e0ed48338d3c876b05c400081990b42053c1da43b7a5de36440398da1018248ac6559345061609e48bd8849114a24e4484838b26d602fc6d386a709e2368c000819900f6001c26a85a10762362c0ee8da512da42da1d8c18702d10e2e9778d9100e636840609345061648ac655936b0002066400181ab0b4205bc0b4839d02e24c52060c6b3018106ae0d585450716367a0d5c0731b424d149778d9106164dac0d580c0871701cc6d0922b19560e2c2759302871701cc6d0934525de3644185922b19564dac4d380c0800701cc6d08003018302fc6d3400381821ab49158cab268a4bbc6c88d8b00e63684185936b0332269c2a681ab09e2000c98c85ab1b46364c6d286670aaa))) (q (ReplayFast.packedGroup 6 0x7a40dd499380da30da4c0c41f1f61193e2ca864e92ff0de4705497b8e4e39524bbc7b91cc5065e0348196811303b4044496d803e286a4b4c7b31ce1259e38d8f6892cb179c4ef493986ee3a2a31dc8af09fa14d2265d1b70c761f7a148c1d52439056e03481db23d101c603880990446046402f8039064e436c0f791830812132c0ad81688037006c49c8dfc8037085c00d917b1092011c1488d5b24d60aac80e4939842e006c45289090d6602d482689390a4a417249cc2170036229448486b312ca22740368489244a356c49c80f692cb085c00d88a512121acc04680931bfa41742909061016a14948264939a20a060c7468f0b0096042c4164937863610f2497c0ed2331247e0ef8e6c82bf057c6b684f109da13a46b5415f82be247c27b84f31ae5247e83e84f91acd057e0af907e92334bdc829490f903e19da483c8231c41237e19985670ee122ee31381c70a6922ce21788869163393c01248a987ae17020bdc15102f5170640d85c09147088c91a48a18caa30aa448c3f52075221e1b58e4690ff05a41f0816e90fb0a0c143876490d7332c3ec486789ce200a0a7c14f029620d2432c7b125c1216e3e6880f10a310b47ac48438aae004a260c5eb098120fe22c91b4900719ec35b415f82be42423f9c6431c311e5e37a8889081d1e0e031916904d51dee25a805d0a691d463948511096214da3a6c08d00ce03ac99047458aae4dba3a1c5150fd61c5c38a87a70ffa1882329c6531cd11cfe3e68ea48bcf1cfc2f3883e8e7f2a342f58b848a13018425a42e18a120b846d7470f8206084a2ecc5d902322652385c2cf04651c0e15786f586560a2236bc3d5053909c622482708b83170440746d590823a8a369c71f20d91b4622185c11d651b363288e32822f1c7408b46c18ca24992353c53f0ae91a7602484a923c202821d0c23f128a23141d086a08c7b02943d3924e8c3b16fc8fc45d18cf61ef43cb45cb86d2272a2e3c7c90c9617163b0880a8b83206c23f9013101901d603a8e36800b152400245af885234ea2b2c0611a9a12d2284c09d05c23b3c1718ee68a0f126c26e44d3865644b2268c143027613fa267c0610781133602e83c0898b1f2440744b79a42203a240c10d12c90fee27583fa88f7151c458446d852214fc974446980be016c0e843fba092428a1f2c2b31e210f3e08f8d2c877f1be471f83fc87730fac82543b7a436099405f43b58f66342c3d643af8e920eb63e5881710190e2e38d872106c50d0e38f931a867f00dc16882d7065211d2192c5151f6d0c4e0ca91a285ff10342d742f987d22ca2178c7210592107418142eb8e4a4972131c14304c50b7e0a189a2857b1d24406429b8e9a0be214ac4271a160e62146c42107c90a2e210913700be44ea0bdc7dd02f6210c4c742858e5a033213cc42704ae4952138c42106da44dc1e7828b08fd098e13189a2849311244c542218fe63d4210dcecd1f2a1db20d5c09b0ab636b20ccc7eb0fe611fa0c4c1ed11a106167f581851c5e05e4677418582ee05d466a415f9ada13d46ba415d8d1e1a24378415b8d2a3d8a0a6c08d06120b7c89f412b8cf636ea06ec42706e604ec94440cd8f66411a060c7310ed502fe39586aa817b1cbc84d40a58a2a131a03bc71f0e5a0092017c72d172900b639886811165005e2a081df127d004e1978dbe801f1ca469d40078a8203bc30c81a91122460448c885b0a06001c050400d86461dec1b14009884244ea002c48519fd000e28786ce800304ac6cb800106160aa46ca4001800a000c074922b195600040048d9d014a4b0c2a08543001a36946d38d910b7a08840af400d801236749158cab0a82150c6d28da70dae00ba004c0030a7e0292000c12b0002365c237922b1956066400b8d8f042e000c07480d100020024424917b04e60e7400791d32686365419f8d9324c600146c5800d255209c40ea8d8c801f005c6c78217001221248bd82731b2e000400180e9245632ac033814d127e11bc0074009802e363c10b922b1956010400080051b16000c07480d317f201ec03f8cfd1b2e02940818073052236546cd8d9d002641dc24790d10b4216e43568993250e002496a40178546365a007c091011e003c6c98d8d049209ca009c003000a362c05281dd1b4a48ac65584f509f2366c4b18da2801b00146c5800301d248ac6558091011e02f46c98d8d049245c2000c003005a000c074922b1956019c0028d8b1b32076c00091a9239a464449f884901a603046cd800d1b220e8c84489970c3a032405f86ad00ee004c1488f771b3a168417f400d800a362c6cc81db245632ac033800301d2000449f88490182366c6cb828d002e363a000cd99000a362c00180cd00020244049800f1b26367c0068d8f044644c46cd80c1109245ec06492f31b210306001922b195601cc052400d8126367c00680051b16366400192ef1b220e8c2b788a122f644044248f772196168439f40178006034c86590c51b3900160018103000a005c6ce85c31b4648ac65580c109f202fe05f8da08183001400b8d9d0b9a36942e18da3245632ac6ca80dd1b22000c07482eb123e02fc6d085410cc215ca05fc1050005005e6ca80dd1b220c2c00285a102b6212447f917b017e05740609263002e13420aec0050b42056c42488ff017e365406e8d91061645ec0008da10a7e) (q (ReplayFast.packedGroup 6 0x1f341b683d312d20d6471a860d21d624a41d988128c57359459187d7132223c43158b0106d233a411f823515a2346c71b462b908e09e456845e58bca177c66f8cf10b2a1f2c36689408bcb2d9c6b2885b1645084650a8b8b019a190c40c8e4b0c5608447c186770af22114911901112e225cc3d187b50f9620444ad89892476188439787d70a0216442f246778c86391440c8ee70ced211650a82111032159c2bc876b20223aea315c0cd16922d9c422862b0bbe3d343e68cd51645211632187b50f6e1ee479f8633171a2e14397842d0eae16547aa8b8e8c57190c32f860f0fae261c46a862b16461f3442886328c570dac1ff842f108a451c08881a924e218aa5d3d11f0eca14345d38f5e9f7f177c66f8cf10d9a3a627c1ca150f92171c9114ef1896e038c8fb4ee7841e3b9a6cec23508452076212881c929323244a4929e819b367437780cc9b3b0334392881717162e4c6ce8e4195a23e944fc8b009b3b03343a5c817204a1e641aa8e370602088c3a58d6985b248d4193880c8e9728542158817204a0d5472083010f361e643928749057a1d2c161878b2292202a5c3c8171c3d16be3478fe8841b2854726857d0e4a205c2ef89071b3a28fc325921712ca08343c540cd9f0603321f0c4251de10a763968d68819b033440a87af16922e445c5829d16020da48128ad1047e4b740d2429d96ce20545a48b87050a2b4419c8ad1102a18a45c485af08521c7c5c782b3244e2c8c1b692a507aa0f84955829d0bf604ec7dbc28f0e7d3ec638f8d209f571ebc40a90249f3f1c7c4fc42e585ca38b27ccc3df111903360668f839f062e1a7cacad1046a0d4471b4f838c5208245c448a991922554477476f942a112445442718f9a09c239bc23505f103365c38b4917222e2c5c98b670c522e2440c8737171e03345688339056600ac3b78b01046a10a492a8eeba44e2c8a066cb8f16922e2c39680cd016610ac58083691dd608d471b8303068a0b640108037096a35ba39bc8190e3e27e45808b37047e08d45688e37016610ac19983030562489c5918f831fae46d45c2842d0e6d3e0e397875710d61edc5c64f7f8e5a02cc1814835a61e3dd471b81071b090b96172894c834b1b9c5c641a38346069441a4f77942a1f2467d85c7205618ca7b4c72f1fad1c6634787570e313d9e4218fd69ec719ec043477b8ef6447a7acc9711e6d3d4650a8da3228a00e27a7c6430f4e1e8431087091e7d373e2298dce9dab285476a4f4d942a190c72588431e7d3d2e3ab90389e7f190c95f479384c61e4a2d9ca150b653c8e50a824d074a1a546d24f0b854e1c42784c8471f2a3cda05ec2b101793b9e30487cb252e3bb479f4dbd8eae3d1a4cfc71f217a48ea4bdc7c3102a250673484b68f2728544cf9237058a368a37cc7c9098a202c216872f07fa1e4c37c455b8d1e1d5c38987eb1e8d0d6650a81431b790d2650a872701660c0c71b834906b2074452c857b005e143c2ad850d1dc225044bd4ee180660b147ea4ecf8c0a2232656c6811959364e18c8d9282f717ac0bd4ecd846a396a532c72514c93ab66588dd302ee0b82751c7311e6d3a4e20f93229d170a8c4d14e81855238da738c42f1f324292736c8170e4a27e2721c7b71c8539561aa8e369c871cc44354e3f866638de21580b31c671cb418240b7816e01f2717c8191f05118e21784629c4341147854d439a864cdc6a54e1f8e4e033270bc67b1e11382e347875714a5380e3d58da3059e10526f5c0611e9d106620c84431dfa1b426f4d0110b8137661478a209b971c4438b832924212cf61938b3c9b7f03946d74dbb9efe1182399c7330ad61daa1dec3bd24d129365268ad894b3025c52c4db78fd219da45cc8b91bf603d46f548b981da03bc80d42e591720b926d7ccf708b9104e2098b769b5b3d8c6ec4da18b122daa32ecda10cb912b602684ac9b4f20643b14da58f5a368e2ce859b0071368640c880c9b3f040c23883629b3b079c33b4843903218cc42186769b371f644c3895b10d60b7437c4ce58f6e33926ccc7b710d51a5e3908697058e1c4a434c41d059221a24f8c42713e1365e0b9874c933702644cd4d958b4a0a426c9c0eb134d364606780e30b09363e20c840e9b1b455c8918f1087b30f341ec8f9a9b1716542eb4d7f901a404c4074d75820e161200dd0691f2e418482a801b1f9d35ce5069241214535c61e892aa9adf02cc3968d6e817f096c05f4d6d8f9a190c3194d6b8a0e1b6a6b3c1a119fd34f621788d307fd34b63e5848f0806137a689c4671a2623a43c892c69a431d5c8064d0d83ca49da67fd08708c533f63e5864919df203c66ec1e5096d335621792de98d3018c6344ccb8c9240824dbc08f0c32151c4db4cab8432085c7dc43ff885e0ffa61bc3691dd508a6149822905f530ae4448289065a426a5fcc30907952e5607f815e967b1e943cf87ab26d9100e32c840294e71d5c6e44843820a210a49bc1df126d22c636988b081930c5c06440a9a57a02a250dc1e71c051d2e38d874a80531a6c014437b8d360dea506c54526011d160838744940714fc9b942bd902e0af20cac19520a10036083800c9403078c88b43b183c60ec24efc3e91d01123606a848c939703ac8ff49c3807a492a4d6c183237d26860ba90c29333168c85f49978e36425a2e3c8190b8d07a63e592d88377) (ReplayFast.packedGroup 6 0x24ec4774fb1841637a275fc84310152f6e2b38db283e707cc5ed89b283e707cc75f845c97b71f0c40a8809248603845ed4f95868a0d4c0734f8d8f921d5c4094f8b83c605b27c1c65901cd3dfe1b48f1a9ae718646b94f67903611c46bf4f57889234cc7664f559dc6234432686329e9f17140738ecd0ec517163e586590b893cee7ea81d08edf10943b74f2b9dc649dc4684f2597360f5246fc8df261d3c1e6f68f01846a35aa778c991046a3bae4788d6a9a230acc3988f111a223cda106c7c3102a3864527820d096d369e22c8da69c731f0c4218e18910f10bc8a188869b1f14547d84d6b9a5238da580d0b922c2204a0b7c19f03ea05ba4bdc961161925a621580b3190920d62158f7e8fe71d94409477f867221aa28dceed23710e263d387ab1ad508360718764819b0e24066820d0886206c458879f0f32363c74d8eb3101a08144cd4389841208363f986ef07122e2c3f980cd041a146c66f420d97261dfc580820d1f4a2b421c4c97b17162e4c06687f3106a25a458088171162146c3cf8e9b07122c8c71c8da915a2395611a8e5492f720d43f987af12f5380e40b9294942b2854701499b942a266a52cca1514b137a650a8de89b4b28546d24da3942a368a20cca150831210e50a88429b5b28546d64d7f942a35fa2e0ca150b811b4650a86d09c37285470d4295942a0a521dbca15076d06ae50a81aa879f28541e744ff942a13fa54aca151529134650a84d0876b28541da429b942a0a6a774ca152491009e50a8026802728540094d83942a360a0c0ca1503013b9e50a92529db728547954347942a0d1a766ca1520213aee50a90269d5728548174e87942a43fa72cca1522bd1d4e50a87529c9f28548094981942a260251cca151471193e50a864e9c83285476d4269942a09a271aca151cb1342e50a8d0a973728545cd4d09942a34221d2ca150749389e50a8ee89b7328547804d1b942a3cea5d3ca15247d2abe50a8aae85ef285417b49f5942a27d25c6ca1520f12e2650a91f695db28549054a27942a289a515ca151f15265e50a90c681cf28540734039942a00e228dca150e4a1f2c74381e9102e107c45887730f3e1e6c7c68e9b01ce160405591590a6a124428d84b5057a265c2068dea92f7033440b88b092d339b43f94389902e1f342298db51d260e244064941853e1e2a41ac203106922ee229898a906b03343f98835083e281c50a841f05d61e7c3cc8e9b1d0e47c48ea48358fe61dfc06647f396ce1fcc066883511071ebc40a88b0906b2854066841f17122e2c50c8b93106a220c5808fa5166e2b4411a8db900ee02cc71b81b506060c747af8a3891073dcc066483597222e4c67887dd130e26444a288f1108e2b440598835171e3d2c1788ecd171920d67a08e2d094608d441a47f3910603345c588190fe50fce1f98f24910728545c88b8b1726033420f88191432220c5808fa5166e2b4411a8e4f01661cb471b879f05e20c0c199831d06a63a6c5c78e4301ce171c5c648839716206406687b307791fce3d783bc8def0dbc20d84571f0a3582363ca150f8619242fd8f668cef1a547bc43c79d523d6c1e343f38fca3c1a1eaca1510321bda1dece4f0da600a2066c0cd0dde03345c58b930e4a205c3a58e40864b1c943a48515064a0d0c11887a1064e0af2108c8af0db5069650a8425102e358c94a879911420af41029010819b2d24066821117160ef4104829d15a22e441f08b8f05660f545808369047e28ac4ae8f1103490f5650a829d15a20f845c782b3084a205450c87c307ce09c444685c1164610b4225836b07e60ff430288d711062ca21decb8b04222d24066867717222d9c40a87af204a2b4419c86c7171e0ef4580823f05c90ef640a87af204a2b441598b6717220ce41ea888d05ca0ef411a8b290c090f561ea8eea8d8f409456885150d821c7c45e8d21170a27e45c68b010cf60da411f89290d42161c4a288bb12e2159c853467784221f0c06686430c6610b47a686010bf61fcc3978a4f17222d9c5c58815169228643d7902515a20ce433b8b8f0cfa0acc91383bf16460da41ef86c7160119de50a86770eba3d5a1f9c7c3102a16543288f6f07e6311c32387650d8a455249cc2351c590ef640a87af0b2a19443608f6f188e25ec5278d610eca1b1435e83bc925319ec3de8eaa8d8f285432185391c9610a47788a150c8618cc725845b12520db45cd84cf0e7e1b1c5d3421184222e4a42dc72d2211211650a80b3261e3dd487f81d08cef190c28a8f4f2476189405287a3255218ca108c211172118ae23085e585620ccc180421197162d2406682110bca18ac3288cdf14322e143dc87d7130e23544ad84250cee1dbc5914677884a19dc1b5881b0f660a1445e8ad1171e0acc59288ef07fa08d4889872f085a389a3b7c7cd0edd18ae50a862b19be33c43e589db1ede07fc911462b9c8a206c59187bb0fae261c46a895b084a18ac33bcb011c723e546d4462b8f660a1445e8ad1171e0acc6c686f9171917961088b8b019a2d2433b85e50ca22d9c5c287b90c5519de4ba8cdf1f7e191c1b587bb085e06848ed45e5942a08440668b49171617943f587f90fda1fa45b38d65164614e431587910f6e1ee45c68b850b2a1b047b78aed127239a426c8039015e19dc5808ce9047e08d45688a47196519de57684d91272)))) (q (q (ReplayFast.packedGroup 6 0x82c7688aef0baa3d22350c20b0f2a2bd44b08bca89ff17cc54f428b8d223de2004d137049a0a2c00483cf05160db43e883d1050e0f1480684ff09b23cd44048c1685d324e417c420b85d2082c1e8828707a60db42ddc7c90a070f1422d83c9071b10a481d42e984160db43e483d1050e0f243d98b9700b20ba47eb872f071a135c51f902f0ace02e43b5823512e225cc4a289890fae1e343508a2e89af1ecc2dd86c2871b03342f989b9123d0ba63d9820b06da01641e88287172e1f241e28449051b3bd448f420b8f920e3421083e305760ba4146820b1cb237a4348876109ae1b6c14782f885d30ba41c687c907c60aec21087d52152182c0668ed10a06247c288859b0c4219541028de88a0f0974030839a8a070f8c3e484210da217048b090a9094f391c7ff438d871a0dbc7b682e9071a00942e3836f0f92106c40c8ce71a2e3e1407387b30a0e03343ea8b9b0c1217645ca438d871a080c1c682e907d21f543018f6d027e0be41b9816f854a05ba1c6c2e90f921f541c685e70c123d3412a8b1910322c9c53d8ab9215e0eae4c888f1131a2104948438d819a1ab4768814f16621eec3eb898d130a2104466838d0ada2dcc85390ea871b2d7c54b414f871a183c0a78b2b0ada2c643c083391571053e3dd87d7130e26344c2894512b62104466873316b6459c5928f41094e129486590eb21ba23bc11c85030e6a244c48a91cd1246498c2b68771214e0cec5b48b47150a28140a7836b07552d6e5b78adb0f761f5c4c6884120f2429c2b68b5c871b391c73d8e610f761f5c4c3899111aa256c478838d1d3e27f4863438d96de3a245ad42e9871a0fa458082e908420aec40d85c51f612c0668b8e7c85d30e343e482e9131617f4699902e85d30e341f480cd160210a47b6813f05f20dcc7398235123e0ba4288912a85d3391c6428e7b1cc202743dd82e91d2a1f5a580c7d512ea3a647f785ed1d8a10bc3dd8ad9176633642798db2871b1f241c6842107c60aec368881b0b8217141028f56871b1f241c680250bb21e562e3841b06de20647c28d170f92339c7eb87b317362e342998ce30b2a1b0a2ecc36f0f660f04267825d13450e363ca87c90faa183477a838d123e146e01a84d921050e3677a87c905460a5c1c6803709b217621c6c4291dea1f243d9838d0f4e1eac1cc8359046642e458090f70db50e362148ef50f922f5c1c6851b0bae196c328848b1a052f5e21487b31c4a2f5a2eac6510ba92d6e5ae862916b509563dd87d7130a44cc466898712b623548758255210a27f45b98a9d11662e824fec36b0cde0acc2008feb16d509565a58b4d150227f42c4815104aa3dda5e8cb1916ff211c55c4b5f96fe2f444598b5ea1971f5478c87bb0fae26444788985119a43ac8658b73153a2e844438b54a1d72b2c5618ad5116629aa865c2b3218f211c5a34e479cc23a7c1598cfd969a18a45a74795903233f222bc1510f2a391a17bc45708aa0bda862cba102a22a727c2c4571f0a13126d0cda116d1430e66e86329cb30fa46858e58a18320e484ac6591d994116140909494230c24508468596622be455c92bb162904be54d836714661eec8228da914c21f6c0258987130a23348cd8b9f025e054472383ab042e0c5c931889d105a1a142c5897c9cb3396401985b29f631f2c7d84b4583a22a8c52c4b17968a009455f82b3162d42fe3218f76a1530f8c83ec7c90b8e41f284bcae10cde2d5a146c25d02820a3284ac2c5046519063208ba2a1231f247a6508f965617c453d508b9656178c593487b8aaa155c6d74777931647cc7eb41ad8eee21ec0d6911d01cd3f9e32d8fe696831eec3db8b40a113194c32884b6a10f2d44842cb2d177e2b6c3378b6e96731edc59c4db19b622a6248fcf5504ba093448f50838b2e26522ecc42905f241fc1cc8143079e176283fc7ab06e626527aac42901720e6c0a18d0a97af0d641cc491f88520d6468583968a9f153c48f4b838dd6033259cc7b90f762ce25b2c3551687096c71b4af597ae2d0c57a8b6520f22e0a5e9c25f05f12e0620f8b618f621ca413a4b3f9eaa06bc32184b695df00945e98b81167e2bbc83c8b609d773aec4c5507d9d76170283cc2b31d1139f61f487b306de2a9c787824d04ba04e427f8e7ca0d73d6c7ed4865885621921ecc3d907891d5622c875520e541a62ef902f17232ee42f68b90a0cf209c85d505f84be495282ecbb90be22a7a130c261049e00e208fc11f1f81414e1ac8d70a0a32d2c2f18b4e802300445b650498b0215ec07350478f9a116c326880ea05740ac5ce5045973e17ac54d47158e5e41ca329c5950ca508c61188714a08340ec1e44b3b96762eca228c45901cd113e227845101cd40ee1b683b302d204641cb44cd8a62133429a503594f217ac581502f8c923afa815c5eb15313afe40c8ebea0530dd420f8ea908a63d6c1e64e9388a63a4a813c5630301404e2168e92a01b0db4004900d02320f22808c97f1d4940361d2913680c715f471b802f261e018c8de4e7d879e39f254ac5971529402689e8b0c9e17095c71b4e3f846a38fa2ead2970b2a3e4c3068eed0bb6175426c92928eb7095c74044118eb21d6c0734211842240321d7c22f05ad0af63a4871b075e0af494187a50f423c2c208436186c244e2800c2b311dd3fae30b90dc9fd3490c4064fbf9286) (q (ReplayFast.packedGroup 6 0x2b2c27f8b4707ca1b663708b708d771f541fb87bb0d421f5c4c6894f0472096c37087bb16ea248c5b846a18dd608e22f5cb4705662b2a260c009029d0d0640c902482f70fdc0bd4239825e08e43d98009068213048558987131a235442085eb15b642145de8b511d46106c8198bc08bd704bc11c8009068213043dd8dd12156261c4c68841129e23543d9842906f616dc0668867206613fa2dbcadd0cde2d4a260cb6f0f761f5c4c3837b048b256c46a8acb168e0acc86e824513f90d0611c82570682129685584579dd626421a0c2570f762dbc33e87d7130e25144ad89a71e8108e63dd812f0fae261c46288d5047209cc1a08adb210a2d440128a2f0f963f5c40c83ab15da2f021a0c7bb0fae2614466898712b6235446289450b423d0471682b7156a19bc1bd8afa856f380415b427396de2b2c7008afe848b140489542398f761f5c4c888f1130e2314122823904e50ade02791670cfa1eec1b3913d0476292c8cd8487021e20dc419920511ea184c30a859121ba0ffc18a82b684e73c1c58442458f761f5c4c3895b128a1a7c5b742398f761a82105c65b1f0505ee1aa872712e5052e71b82a9041504be0a5812f1661052e0a5823904be002459c812f0fae2614466817a84830dbc3d98793100242320bdca9d16e62e844598b55134604b40bd42398296002409787d516721f5c4c29133119a26344a78bbf153a2e845c78bc5218a130c40184570b6e28f4378414b825e2cc409787d507ee1f543048a9d09822e82097c12f048a00242f58245001204bc1a08b87019a2ce43eb8985226626344a78987128a29ec4f589ef164e2cb45978ab9164a19f425289770986090411c873d0d7609cc44e882d0b1a052c2da4245825e091437085eb8dd60d065918b27165e2894599425595f22cb47d28ab8848b04bc5938af9165a1ee42f5420b954e082a0a7c7d50de104be54b90ab132223c44c288cd131a21043dd87d50c1204bc004814f14362a6c0a884c111660a8c15682a9052e2bbc378824504aa2f1c4238adc84ab09545b0828c848b0e0416d872b194e0ac4122816b02da4ac472981230066038436c42459db23bfc7728cf9042e0c2c12280f11126225c8bd88bf24c633941a0414f8dd604bc0a780090f662a5c8558985226623344c388d50f761c945c18cd721d619bc5a88b5316962a0433e84c302a2291a0a7cb87025f2a5c3ea83f7162e2a7c855898d10821eec59e814f0dc204bc12ac6811d461cc45688e6315a9053e54f87d50c121bc40668b010d5a0dec0a7909104a92cf63ea83f7162e2a7c855898d129e1eec59e86e104b6248c097c12f16152a7e3ea8609153e13045d14b3d8faa0fdc855898712b6251434f8b00962f2a5c37587d507ee2c048558985119a261c4ad88d50f762bd401490eb0cde3e9457d4b018faa182454c84c117392bd6592867d0cfe37422f5c7dd130e256c592867d1ba23e9411a84a30bd62ae250dcba3173e3a8c6728e4314362b5254dca9b153e3a8c6728e4314d6286e158833314352bce7458f0e95df109c20d8ac316ae3a8c5a94a9796321f543048a9700120fdc54284c116d12a5e5b48a8516361f5c4c6894f152e2dc45ba873516cd2a5e37587d7130a44cc466815116de2dc45b3867d0986291e73184570b6e28f6397842d0c5a4a0250dc25724bd13067c584c08d431a843eb47338e662bca4d3c4a30bd5179667285e51c8525ce17e83051112465a49ccf071619248e3408ce50e62390c15886b906660bec136919690cf1cc443380c0922b392c85f43618e4a0d82442c7cb205d210e2218f568f273b243c9434988560d223e7cd2d0c21037e2be80de84e3206c13847bd8642367a201c7cb08051e560828a1a8c6f2064823440988122cf208ac11523250536076814c8903076431b446d89de11b21fdc04307f50c5e0bc848084f70c5c13d400783b2001a18cc319134d146e28d8ae2876f26fc1db47719dfa3b6a39ac7bd195909a61348f548e6739c45b146d18fba1a864c3895b128a1a7e33e8f411c5a19fe25182350bd720d44428f74894b129433f869e8a372b442f68ad889af46340b5837324b1133e54285f316cd05ee598817b15390e3654085eb16950e263d183888013002412b838d089b3a0455340ad8e5a02b45234419850208ca1c6c00905b3095c740820b84ae412c1b8820a83df0c140f78302841720d471b81ef868a0b62004c6e10dca00241e980090402002410581ef04060a3601290ad09fd07be004820b160213fc09f84291ce61f3c834400984161f5420c87d106da0a1c1e883c5079207bc1468421226e40ec4b682090c1a28f4004428d88320db43e883d1050e0f141e481ef04160e341b683d10f660164146836d0fa20f4414383c91fae192426b8a3d1085106610587d50f92133c21083e30576106485485c1089a458482e8a9f123e00d40b3851b0c0e3ffc58b84c11745146e40d85c5040a3b32267c20b099e190428d864109fd146e1bd8bc089ff2dd45998bcb15c241e45ab44cf8da2146c267820b019a13fc368851b1ea61f5c4c38945046a1a841b78af51c5a2f2a350c25d046a082c06686d109fe146c3e487b307821a8228dc7c90faa183428d828c8da30a8c36884cf9316192440c87c90852133c1b78cdc899f262c32488190f921ecc1cc84cf0f2a3372368c7d5019a) (ReplayFast.packedGroup 6 0x140479786d0848b1eec3ec898711aa425a015c12f002204e40a08203004a1eec3ec898711aa1134291864703420ffc5618b5100562bea09cc245085604bc09c81410022091421585b70ee61eec3ec899111e2261c4628f0711aa191c0d083ff15f516de5b087bb0fb226444788987118a3c1c67045239cc218a43378b4c85d31bac17443b78132025418142e9825e00441018141048a0ba43dd87d9130e256c46a844d0c52205c2db8b4d15ae27f45d442e984060092122c141025e1eec3ec899111e2261c4628f070cfe277c584414182820d041224141825e09143dd87d9130e25141748b6e827326fc14a814102720edc2588e58852b09943968399052a1ea4291429584ca26fc1cc82950f522972122c273025e09142f28171004a179c3dd87d9130e256c37087928bcb09142f58b750bca1b622f5c12f02e2179e57f83670f761f644c288cd2336261c4628aff16de454c3188dec848b1bac12245b78f964222122c5b700221eec0978203004a1f644c3824516dd16de375812f0f76080c3ec898716de256c3ea897515e9113656c866f0d3d013e83087872039004609785e704e6013c0978bd300210a363d4837306e21aac25884b3007100460978011009e277c01287bb0fb22634420898711aa39b4146844d001216dc7518ada809f013c09785e7840616363ea8cde894b10ac5b042b787562ad2027c2730b1a013c00884a50bce009415b45e7961e17943708b0a894b013c2c6869b0f7600443ec899111e2261c46a88c5025e05c47838025051a12942f1c6e10b6d12963dd87d9131a210475184a48b1b1bac02744a595860e9c3dd87d9130e231489e804b06ce261446688d520f210bc1ff8e890752044410c8247113204ca027c12f009e1294101858b9606178c58344a582e212941018b3a80c70d54031404f825e080c0278b090022013c3dd87d9132223c44c388d5118a3c1c0129086809f00440978171009e1eec3ec898712b62bd401482b795f641e455a404f8f762c946e8804f0fb2261c4ad91670cfa261446688d5118a0d9c89e823b1496466c15b858b0b1a218221dce1b0f15035e06580d706c5021e33e808686931ea43cb4011802209ce101812e80232db4139812f00221eec3eb89870bce263442088d5118a05c45b3834917a62bfa1a4cded227a08d40258349004a17ac5a3889b233a10ec08681330c521c9e6f7886c86930d2471b8b75066629521a0cbd3025d09ce3dd8011025e09cc1a08b6e84e72dbc3dd87d7130e256c4628af504e5179e096813f14c22bfa226c7bb06831f5c4c3894505d104be1a088ad025d0d06226834114f5113609785f316460d063938341025e177c22685e70f0a26e444247858f761f644c388d50faa4a2c012866f1501179e2f3812e8e4f04bc2f885f30682177c2268cd50d3e1c9c50c88848e4f1c9c1a0812f0be2113466a869f17020e32393c341025e113466a85f3171600a45a446d1801216da34fc025169d12963dd87d9130e231489e83a7130a23341b3919b0c610d0634f84a50f660d0234fcd07025d129622684a50d3d18c602587d9130e256c33e916719b208ec4be810f090e18c46e0469f8d3e29e233fc7d9130e256c33f44a58da21ec4395842b025e11343dd87d9130e23144c888f104ea17c425246d1889a1eec3ec898712b61a7c584867f8cfa336433f90b48d3f1eec3ec899111e2261c4628f06894b3c1c583444d899e04ba11cc60d132905ee9878e41005d052e46f8e36825f05ec598812f0472002422686d10296097c3c2414b82f6052c097844d094a1a7a0a5c23904ae052a34fcab9165a2c543ee82b3130e256c7b488ee889b05ec368869f02f608e4214812f04ae1134391ce7b01661cb47b780ad0ca632ca368ce6d047112961bd8b2c847305ec11c84a50d3f1f744c888f109ff2f4459944a5847205ec3758254847310ac11c84a50f621cac13a44a582f609de3688b2c847305ec11c87dd130e10ac16d87d507ee129434d825b0e561b844b9860d06663e5c15582931ab63f3c0208217048e224c8bd82770ade1edc6a444a592b6251434f8b2c84732c640bdc4ff047205ec25287bb0fae26444788adf108e2f2a35dc02516a9129635d84ff04ae1292226c25708991aee27f82390f761f5c4c888f1130e231449c46a1a25e361a27fc23916e505ee736817a893f2b7c5e28b551ce24a7a0bdc17b0f7608e43eb899111e2261c46a88c5161a0d9c1c28b7315be38047388bbf0f621c8c66b8b5482f70d54785842b0f7608e43eb8987118a1f545868ded046a1b940bd4239825e08e435086bb093e0024393825f0f761f5c4c388d509fe1e163e5898b103219243bb80e31005127e11c86e1093e1aec3dd86a10fae261c46a8785025d20068e0898a8f0b13fc428898a89ff00942db84ff0f0a3634280912b1c8d127e35d82390faa0fdc215872b04b61b844b98333093d1aee3dd86a10fae261c11c812f0d76002412f87270f9620044c588190c920794401c4b71a022a9a400c95b004a1e4e5658b7516e20f945a347278faa1cac6fa825f08521ec43e582750c1a1c9c154928d04d20e54247907e8e4f097c71b40c18ada030235dc6bb0f761a843eb8987118a04bc3938fd70c922b2c5ba8a0b15fe1cbc1b383851b363ddc3408b708e4f1aec3dd86a10fae261c4ad8239004a))) (q (ReplayFast.packedGroup 6 0x50c09d8ed5106e39841c8880306721dcc43583590e5e11d241bd093036a28543d648039a2e050c09d8ed507220dbc7b680750f6600ac3ee898d10821dcc1ac871f0da611d4397875d0ffe1fdc3b581ad1512159c8ac4773852e1c2a393c587249d1c8e4438aea8e070ac40d0863c8d871a2411987268d271a4c82242819a2e0d6434782808d7f4a4c8cf871085030a0438544d789ae330a348c29b08750cfe19f80388d0b361429b459b96422a2c567880316f114660da859b0a32189a33fc5971cd5103e20787050fe90d065e6834116b111363d5844c88db168423645b79efa3cea283d10d1de9136612f811687db00dc01a849507da095c0bd87451c6d131e48f84bb8d2a0cfe19f818486c70c8c1b144a197164b445e1446796a22dbc7448b2c884309746e643ed8e3e0f9e26386850e210f8e4b68166879f207c3f342fb8dde183211cc36f1a160cfc11c427181c2033c1b142658f6622f212ac7cb0eba0fb211cc7a9030a342a112c1dd1ec1061628984c680eb0f8c03a40dd85f60c14390936c80eb01d406e82a51651037603a842107cd01d6138820907c60614210807504aa089413280dd0e5612ec4df8997165202e47aa848f0f4a32bc11c4255904a387a112c2bb00ea277c03a83e3030a108448f825720960d4401b80350b2e1e94233407585760f8c03a82690842097c2db407594ca0aec1f18185084201d41cb83950276050c12a80251daa08940c283e308420e5c09d8143094108960a184210f661f143d681bd044a0f3a12ac42107c601d41cb814302760e5434882bb030a1ecc25088210f8a38ac23f83c103ee08140e48255144e3fcc29944a18f661bc454a891e80eb08041b987a50f561a4415d83e3030a108448f84d9104211fc0fb82050cfe128403a8506894320843d487a50f5637a478a84030941119e23382af04721b2c37846658ada1992348c29f07c602e43d282bb1ecd141e84a85dc89b308e426c86f080eb141c03a467fa2e640c40b344d78ee63872260c6bf1b55124e3478cdb152a00e2223c8e715c50f9e619867e830b061488283e3030a10841cd8201186506160c28201041218120c2c18507ce22321c7cf29183633e20c2c69114ca0f8c10481850d5212c465b8f54830b08041f184210d22141c53286f1088e0aec48f8493092a124441b8257030a214424a8493006a00dc3d984750e461b0c1b7833e830b299434883e30402082478c86f1088e135c21085070576499c48f8493092a124441b828f0f6606141c786c308ea130406688610a521c0a430d09f1c422cd2428c4c1154120de05c87a508420e6c5538209037a072431388510e3e20da428c7b30846372c41bc4c119a120ce6a5903709de40b2348c69107c61ca4210825f25191a4640d86908e67057c0664691841208044b289f914ca1bc41f184470576033448f8ccf0de21a441f18421250a1ccc2a985570f461eac6ec8394900705441704785a452498c185903c8ee713e42778e0e8e6f22bc6c089c08da31b446934447850e111a399d2850a3e154c25041779f9e05dc76e446790421b9c2334727822e390478b47239c82131a381d0552692356a368cfc909de3f32342c32905a119fe882839a8c6334947d784ef1f4d17ae2258d828bcf179c69784ed1a55179e27884f91fc1178e2f18d308bcb34c47f184ef1fd9178e7ee84eb1fc516de39484b12519148e2a98d74888f10841b687d1078a111c1b687d12081127e01f803d0001119e381847e85d32464174928f1ab1118e10b926b11c111363d484a087534ab46c08e1884e709cc826434185662b8a174d2eb09ce354a15cd2e520c509de191876484e7356c275905484ab43642c281b91b7d09163e68f4c8283399c3ec41398f9a3cfa097d12b0c8e14440d9803880572a142f88b6c80230044598827300550456196880c805700ac0978bd300221f5474c802b002204bc3ee8987118a04e4012811515f2477458a4115802200ac0978139004a39ec30787dd130e2354462817115722c6457c8b150d0a08f41b491e705660ff40868114827339ec375842b016632dc3a8813904ce094c7de803882731bac59987dd132223c471b83330f022c8c2b68467163d00ae00887d51d3204bc008802b165a19f439b8112805700ac0088254822b04cc21987268057004413b8b2d15f239ec845842b166e1dcc11a8722802309cc00883410055004608a8011161a00ac34d8b7316aa1eec3ec8987118a37b44c888f111aa39c40a0411582720092015c2730f7600ac3ec899111e204e40088025022a118c5b14115827200440158025022a1eec3ec899111e2261c46a89450012127a08ac12f040604bc0b88011027200ac5868025074e1eec3ec899111e2261c46a87330f761f644c388d5130a23341b39153074e012c8cd8fa504762764563842f07fe42948388d490752451c18482b912be22ac33d811520f505063dd87d9132223c44c388d5074e0d9c8a9804b085e42945fc8460827300443dd812f085600ac3ec8987118a235409c80b303a206841ff8203085602cc0e88bb70c522d540da8bac827304b409f900880572dcc008c273002200ac09c82e9028200943dd87d9130e256c46a844d212e148c89585011e5e178a015c12f040604bc008814105d204e40158f73048a1eec3ec898712b6235422685232256) (q (ReplayFast.packedGroup 6 0x12c414b870b06b100ae73684290056417c378402b801239b40388075005610a420780db07d227942108371025e334206dc075005601c4736840f001217546684071805610a400487b30ee61b04668402b80560b643d980db06da10a492a83d30056417c1e8828f00e100b619c802c851b2d6459a8b7715c62f3c1a08f1c81b7036c09f828980ea002411c40db801239b40158075085239cc08980db073608d45ac875b16ed036e1518075001239b4015842907d210dc06d8cd10f660e643d587a506e60c641d78213020613fa089c25f0e520a341cc40db885227742148b61001200ac03a828907cd00ae21487b30ee600ac03a84290a0e095c4ef80ad016638dc1c68834805701d421487b30ee6141c45e80090e86036c0898143027600ac76a803719a214541a187fd0c4a070c2848f3884732ddc2e88aa0822710a44ee871f08521ecc3d587a50f520dcc11c8dcb015e145479d40db80ea10a43d987730e860fa478c86070a0e22f438f869b04be13643448737096212cc1548297055a342c1cc813b06b2085406d81130a2a0d0c3fe81bd0c49036e38f87f707da149406d443b8e4a205c3a48d63209210ea1f3c3e716ed1d6e5718bc3179e4a8c5e646958d2a0092391ca4f0ec91c1606592608e070a3c75246f5974a2f242618b928d871c5c388875f1a9d1ac66ed89b2881f206420746a18b321a8233bcfe71c35174659a8ba5110e2d621f3cb3517622e945e48bc316b20f9c6bd836b11b617421f3cb35179a2b8c3378b588513190c29c87ab0f4a0f9a08ac2890dea0452320c66919dd1726326845c89cb1cc4784426989ca09a22cdd0b922c2203228bc45d1fd113fe0b58f190c0e13fc18c8ed7037e374c2cd8ac90e462b0227fcaa31faa439c76b80e103ca1fca220c1e5101d10de5418ab314ee29fc545905b1561103e3bb898b0c92038c81043ed8f421fdc38843e790322cfc31143e38fee2014207439585a2436c07080e50ebe1974409433f8e0a13fa0f6cee311a207b44084269a3ae203a058d1f9101d002603a87b3001209e412b842700221c846fa82690eae1b9419f839513e202b413a84751a1602c403080799a42143c03c426987c609a40a743e3970e00221c6c345058e2d140a1835908ea144c1f68f74867f1d6c00443198cae39a217cc5170eba1c42134c00900ea09e400887211bea095c26c84b10966342c740904a80130024370800904be09a41e8929c84d3002403a801109b212c46e2825f0966342c21483990392002412f82f900ea00446e284d9096212cc685842907320d6410a813b04d20a5c36187d50f661c7413a8cf10dd6183415682a90d121afc34d80db0eba1ac4179d2850a69036e388851d01b60c641798fb31f0234943188d931f4d0c6681e8d4b205a20cc7e18df10631036e7118df31986387470793071bbd02e654480da801339b400440718f9a1cfc897901080573b5419f400987c60db401587b300e21f441438e3b00121a3c3d683d3202217243ab86da80e319dc1f1802b00e2106c2204071805601c400e8023123d01c61f3867700e20f8c1b6802b00ea02e411a838d086e28d472d8a2e886f1f541f1807106da00ac05c824d0f9a177c3d9891f1b5a126c676864919e10e363ea838d12f240ac21b8935254619021e2c7cd08b20a0c1e2467787c600ac33b8aa70f9a114c14788b68cef00ac3a143e787a60f8a089ced502261eb401b90ec82273b5401c8de507cd01c61f1836d00561ecc1e98d710172044c3e882871c7600241e2868f00e229ca089c3e306da00ac05c824d08520f4c3d981131a2e414c3e684411d52114c33b906a82271c0c1f1836d005602e411a80750e861f340898cc916de206456d87dd07562f02089c7930f1a044a3c9c7d7164a261c4a2929f17891d0e21487b30ee6131a381c3e30f9a0db401580b9049a35c40a1813b07a61ecc3818fb71e8a370c895412f93b604ba381c0b900ea1ecc3818ef51e4510462088dc88e4f19ec35c440b8f262dca1f1c3e300ea102a381c6431c9614e448f803700463d4231ec7c90eae1a3c67d8e2f0c7a3f5c32686db08ba22bc193871887c700ac03a80110faa0f8c263c42900ea141c263463d8d1e1d5c3e489b10ab61c4c2698ec08c530ffc38190a48b5f0ac431e44ffa41e2032233c71f0f921d5c36788af0b5d00ae73683d100ea00ac205c8191f3e0042015c07507a2004438f83e90faa219c4fc802b1b6233243a182b108cd00ae03a87d507a2004443383e909fe00ac82e908f229e1eec19c840b0e7610bc3318b4e89ff01d41e880110e3e1f5443389f90c522ccc3dd90ab130e26444788b571aca13fa314c0110fba261c4c888f1112e2d1c27f87bb16361b0473d44ff91aa1c7c5b684ff0c520dac5b585150e8634841588b71080219ec0d0872712f9225e3ee899111e2004444b84ff0f763a2421782b108161d0c7304897908e2b0a433c7b308361dcc1f147979a2e050c09d8ed507220dbc3d987c90eae0a0424d829714a51dce38f827487c7106c3d98e0306de106c68b87b31d363db43b98aa7123e09341f186771e32181c3cb48618d2a1f243ab849b051e294a3cbc5191cf61b4c23a87570ffe1e5c71047738ee63a2a428cef917691dce3d98d1708360dbc0a1813b1daa20dc73d87bb0ee6200e7a48bb88ee71ecc68b841b06de) (ReplayFast.packedGroup 6 0x316c0ed8cab0191047e1048201072e206c38f8077023e059c3e58839101e1cbc32887dd130e256c1cd8e4711dd059e0fb8205084a080450382091036047c34d816708f21f5430382df0fba261c4a2816f01ce00b40a7416f80ee1c7c072816f05aa08940df82a101ca143413c4225844a1c7c03b80e505aa05bc34d8f5f046609e4150c53309461a8c7a082351ba62b7a13cc1ab0b1e2042119c52f074908962af85611021059e3ea90d70b81047e10480770e3e1fbc102820103ee206c22f869b08de1ef44219161023e06f40df816704f215741d741678faa181c16f8e8d1f1237f47ff901d008a284208fc205108614ec10480770e3e45843de846f08961fbc2128201140e07dc40d845f0d363d7c1e287cb041609e4201887b0e5e15740b385dd0bb6177c3ee83d1131a210411281d1023e14ca112c0af0a5e08920b3c16702460e8a112c2350b4217743d387ab0b32165c01c822504660a6467982a107960f221e8c9611d3d08961e882251d850f460ea81d91e190f2e07a80f11ab10f268f78d351ff63ff41fd8ff88543350480d9019202a1db415043c580ee1c7c8b087d50d36181c16f84a6877319543b08f46875f44ac2e28f2b09161a821d2c2ad0e650e8e2e286a087372c341d08ade873310941008a07040a07dc39680b306a2108c18082c301ce143c7ba802f1d5611d473c43978faa4a2c7d2839594f217c4583413f8e3e3724388911d027d0e3628a81af0c490a061408c9886df0dbc4c04373844635a21b8c71f00ea2a4a1b7c2cf0ee1095641382551d750d6e40c835a86db1d247eb436188b20a0c8da8323055d0d6e31b87cd00ea202c8da864b08a10d6638d8e28867f1f343ab828702850cc657f8fa51595046e7a5811a86231d5c7eb42118422059a17cc35b06960aec07342df93da40ac7d2903485b310ac42242d78fd60fb214ac42705290b2e41283608347023c0d1428d9ce628e2145c1d9136d0a2618d854e850b1f348144229851e08a2064c0c90746218a140c4eb191d09e63e5865919ed099669087190fde0cfa12fc72f1731097653e8f9b0785095e22487cd0b8109363a4909a848310b444d42398a2a0d0c05282c70072368c313923b024e46aa117d03f208613bc6a842118b320842115c311079508463e586451b0d08361718e0e83e7287411541eb872a0b5a0e1cdc500e9061622c833082df155c2aa881082871a3c108413f8a1e039a09dcfbf1c5904be2448ceb1419044e2ad8f8d0eae056203ac75f0eba039a02cc22f1ad100b640d844b0ec500ae28a924f0c4a1e9c3fe8342801300241b78d1700561ecc016828b00b2095c3498359134501663d9802b00120dbc016828b1a2e01644d1828109a20d6401284190596171c5c440598012345c151891e805b00ac3e4800906de106c68b87b3005a13440a18e9b00b2423441b8da508aa0934349895280b31ecc004802b0f920dbc0168d1709a21eb409d80b90b3e37947ba807500120164012407580120dbc01587b30f2e218455340598f6600241b7802b0f92379401b8e9b0836345c40c8ce700ea218402c407580120dbc20d802b0f9220646738d171d362a9c3cb805983863a0a016caf3001300ac373802b005a0db43d9811307a201640048a43123d00b6089802d0ca2276c2ca807507d21884288891e80eb01d4089802d0baa262c40c863f03d6332a016c02d00123342089c02b0dce04bc1b68f6d022604bc1b6802b050e16ea097c11300ea04bc2148507123e0a24594813f006a180c0b7412f825e0f4c015812f0fa20db408982870a0504be0158819050a119c03a86e500120a3208dc8190eae4ae46de8e2f05861722089c07500120f441f48238805b39b4214800900ea1ecc13a87730e5a0a32015c0750f6600ac1f5802d137610a4283891f02260dbc33f83b90d29044e01583eb00ea00b44dd84290a0e247c0898279098e1b5c1b687c50dde1bb43d9888d019a0f14544849b051e0a941e485bf1c321d942ab82e8822700ac1f58075005a26ec2148507123e008c01a80370f8a1bbc37687b3111a2054066812f0bfe27e445e820d0cb64abc28b80d121b2498408985b6805b00ac1f5802d1e1e2a9c126836f0772106c68b87b31afa20543e186f7030a446c08d85b31dd2379445881c39736070c2994185805600b440a841b04c900b601583eb085200b41b687c707a635c436b813b0e0500b601583eb00ea223440a87c3005a04fc3208604822714bc174402d80ea00ac37787b30852205445e820d0c5a1bb481283eb111a177c06683a90f8639cc1cd8397123e08d43d586410226144422686270946068401686a31286252c8e2893b127a102c0c2866516660ffc5ab41858d3e2b64595866f176d00b65b78bbf17822ef456d802d16a1044e0f9820c81b712d47f24071973614d2015c02b083600243d980710e5a09d41208cd080e300ac038800901b600a45e140db80560dbc3d9841b0ee601c438f906d1a2e036c12e81130276289c76a84750a260be41f187ff035a17640558536822700ac3d9841b0ee601d41b78f6d00e2036c12e871f20da345c78181b11daa0e940c2847505f210343fb81ad0bb2142a06dc36f0836345c00487b313460b7c09d8ed5106e3342038c02b04be2a9c20d8b6100e23a0401240718056097c553841b1a2e044c1b784d90d12))))) (q (q (q (ReplayFast.packedGroup 6 0x2d941a88aa31f56002416c849d19e2183498780b30e561aa471b834505520a4c37087651d0a006a24ec35106b10b661a8872b006a008c258850b042603840a282d8893700bc0828585005d11ee16282cf00510e3e1c7812d23ce230c46291c511d218ac44d438f816610ac6b381d080c71bac031427380122c320b5c48508f628a40504151873a05c40a887e502d63e2c24d416b84e61844270922d006a05ac1c7449b8fca3c8224cc7b71c2e3822240c5e70bc911be0868619090111a67c78d4887d71ec440d83ea87b712cc08b8dc6878f0f6c1e3445b8d36033222ac23f12924772228c3a11eb111363188d2309f213b468f42678b8e18dc6d380e6803b0074382425384ce094c01c444b821626a2221c49f00f510de03680930a8a46a2213c30b121902be29a8531015e12d2211cb3712f5108601282d480b7016c02f801f08d23cec88e8e86883b00ac28a8f7507a1106e2168198883314f44c1440f89ce1a9a202c8f309f5089e50e8226860707940f38d6085870b0c18144039cea34fc0b98ef2879f34fc80584eb200d0d66551928485e717a456a427f902a1f0c13f851685a31e5475f427f81c619341f1427389c613840699378844b1f1c1e7404f9bee32e42778dfa808301043b787cd027e033403c827f0d5a099437286e70c163c6402783590aca35348d982732192333a027cc7b019a04fc3e6804f01ee0fec6b4902506823ffa027c04f04e6333c2a99284809f356c7e782250166458c02742259d1a00fc1ce8dfd044a3e5c8b18e790e5a124455182f284ff1f34302888d1e321bc440b840f0dea415212ec7cd04ba3582112c40501d6449a027c2af04e21c3a020c403044a1d2c3778287050609fc14c860b1e321f3440b840f20aa03343b38d5b044a0b447ff827309de458c02790611f2e0b74184852b008224bc6fe440fa55a360440542b985723572201c2871d9e1bc21fdc7ed03a207848d843ed8f9a112412e8e4487d71094426435186a22d0a1bbc7a306ed0fa64b586da84d700cc00f826a87cf00d4059875112d10f8e3918e1887ab0da41df43d3a55a46b427084990c410f463948689022e145436143cb885a1c521e4c595058f1ec434482c6878f109412b433f8d120292132c287067e1d5c70587eb0fde3d1c2af826484c312ec01c82610966045a1e2c72f075f1a241a143a599a60ce473043a3896212cc684439b8afa08821ccc41d1d510e5e2518f3882771cc409d43898c0a45321bcc6571c890dde3d387ab202101c6068871f015614540384373a2b2039a1b8c9510e4d099614387cd067e382c3ab8721115e0e24132436d8a263dd21acc37902320a6a1a6c23f1251050e25d814286930dd4150841d19ce114c7f442bd857a03020b7cf3902de3b4c88f42f1915e18ec29b42c78a2a372a15ec8e50e6904fe3e6813e85430dd4229906e85370a1c71d42798b061c94055849c844b1f341ba841f08a60f1a0f4c45b2091058e3e985fd02c642c466340db85560a9471b4031803a00c406d413f88a622da03cc03306ee09fc7524021804202cc03c80c900220d54434874a804301e401085810af615f40648011102e04fc20f8cbf057a1e7c17b413f80f200842be80c900220c9400482248043032409f87d5002201e40108e4d10460d641b6834d0c120f5209fc20300430084004839701921f540108079002218341504021804201e406480110faa07a466f402180f2032400882a10192004403c81f503fe04fc3728020827f1c7c3f681cd0a6a026c2878690804303240088079033606740c981ff03ea002438f8e73053609e4010801f015e178408985350a1e145407388d11d220d2409f42798192004403c829b08ea1a6c25a827885431c7c40b83590e9207a423a89410dca0aa414984e1003509e60648011223e08920f4c81706b21d240f48d630ced044e0578a6680f30a8405980790192004434d8113019a133c2f98a7b04f2335454042a180f2002408988e71f4a287a119c2c7106901e61508233016610ac00480790192004438f87d51d5e044c1fb8c7b204a07e486a8f3117123e541618300846703243ea800902260fdc1508c7b002201e4119871f0c7a0b7e20f82748543032400887d500f2044c11983110c1108ce34d86f08287145438f877a827b146425d4113840601e6004813d019208cc00887d50d363bd438f86f11a42143c28980791cf24a1498740798e3e3484289850f0f921d5c059842b1c6e02b41498f950286196c03c81131bd612d213cc869053e0bc209ec0c900221c7c3ea869b0ff208cc21586f10eae4ad4690869708ea0b0c287828d026e04f401c42338d3603243ea80110e3e089428a8d210de100ae38f841f0056375492b402b836a00aa112ce611f4a3382064c009019105be38f80e50a1e08c438f850f0aae14c20a7c655203d0326212869b10360324396885b1c7a33143cf81670732053a0b3c81b084a110c74d8ce71d66409c406414f884a206c3968cc51c7a3d9c08fc30106e638da064c4250402281c10281f710360324392835d0ea633142f5880c819310941008a07040a07dc40d811f22523314064807506e2210c40640c9884a0804503881b023e33147b387f504120e5c10281f70faa00942cd80c91e9e1a6c0a740c988be181c0b68c7b185e31b4630846f05460a5c1848c891896) (q (ReplayFast.packedGroup 6 0x3a3c5878b91032611948098b568227334c6708803166e38fc0b7410f825600640c2811300422ddc59a810f166a2ddc6688185001200ac4f98b1117aa04f60968ad3227a08d44628e3711d234a2089c12b177604ac00c8113027a2db2089c18506ea044c004817d05620b240bd82351c6e0dd47498e9b10063a7c6728bb51b9e1c3a0bdcb371d263382089c375196a1cb40bd817d05820b141cc8e9b06aa06c482481131c6d05f62158835082a08d40da8b3719c105ee65a80b31bce098c0be817b04a211ec41a417d8af6160422781ac827b04ac00c8185027a05f20d7c00915f505f64ff8cfd016610ac3a5800916ae2bf459b82351c6e0ccc0be8f95035e194c0e89051025a344a0beccfd1ede14348288d45005d04f60958019030a02cc215800902fa338459b8235027905f609580190f9a00240c2817d1fbe0c640a7822303fe08d472d8b131b1e108c2ef83950d9a162a0ffc14f06323f7c0ff4223966e08d40ffcf951c6d05f60958019030a1eac2ca81ff071e064c59b842d1e3208d40be924683ff1654059858b0fba261c4c8894511e23c040f7c6a3072e108a0c9c3690fba3bc4674418580362f0c5b781850942115c3ee418580362f0c664823500122c24250801b1aee33a4096836913e62d420b7ce8f025f198c3f1405f88562c440978b5900be04f641a813d056204b46b581d11aae23a202fc369016610ac11a824b04b247746d188c30632053c8e28f9506020ac420081a103a2017c09687cd071e10b432389d106ae0ccc18082231b463f6c31385111a1104f671b833306ad04be7498cd0821f2d6404f80c180122c4204fc42f071d00660958ae3159639841198ac30a361f744c388d5027a04ac730823315c62b2c00c8adb00122ad456183690a3633a411a86e115ba1f744c6894f130e256c46a89851d6a012c39487b10c1e1f343758ae1196e027c35584b30746369410a868d048e0ac444983fd080249c421991b6813f1edc73082331586183c33c8689124a2b7c0878ce51e5e1cc44e482b5025e1ada00ccae300122ad4730823315860da434d819315c2027c56e8d8f15be146c3ee8987131a263c4a28841127a3d0400c87eb15b203342b6876b0e5e3d1c31686648033002455a8ae300420e7459b8243047639841198ac306d2064c04f8add050e363c56f867d01820064251850d01361404570869b0a3603343ee898715b2256c4be856d0b221bf43dc87810e5e0ac456a8333030a194c28580e68033128c73085110a1a14041198ac306d22b8c307878f090e1f648a98ad9139a27244c3810f12b60064414882d22421bf42c9885510da22742f686a50b42029c099860309ba178c21f8dde818339841198ac306d2064c04f8add1b1e2b7c33e912b149a1f744c38985128a3d0425185370a622b5405587b9124a161c0a78584813f2b8459b823b048639841198ac306d238243db867b013e26344c29153124a128c2438841021e2b644e689c9224203040b78ade832700843e68e6104661c9419288a10eaa2b7c3728add00ca027c2c384a31fbe0c648248372827b2ae4314801082571bbc0c98fab15961b9c0958ab903de205409e41ef84662b0c21788d30c5104f67d5813d0dda2b6a09ecfab15be064c11986e715961bbc09587c3027a07bc28b41f586c61ac20f7c6ef03263eac56586e7025608cc5618ae100122ad455c87c303fe034425b823906d22b7496e82350d361cc421787af019a0f4c86c81f507ea1f9c0f7819b045d07be0048e15065e0abc0f7805706fe12d209ec0e30cae0f8a095cadd04662b0c0048ab506d22b841ef88150472223437686051d7a2b6c96e8235010a06ec2168459147233fc0d08f5e810b08cc09e851502de128c25a808506c21c7c057856702561cbc11842398d823dbc32883e2836706cc2ce924e846700ac01241efa0ca07bc82c41ff84fa04520fac3030425044e089817a83df139c82741bb87be1f1c40a880d0dce22346b08f6510fa09dc3288d7904b9064e7d58e6082fb0a4c71b41379c6e228c180412f812604ba06dcaaf1336197205fc1730979006e215872b0f6202fc34488bd01b605f4552801b0fee1c4a00dc0bf01b605f42528351026e2a8c375849b0e1a096c05f86eb094a0d4406d817d026e2a8c24d8e37022e1bb437082a90526434428e90df19e2006a0bec17d0d1229746e28253046600e20bec4b106d9036e25280bf06fa0a5406d83e705b1036e21580b303a2078414a80bf1b8a12943448a5d0f6222f41be83510dda08e479d848b037600cc09487ad1b0e1f343e487fb0fee0b5c61589d70a1e28e41fd870f0c0e3c641fb8a8e817f1cac24e81f503fe02fc52b80db04b610ac05981d10a6a20d471b8ba70a1a3b840f781b102f5036e24e817d032607fc059872b017e14d498784b1248a04dc129883514ae05ec15f81ab03ea38dc5d385590aba080c3768e7f093d02fe37684a701b602fa253c25b1d0102fe24e82030dd632dc05f81ff02e202cc39582db098e129c71b82930d0a0e8c5cb860319be2dea253c3510022127410186eb196e02fc0fa817101660b6c26388351c6e0c744b582930dc22f2477384a71abe12f46ff44a79aaa12f425344c7816610ac35482531f7a35ba05fc4b10d1602fa253cdf70d66375a24ec72b093a1ec42158274893f0aa4149801a893b) (ReplayFast.packedGroup 6 0xf4c75e860502e2044c46c88ed08c210b42188433136635840dd86570e3e12ec28a8075015e03a408081071a82405c80c8545133a4822089cb51199200b45b7801905b6255442083e5214e2efc2b38142819300640168b6f23ba23144748846810b1ebc40a88b1005a006411f929f129a232c8ee8b471f222d5a020c009160e2c240178ce10182205402f86ad00320b6c4f186ef07be08e45878041019a0f4c5818339057a130c5869017053e021202fc05f01921b9c06040c980122c2a02fc01900be08fc064885117921ebc40a810f06d247742e588c90946227c0898f1b1789044e45e8f39013a071c2d7891c821f006416d885104662d4a064c01905b6032408780250466114c3ab89b319a1043e3738b58819300641b48f1b0dce33446c78bcc80bf043c5e1402b80560324372801900be3e943758bbc819300ac00c82db019208cc192805f1f4a002401687b70fb2261c46288d5023e2dbc5a891dd02260f2c234411f8dd600aa064c01900be3e943758cc88057006402f8fa501921f643ee87b70b1a00ac0958cc880571f5401540c98032017c7d2802d05b6261c46288d5023e1bcc01281370c1e04ec0648b47056604ba09dc60f00320b6c37980250faa00b45ab836923ba479c15992bb07fa04b40d081d7021a10b47af864703522e44301888b239a15bc09d90b910fa3ee209dc7cd236a204c3f6865703a2340c5c683dd05063f3a09bc02d00320b6c6648803074a390c095c6e110a1047e4c888f1003200b408f8cd3108e200a08fc98711aa006402f8fa50f9a0b6c3078233025604bc1cf8b5717822f2c08f919d11361ca465b851503661b041e882c713620684216862507460cf432b924702d104be4c68841130e2354462802d168e2dd48f3919d1136075c08681a9111e49e421e831b061a1db2095c01905b608cc4c68841130e256c4628fa5005a0ac408f80c9168e2dbc8ee82dd0dc21db439783af0815047e5e0833f179503264c888f1108e006202fc00900320b6c670802f0466017c58683250d822c3c2c5839f0fb9017e3ea80090032338401780c9161e0e7c02f87dc8193002408f89871322256c064411f80121f643db86e516150326478802f2382006416d8ce104662bec159874f20e6097c585405f8056162a017caff005b04ac017801905b608cc02f83eb0012206c08f802d077204bc15d80c916a22cb45df87bb056639dc40d83b9005a23544ad86f90cae0602097c42506f208045038180825700bc00c82db0466017c21283eb1036047c095879d0f461eac2ca859d206604bc0648449112a39141ec832d1fd104be00c8b51177e2f041598ce5177904ae02f802f00323f7c3b780c916a22cb45a08bbf06d61f64159898711aa256c20081a10c4e140437e86811779047e40d871f0a2a08144cf9129217a1c4438b8acd1335044e00c87b70fb2261c4ad8e4900322efc72e8b0c80ef002457c405f80ee03041f8805f02260aec40e83e100ee00245868b0f15f20dac08f811300320acc1fe88d912aa01dc78886e71615047e4108425085a11fc3e18f66822701dc017801905b608cc0d7409980320b6c1198b5880ef0fac1c0842500ee2f0c04c83f1005e006416d823316a20f845df82b3084a1f0c08982410b81044e00c802f05b608cc5a8881d17820f8446c8955177e0acc788810f8dce2ef204cc097012a2df45034077884a00bc03b8caf00320b6c1198b5901323dfc5e64099821e01dc102802f084a32bc052809902ba0d0a052c15d01490266017809900ea195c1c6410f884a00bc03b8caf00320b6c1198b591efe06945e64077803208fc01782db00ee08cc38f8b59186e2f3203bc3e1003208fc03b805f021e38b44a688cb1bda1b9c597410f8dce2f1204fc01905b61aea03bc019047e4a7c4a1867b0e4a0b6c012802f084a0fc410280770f863af41e38de91662053c2c38e5680ef0fc400c823f253e250c8e2807716ae0da415982e507fa0ccc20d407787e2081400c823f253e25144b8894d1196250c49d8381005e109439883e51e5e1db42808333033208045038e01162a0e24222864e805f006416d800919c200bc38f87250e5201dc74f8e471006332411f809f19a21b9c09d8850813f3e9400c402f8012338400c802f19a2027c42886e11f4a332204fc00919c200bc66880191cba0fac664402f884a32ba00cc009005e027c6688019021e0d4466480b30e5a33846ce8b36813f044c08780190706047c44a809f08f204da08fc0190256043a089c10f0032047c089812b8e5a216c71e820503ee1e6c03a8342823f00640878351005e33440648cc88227043c396801910b6206c71e879d0f3e1e640a7831902ce0d1c08f410f805e0064571810f01920fac56d410f80320f5c00c809f884a00241008a0704ad017e75e876e805f1ebc00c8821005e0fc437384251cc2401411c888d04021812017c29d003100ae2ef86cd19e100660958019030a00bc6688b7700be2cd40048b11013e2d6401589f3027a2f3202fc12b005e00640048a4316ee3344059805e805f043c0958019030a02cc004802f0226395459b812f14a1044e72a8b37136900be0c280b3022600bc11a8b37136a04be3ee90b303dd00be0c28021022638dc199812f16ea25d43ee8781130e159c4a2930f005e128c28a8f4116e504be71b8333025e))) (q (ReplayFast.packedGroup 6 0x37e437989931f6a1c3484c403980aa02bc7e34007813201547e38171004a030402a8fc7010a026401c8edd00d2375c0778171004a314c0518d2702e6397c03080a51f8a032438781bd039619a43398f3d0fea3f440888541000e03ec7e58fb509221c1c18e82ef1b720b52064c209010a11f404c8edd18a600940b880551f8e00e40518d2702e6397c0528fc503b601a46eb80ef037a42ec79e811101923f442a0800701f63f2c7da8707063a0bbc21040c981de023401289631f9214fc07d8fb513363f4c18d91891e25029619084711a2a002438781bd083e3f0413a8033023a0e2c052841480733b740b8802518a6420400487cd12fe028c7e080391a4d03060bb80a31a4d02961778eca813301547e380af1a4e02642b386d1014902be0b880250145026604c8dd702e23d6c79e81e302d2042402a8fc70ef222bc7e880071f9502666eb80551f8e02bc72f856702e200940518d2702f23f3c2e186d1013102be02a8fc702e2002489a408580aa3f1c0b88025014601547e38d27010a02966eb8099807a4ca4425885713ed02162b38171004a028c3688c69055d01566eb80ef02e2009402a84e709ea3f2469382a524c20aac7bd80231f760b8c93784c910ba3f4c460830f266101566eb80551a4e01cc42588571e5901566eb80850046015404c8f7a813f0ec476e409981de05c41558fbb24de216442f91a7124249cc7e984c91f9214fc0e28a030ae63f3c2d0865f0c0902160b8802524c1017e2a185411fa6393c7e8405b82d63f2a020c009028900e60b98e5e805b048c2e183b0804b03fc07c8dd71a4e0094074802d138500be2d08a02805b00f47b84025820a3f340128fcf09f200e2012c02d020a034c01786c501fe0092017c02d01a6314c01780411f8e434424790770d5a130436485c31dba016c0818fba80b7033c06880cb00b6375c02e8e271a1236bc84c405b820a3f347e98769061e3f440ee80690a8603a40468ff7051224c47e287410de610240a68fb4808304147e684f5007303fc693402f820a3f3401680d312c616f47e384dd09ea008c8728d26805b041407f86d0805714747e540259a4e3f3436884f521a23f1a00cc019005e00943778009161d0096015839d005a00e400880c0803300bc015839d005a00e40088019010a2f2a00cc04100b600940178019007200ac1ce802d002219bc46b88c71c02017c5e0404180b600ac012836b005a00e400c80411e362dba042c6ef1799017e3778bc280b71bac017802b073a00b401c80110dda2f3a012c02f00320b6c01c802500560e74016801116ae2d6402d86e916a1016e015801905b600e4012802f16ae1c941ce802d00222d64666842915f60d9c78d809e805f006416d8039004a00bc0d78019005a0b6c01c8025005e00ac1ce801116b21bb4015836700320b6c01c8025005e027c78d8b50805f00ac1ce802d0072004400c836b005e016c0208b770566017c1fe842d13661cbc0428b6f11523802042c02d00560e7401c801100b601de3768b7680bf006401c805b00820acc016802b073a00445bb802f11ae236446389551c023c445b786df00bd016e0178019007200ac1ce802d00220ce421792271d3a0acc5df86ed179900be02d8009005d016e015803900320ce491382b304e500e602d86ed010a00e4360801905b608cc192802b19be02645e7807716b10266042805b0072006416d82330a2a3c5c15883af0e5e0c9401587bb1d121dfc5ab408580b600e400c82db0e3e08cc28a8f1705620ebc397802d064a0024360802b073a2d1c5ba802f0dda2ddc66f8edf130e263446a8841233a1dac0d085670c4a14d432b80ab0385016e01c8d8f0e3e00ac1ce802d0032016c042836b00ee017c5b7802100de2ddc017881513f1021601c8d8f00320b6c11983250e3e00ac1ce810f16a200845ac8815010a27e457d405b80320b6c01c8233064a1c7c015839d005a2d5c5ba8bc10c52008446b8bcf118e205470089f9161d00e638f802b073a00b400c8cd3007233f4217805b19920084668881513f2338474e86ef1005016e015802d19a600e467e842f00320b6c02d824d2136200c39783a50435016e01c8cfd005a334c01580190562026201cc02d00560e744418cd10042332402d80392135016e016801905b6107c015839d110633440108cc91d62200c1d287bb0e5e21aa01cc2cf223a3a843448dc50f62107c38f84750e22143c02d8e2706de00e474d92a90ff62a941468ed680b70f6c02d8a568133489c19c86eb100501de19c842f229618a2015c02b00ee0064057802b01322ccc19c8e7b005a032459a80110042145459689c10dc21cbc6cc80a48193032437380a4819300ac73d801905b608cc58a836900de1bb459640af805600b458c40a580562cba04cc02b0dd62cb401086ef1669017e0168b70808300b45b9402b8056010402f86ed0181017e02086ed0082017c3708bc880bf334404c801905b608cc0168b7700821bac5e78cb70672017c46c88ed08c210b40528d111799029637587290f9a10741e48515036602941d182b11362467492383cd03423e6c312405f99a202640168b770032255442083e51e6e0f145e640418032017c02080af19a22f0c22a8098815f1bbc3d7881511621ab4016801905b602145b78cc916a22f0411c8339019208d411e83df111a) (q (ReplayFast.packedGroup 6 0xf62808033005e3f440128d271f9e00ac01e8f3d002a4bfc30f81e7013619ac153910b00ea067c8608794807b03ac0158e5f062e03a401e8fc6806700ac72f8007004a314c0228497002a432486680c701be168476e80331e7a1f7c8a0829080674454347809b03c23a1c0198411059a3f52019c4970ab2441c94988af013600cc00f8129024e175c24992fe808b0114080cfc701df147400a40459f923f3c07d8edd0b4e00ac72f848309d203bc02280151fa2496c85b854d0eea3f4a07dcfcf000e00940c1926100ae45b47e34045808a073a077c9a12206266206fc1831f9e001c0128c532526498468280571ef6002437086e71f8e33c45468a79153213cc11f8fcd0a3e29ac21590d4818f314c012851d0a3e125c2ac9107252622bc04e8595018e362c06f85851f464352017cd2701d600ba06fcfcf1f8e037c37186dd19e212847188021172613dc0c18d26818f183c0158e5f000e173430f8edd1e7a075426540a39a4e0aac7dd402f9f9e3f2c0158e5f1a4e00fc003802f1f9a13e43308541018100be7e7802b1cbe349c01f80070a4214746eb80c71f8d0056077802b1cbe00bc0858edd002a00940c180a281df349c0158e5f1f9a03bc02280071bc500be7e680ef0056397c02280070d5e028200acfcd0056397c02280071f8e1e247968d2710b2469c438801509e63f3c0178132802b3f347e380070056005472f402f8056397c085810d1dba3cf40c589c51eb600bc7e440159e5a216443880ef1b82005434e40f98dca4a4a074c02b1cbe011406ac007015d033e2de8fd100a6032e471887881931b8c30140538056397c00385a10b86285c76e403d89224a4c029803d019e349a029d29309223f4406480cf00a5032645785a125261564248851d0a4a3f346eb80ef0a82032c76e80c9019f015c75b40cb811a00ac72f8007004a042c0ee8903060e2962029cd27115e16840158e5f007e001c79e851d0a4a3f340648dd701de3b7402980a0807b4a847e784f900790306777807c808326bc90c8418807b14747e6402b805607246eb40398dc2499a015c0c11a4e00f40208fc70032001c0de81f904123cf40158edd13a2168431f8039015e03267e68d2709f21b442e18fce8073080c07580670cbe001c33586710a3a3f447e78fcb00720a2c30c8fc9060e26f42a98b888057001c0ea80c90cd619c47e88fcf1b2a21e48bc92150c3200aa064c11103aa349c0758067011a001c7e680cb230e03240ab853f0a7a16847e488af1f95032e693803d01d645f2064c1d5000e461c938893f221e21bc1838439073a0fe422e8fc4818301047e38019004a080c05140499fa60c3c7dd4041808203ac8828d268083006401280411f9e06540038d270f1219c47e6404181823b7402480411a4d01260248007018f13dc05740c18182169c2d28fc91fa206f402484a3013a00646298f3d03aa0444050885524e206a430781cb0cd61dcc1c340c18092054c0039101052206f479e40af939603ac7b84053a01e0a42020c11900a605fc02040999dee2a4202fc5a10b4a13742af8fd080b73dec0038d270f0e249c7dd403989e2031c4e54007804a05c402f8d2700b63f3c0bb817903c6397c8b980070426453467840078012001c7e6805b00be349c0bb8fcf02f2397c0b881190396314c0de866b1fa219d479e80391bae00f40758fc11f8e05ac0db8fca80b7001c7e6867102e2314c04c81bd03963cf40578fc71e4e00e46eb805f1a4e00f407580071f9a009486c85851fa2154402d40af801219c42b290df05f61ca465783588133017c6938e5f02e63b740038fcd007205c40128c53010b280421286710c1a01a409081d080bf00e40038fcd02e20094629805f062619c4870801f0c1a01a633882fb06b243642c28d91084a20842a881d1116223447c9860480bf001c7e6817100be01a472f80251a0a3dec7e781751dba07e4930801f02d226ec33a80391bae314c1558fbb204a0b8c2234069800e3f340b891a280bf001c7e6817100be468c72f405f82e204b47e781751dba00940f192cd135a00e473981d104ae3bb201cc171007203dc6934039800e3f342908fcb0a5a00e40df8f3d0392397c086817118a605cc0bc8edd1f9e280404c80a5213e11dc7e88fc51f76151c30c830d01e220ba01cc1cd000e3f3462991a0800f00e47e4853f000e159c0b88025039206fc72f8f3d00be349c368817302f200fc76e8fcf03c601a41098099010a3f1c24181e3007e11b404a81710ede05b2052c5bf07da187204cc171004a078c10981d903ae3f447e284490c390216693808f18a614bc84f84771f8a3eec186935880d3001c0e48e5f00be349c32f803f0072159c3688a451f91017e21f800680ab01b401280a3054a3f1c7bd8483009a280c48088f922d620b4256823b026900e6003817101ee001c01c81c91cbd00e669380391f8e05c40b981791dba3f3c0f185c3005a0ec401a8c5302da0ddc27a84e119ea033201cc00702e2314c0e48e5f02e605e476e8fcf03c6170c016816d06ee43f4308400782e2314c02a8fc701323b7400380d501c600e4693817702e6397c030805f091e41dc284910709be16e434383b5154a3f0202fc0551f8e026401c8edd000e078479e81e51f8a079c7e8808501aa017c0718dd701de159c7e486d10b5635cc7e58491170a) (ReplayFast.packedGroup 6 0x17342af8e97033e2e9c3678098809b00e46938fcd01e600ac72f803f003e001c4b18fd122de014a00ac015008a3f3400f80391a4e18445c284f91f9e1b9c3014015808a013400a8dd6809b00ac32f802f1f96007c05d8fd30a92397c629852f0b6206fc3368f3d08de3f42022cc53004a007c2958dd70aa600bc7e580bb1fa615240158e5f0a52011476e87791fa231a402685850cbe435423780b6809b00e402d4045803e14ac6eb802f1f9602ec7e985490072349c02280c71fa1011601c8d2701d600ac72f803f000e07740658eb8807301147e7801f009a123c012805724c2060c76e805f0056397c085802f1f9600e47e6853d0126001c05d82a505563f4c7bd8fbb061e03d43b489030b9e07740ed8fb51fa23f142af8d1a809b00ac72f8fc7009a00bc7e5848500723f340228fcf09e612a447d8873000e2a340c18edd02163702022c039005e066c45380f70a6500e600f80390ce2066c17d90ce8073007c02290d300ae00e2022c02f003e154c62980450406433c392826f0a6d01167e7801f005e001c0129261003a34140118f551c0e29e437386e115422a647ba8fa5088d007e015802518a63f240228055003e03ec0c185a90109007e02a804503c63f240158e5f004a314c693803f003e13c477d8fcf030e19c48e181b9259a117c7e980510a56375c29480a1014a074484f88551fa23bb47e288dd073a24da028c0eb00a1007e0158e5f007e007c0178fcb1f92001c0b0405580aa00546eb81cd037e01147e486d101f620f487240559f9a015407980f50145015602280070056397c0178fcb003e3f24851890910a639446938183002a375c0df8f3d021a3f340498054806700ac72f8007007e03cc060401f8b4201140f1802f1f9600ac72f8007003e349c01f8059030e027c019816d1e7a01a433486711fa23f3436881d90c3203cc7ec4069804a0fb410940599f9e168402281e300b2080c0b6822512c901667e7888d19bd007e2d0804503c600940c18169003e4982022cfc91dba011402c85a10b4e3f3c0cd80f7005600946298dd700d2005202ccfc9005e3f2c76e805910f224445068045054a3dec04b86171e79025e036802f1f96024c0158e5f02161224025882d0056397c025916b10ae001c0df81311bae08dc0534059805e3f2c7e48edd09121514022802b1cbe042c0368093000e314c21a81910522284c1ce8fd11e7a3f141528f7b0096016428289131062085410c8fb505fe4aa4193840d254e11c42358473100e037417a85b080b3009404b8a2b005e314c3798ef705fe4aa42068473100e0162022cedd1f9200bc7e5802b1cbe001c693803f016a011405790a2808b02d4022802b1cbe349c01f8edd021600bc7e58fc9091215140368093000e1b442788fcf03723f4c0638fd103ba06444ab88791102085448889090a0a13543798ef70e7a240c07880eb1f76375c1768eca818f001c62990b70a563c9c0248dd701d6384c05bc1c11e7902d60228d271dba00bc7e58fc90a8a16842d585a71fa23f3c05a86d1098642dc43b87670c1e06e40248a0d1fa64cf448b40b58cd2079c0158e5f007e00bc7e58fc90912151400380b51f9a03cc03e884910a623fc47989212402283428280b70ae902d67e4802f1f96001c43b860f0a5628346eb89132396272a022c02b1cbe349c01f8edd021600bc7e58fc90a8a001c7e38efb008a02d47e885a10b4e3f3c33480c71f9a21dc3078a0d1226472c04040c783ce00bc7e58545000e26bc079884910a63eb44798921269613ec8c580b78e62183c7c38fd2816b01347f880af920a24248808853016e3ae204dc4f7151901263c38775009101462958dd6807b16f4301402f815e375c2908fcd018e00bc4578fc8805f001c01e8fc700a2349c4d788531242212447f91cb01e6019c063802f004a02d40678edd030e00cc0f1816d1e7a023c04d81d903ae3f447e284590355026e29f803d1f8e026c01291a9060e039c2ae8fd30e72103a067c53f005e031c04f8007007a3f1c0288d27135e21248c391cb01e6019c01281911fa219a415381ab1e7a0c1c04781d52351027e0158e5f0212042c04f4051815e375c017802500a2438a063c03d1f8e00bc00380cf109226bc693819b018d033e2d0803d1f8e00bc47f918714063f242de80531fa1031e05780f71bad02be01780af002a066c2a8867105f64a12057cd2701d600ac72f803d1f8e013400380c71df602ba063c0c70056397c01e8fc7009a033c01740c7813a00f4017802b004a314c00a8069018e22bc77d40c798a60094015802f007a027472f801500d2349c7e3804d01a901a633890e10336007c034860a808b06442d5888112123fc201ec52501de375a019c121076100be0178dd70066031c01e8f3d008a3f440ec802b1cbe04340178dd71f9e001c0268dc110da21d493888fd125a06a40d3860f07f244542908fcd09e619842fa84af0bf2168401082652359031e0178dd7008a3f447e7802b1cbe3f242d185210a4a3f347e38a0311ee4272022c02f1bae149c62985b10cda006201ec02f037e375a019c5251f8d00be7e7802b1cbe00cc69380eb005e3cf418b8100805f00cc69380071f9e00f47e484f11396213c495884b11f2212447f8501005e3f440158e5f0c3e005428e88771f8e1684241925b0d6a17dc256854d0931)))) (q (q (ReplayFast.packedGroup 6 0xb8c16e80dd0ad6006440c801516d63a845a384010c2a068c341907a81bb1a2438f86bf0ed61cbc4e0909b0a4a14744448ddd0d66383206ac6e716ee1b840108b6e81a71cbc81c8b7280c7006403186eb01a61bbc5bb40d380120cc45b740418b420102045cabb1cae2ada040c7dd0102006406a816301a610ac3ee85df0115034e3ee85df0032034c4e7888481a7262c21687d901a63d4c02687dd0bbe221451f8bdb1415035600c87d90f6e1f742ef8a351109034e00c87dd0bbe02043248906819f37b458a40cb85b61f343448dc50f62093c151828f027e25fc13040c980323f5c397898b085a03245bb8a43110a177c0658749128d032e5bb800916220b6c0658bc30dd6251a065cbcd0cfa0dec5ac834107a90326521801904aa0024588801904922cd41b38fd70e5e262c2168ca116b2206c16d8a43179a0d041df86811792171475d406b8f361ec4510400f801e01aa063c00f02b5005e00780168183003c98440bd801e3fda05bc00f141d02d600791a88163003c89f4091812231ea057c64b01b5028637780a0814f199c00c40a58fca0ba2051c7c30f5e26ec4c585fb0c923f5c1d98045121d02865d780a31f56002458280a115ad028e0268b6a81430ce41d0845111d236ea049c41f1a7502460058c14811f1b14378408da0ea0e4458e408b8012281c442400f801e02344c387d90f6e28cc370808b001e02344c387d90f7200240488a491f4a279a045c9cd001e02344c3808f0fb21edc519808b05420994048c00f011a261c3ec87b71466022c1888018811f02344c3800f1a1e27ba046c08f01160234048800901460b24059830105523782047c093116a0234048808f1459024e4e688b50142023404891f50dd628ea047c9cd123a023a045c093146e459c4ae89890115024e05280a71466022c4c3895b116a003c050808d0122024c8fa8ce500362762049c6eb0126024453186810df902960538a330116261c4ad88d50012003c050845f0022024c0488a5b014a3394340845314be1c5437f40a78116261c46a800f0142117c00880090dc2296c052845312b61bec3978e2f0031022e00c800f0fba02042ef808b110902964d589e8814723544fd899d13c102860268a08811f00244f0400f948200643d7881f204a00244f080a1103e1ebc047800f077a28b2050c41f011f023c04889cd13f608b411f86ed1459027e0048afe813718346788c7a81331c948ef4097896a0174719406b80d6481a042c9f51afd02063ea896500fb080c00c407b9032193422040758ea6039c40683210f1501c64c586491fae1ffc6868ced0bb636dc10840699f52350a02fcdf101ea03b4660405b8f76242a02cd05714d5015e39082c280071d640014055842e1e12029c8150f860d22027c075213500ee85080bd1e6d00968008a231eb9005648a8e4b00a61f3401280530406005409c82450aba3dac304401580a604e431b8e4b002a01c403a40159c961b1c02982450c021f3400a86711ada04e432188191b6a1bbc3b285390aba189431081c1037e1eac01d87bd07be08a4752403b8c8604e43e680150eca157431b8e4b0d8e0914300853902d214ec1d487e51172190c31087ab0f5e177c32f860f16c214cc06688a707820ae4027803b0142215447989330c7207741f98a0d1e09014e02980551e7e1e8c3cc862303820baa02ac0531c962bb2029c05300aa190c6b086f080ab081c0f282091c96190c02a8013065e15744d2845c80ab190c70c86f100a70824321881900a6189431081e10f46203c25b8407245d014e02988191e7e1e8c31181c1245d014e725855d171200543d1862303822d82028c0d301a22e22026c2090031012633590c2806b049401a84c90ba501162ed91510d8a1f82020c4c302a100e62be80188067394c058402f8eaa205c392878b03d246d2016c7b702821ae2015c8b3119e19ba012c0151711007e25b8459101d00563218f3f065e18ca003c0391a4e007c0178fcb012600ac72f8007004a00547e3802d0b4200cc7e88547008213dc27a8fcf1f9a170c2a986711dba161408581dd00921e1c48180f11f7500ce01680151f8e00e4693801f0056001c2e685bd033e026c7e7402d808200cc7e6801f005a138c00a8fc70072349c01284f71f9e19c40648584808300ac72f80391a4e00fc0038081005e3f2c00a8fc7090a00ac72f80391a4e00fc96d884a806700bc7e580151f8e121401c8d27000e03cc27a845b095500b600a8fc70072349c00f802f1f96001c2a9855f1f9a3f4427a89af00822e14424862f0809005601c8d27003e123c00a85a109fa13747e6853b0abe3f440168fcf09f21984019402d803e123c00a85a109ba3a9c3088c53013e011401681871f160ddc87e4045803e157c7e880391a4e168427e8fcd01e63f4c29d86ad0056397c01f802f1f96024c0038edd03ba01340228fbb061e4822026c0391a4e03cc7e9802f1f96024c7da8ef7062a3fdc4988746808b007c2af8fd11dba077401c8d2701e63f4c07180e500ce00bc7e580930056397c00380451092472c8c3927126f6112c7e2839d08e2056422e834f1e79011601c8d2701e600ac72f803f000e01ea00ac0150072349c0228fcd01e600bc7e5801f01763f4c2a4848f0056397c01f8007004a01347e784f900fa214c49092730ae63eec3308fd103ce) (q (ReplayFast.packedGroup 6 0x36407184db01020aa402b407780760be402d8021055601dc01d809b02e20fbc1078d91012e31e204dc03b03fa1ebc154809a8133002c607407786ba00ee02d86e500b61fa401d80d704e20a4c03b81070102376c3b14097853e1ab45f38007188203cc277920d18ea2124362917b245231fa03bc05b00420aac14982a900761ab42d08c7917ce001c07984ef09f21ef463a8c7b18e21b142e18c7f184a150c13d403b80761fa402d8077091a07942e28f9480770d141a9805b0fd21314105829f007501de04b816500b61e7c03b40978f321e7c04b8321063e478a04bc05b0f3e1fc43d98103050e05540108097140e039c26d82a90556015a04bc7b10fde00c4040c79b0f32009c1f4407785520a6a02dc05b00cb1ec43d786f080b70aac15487ef17ce1e1c63c802109ea13bc6398c752526479429a404b8096008202bcbe700a331e4025c4ef18e900ee3f887ef076e035a010c0cd0dda2e4c008c019002201dc40c802110ca1f54004842b0076014413386f08077080c5034011809a2064010886500ee1f54008811b0de10086010898b085a015c0088311009a037478f9022804301940258077009a00247a98057002203745ab802116662b8402d88d711d639c401d404b80ca0204010869b00ae013406e800900221bcc03b881900361f6401d83ab00962ae2040c0570f721eec593406580ae0044032802180ae01dc40c804d0036002406e80810f72008456d92991781008602b802081032b545818fa5173901963d8871d05bd015e00d8065083e20641ba8ce7082e114c02b8b8880cb01dc00a80970132032c0678ae1175e02044c388d516ae2f2c1b492bb0c2a1b840328bc6819f020400a804d01a62b5c0268081012e026406580cf01a60da456f80d50dc22b7206ac081130e256c03286131e5d034e40c801b0756000a067c81900362b0c1d58b468197025c6e280de813f2e6c5c4855d0b6214d204bc08100ee2064026801b0132025c0018bc107562b6a04cc08100ee20640268009161e006c00482b70005025e0268081130e26444788985002a0e84561800315ae025c56f867d10022b546c487b920f5025e4e780de80ef006c03b91f10022358c03740779c9a1d5431b801b23e238d407387550c6e005421d827880df1c7c40c87490afa026403d835f00e9004602680108037006400a80090f861f343e487cb0f6a01bc3758077179239bc5888ba5166a2f3c1b3801b179a1a044be89510e6a2e4a00dc01900de1bac3e18077179e006c57187cd166a1e843cc871d20ce000c16f833916b2489c21782b108c2372436a88ec80771f644c3898d116a2314420803a80ef002400d804d003201bc37587cd01ba004440c87cb0f6a1e643ec8987131a22d446288410da601dc01dc03b23ba033a03bc7d9132223c44c388d50de61a6c03b8b3315c239c45ab40778fb226444788b7f00971f644c288cd130e23149598ab512de2b0c89e8e8920e2012c115403b956a00ec587401b803601be00c88190f3240943e187c900de2f2400c801517621f3459a87cb174a00245888bc30cf634644618e1080df1f3400c87cb004201bc101902a80df00643e6804d00421e64008877300122c2459680dd0f6a1f6c6d4898713222354478806f083e2d42037c42f1ce20e3c56d406383e6045202bc80f0ac62032029ce79012d00be40d880d05963b32016c7870eea00ba001c0090006014c5b7400395fe00640318b7500ee027c5bb8081131a21044c388c500de000c251814b019608d48ee8b46800701bc059842b00ee027c5bb8081130e25140168b7114161a8c7a0823516e6015c0018b888197018c5ba8077013e2ddc040898d1082261c4a2806f005a2dc4987814b0ace08d43b58e2d01a5027e01686e716e101be0168b710dce014c5b78acb16ee3e9404f40538db200b60318b7500de2b2c016872f00a62dbc3988b7321361a2438e80770f9a1ec450580cb022e0ebc1d187ad003220647eb906d143a07aa016c0d516ee1edc03b80d516ee282c016868101c9035602986ed16dd00b603b806316ea282c016886b04da01bc56580d505ba3394072cb730032037e103835a81ab01dc0408987118a002457f87cd23ba0e145a3801906ca114c45d9247050901be029801b16dd014e03b839d00c62dd433d800915fe014c5bb80811cb63e944c6884100de00b43b6876b01ea109c185917e80df002457f806316ea01dc0298b771f4a2b2c04089850f6e19ec397873116e60a845a3907b003200547eb8da080a7002457f807700c62dd4029872f0e6226cc5b98453168e0da40378acb23a20062029c00915fe018c356807701be014c2298acb01aa01bc1d0826d0f220dc206fc00915fe2d1c1b4806f1f562b2a06ac81500ee1f346b0807707be3d0c1e18a7d03e216fc43f801880ef2c6403b8b6f01ba2ddc00c881f0f5e0ef45a3836b01aa2dc40048fab15fe01bc565407780ee03760108b6f0036027c00887d500422dbc0318b1916ce2dd406a8b71074e08d408b84a315961efc3ec8987118a44f43448985226622d406e873b10d615ac39787390032426c1a18fd705622dac5b484131b420b9c26181490ad216d431a8d9681bb00440108b6f00c62c645b38b7501aa2dc41d38235022e2b2c11b87bf0fb2261c462913d00960d9c4c6884111aa261450283350676) (ReplayFast.packedGroup 6 0x2fac2738b82801f00fc00b8bf300c22f740c68bf117ea150402a80010ece1ec43d7860d1056197c8eb857712b22fa448d8be103be003a00bc07300c200fc000800d0fd21fbc3c587670f621e643d7879d00ce17bc03f803b008e2e0c27784f5010620ac05d85d300a2326c633860d23ae150432f8c83002e15da023cca30b86325c5c18ca50a9631e40068c6b0bde1ec42758c8d105625648eb927f18b2321c1ce80b7239a109c023403b801a00043f487ef0f160184039807f007e021465185c3031a00ea042c0011706003400087e90fde1e2c030807300fe00fc3cc879d09ea020c05d85d3031a0142041cc8f0b86019203fcc2d043a008405d84f5184d005e48d830d002d01ce030803f000200343f487ef0f161ebc062807317ba2fcc0c3860880e700843d7883b0c12061c61684ef1851018601f8001001a1fa43f7878b0f5e008403080c500fe0144039883a80ff018401f87af17e62f9c039c19d0c1101966458c8d09de2faa030c7ef001a00043728147043a4a4c3f4878b017614c202bc30b01aa2f8202ac00d0bde03d45f2403f8bbe00fa023c2a3189100fe6db8018800b00445e74001804200fc02a8005001a1ec43cc87af00022fc45f080f50616011c5f58057055e2f7c37882170d5a2384231889d114a47348b28bd9122224248f2852517da01ac5f7853f09da122421b8a0d09aa2fcc31a85a117ea1824404818d17d2031c5ee40578002317a023c00118be00140008bf109ce2fb43d887af0de21b145fb85430d5a13cc5f9803f01ea01545f0800d055e2f7c02b80c117ba07745fa866921e5000601f8055000a00343d887af0bde000462c8047191a087c2758ca3192e1bc43568c790546015c6248c2d181a118c8bd8c09109248340b981c91839011e0028001008e325c2788ca300c20a8c63c40618f621ebc00286f10d5a011c64b805518b200342f7803f1892303423188a522f6302448488490a4a483464e81710912151430485a109a9011e3d8800500aa316401f87ef091e479473c8e85181231243568462800300fc02a84f509de000462a8c5723ca31a405d8bff1876317418780c2800313bc27a8001054631cc6348c74800300fc18584f909ea0154002800d0f621ebc15786f10002011c6218c4b091e479405d896300ae14245fe8c4f189a3084607854303ba365a000c6ad061613bc27c84f5001a17bc3d78c0d113a47348bd916510ae212490681710002399464786c50c12015c64985bd184e150c05e8c90800305c43d887af0f6620ac2b2926f000230646038c9902e614943048c29192a16fc8eb853d193602dc641400182e21ecc3d885650fde479417880011816170c0b98bfa807f0154002800d0f621ebc6358be518a217bc01f884922f6008427a84ef18ca319c63480bb0de230fc63791ec807f00343d880611e66270c03f8083187e300401f81711826318c059808c80c300340398c650f621fbc27c84ef18da319c24791e50a120bc460984430b8605cc611405b852e31e202ac06501aa001436582970075011e6188c4880770144010400b8e1a12fa002c047007600343d887af0042033c37886ad00162f945f98bdf00aa2fac2748bed0aa61b143658bf717c23034231889d17b2244407e852117de001468d8be280ab2f7c5f9800d17ca1ec43f887af0fde14ac018830517b20064171926f0af215fc223885903f647340738c0d06562f82005c7b10f5e00ec06786f10d5a008404d85530016312c27b8c4320ee4b3c2d080610131002e3d887af0076033c00686f10d5a026c36586c50aa6011c02a805b20ee4b3c8f285a100c2002c0428c1280b7008402380cf0f621ebc01d86f10d5a026c36286cb00aa13dc00c808f18aa016c606809522f6212493e8011015217a45d240558aa6019c0068c6d1952316c078830f00aa118c44e91cd1816244407e852123ca327c64780050a92318405a81d3155d026e010800d0136032c06640cf8f5e033a023c7af008e033e33880cf030e183206ac29717cd034e3d7867121e1033e3d78105216e19c42c286030aa6087202bc7af031a4d9a023c05700ca1ab401d800d0042026c0238bf3019b31b464c84eb191e14ac6058c7b08c60a5c62d4047804200ec00680cb17ca2fa45f6830d00da13a45f5851d0a562fbc5ec8545008e03b417190e903be42dc5fa40cb804200343f887af0fde13dc2788c8b18ce14ac1828c0705c612f40b8844681372f7c62284f11895023e0068be509ee3192042cc1108c6000202dcc5508c6301202bc0650f321fa4362880c80770a8c01d8c7317ce31a402b802118ea13c40dc8c7a80772f9c01d87af00ae008427b8c7b00b619c4301405b8f321fa42de880a80af1ec43cd87990f5e376201dc02717ce31d42758020804f1ec43d7808e801b016c013803b0fde0bc48f288af1eea009c01d87ef115e0bc48f2800d0a61009e1548c75055200842778c79010a1e1c61e8057004d025e639852b1805015e0428056801b003401d8787018a148c10481070f321fa46ed880c801b02143d887f10f5e0aa43c386f1187a003483e8744810b1ec43f78030810331f42d58c2480ef0044550405b8552020202bc7990fd2038c042403b80761e643cf805700b601dc965408185562f9a03bc4710075016e02b828700b5015e14982ab00760d2c02d802100ee))) (q (ReplayFast.packedGroup 6 0x7407b8a4f1712009e78a8532801719c4003c007112200f4019888d20ae00dc01a80210dde1b9c1ef82a90016009c01f804101fa010a01fcaf7157e2ba401f8a74806f224402280359fae192444687c3103e028c4878037006a09a2022c03d008a002c82b804d0ece15fc0fa8021112222347cc86e70086016402389c713aa00fc4e94047912201343e182d0808700f403480330f8601040218095001e38e2022c00b004d010e0218045008e0b747ce84f11f41011e80184f1079d011602184f709d60f3c16e8fa68087011402182dd1a7e13a469c40459a3a0b7469b404180d201040228d1d05c632ea022c04305c6330c2748cbc8087347c2748d248083010427b84eb041a3e9a020cec709e23e741718e04807b0ab4446403385462232013c15f0041003e00a864d015d002e37383a8800f22341ef83f5103e013444686e70f9e1f0c013804900e2005418184b70c96081c06d91f900420ab415182a9094638dc003800f248a002c11081cb01ce1bcc1838033089a3ab4179883309ae100c02f8d46800f2234026800905460aa471b881f0dce1f3c3e18027009201c400a8303096e192c10380db23f20ab4010844d052e120437786ed0946001c38f852f04fe0c1c0198ead008a00f42f48003173e2b1455b8abb15ce0da469e87bf0c2a021a01ec83309ae118c25c926b011219ec97d8427128601048e2893b01162b1457383ff0c363cba019c88d009a002415182ad0042113414b848105521b9c37786ed002a001c53c8a8100860da401e8cb105c208fc27c8df10b5a2a1c6d98aac804f207c04985710f86207c5d580330126081c181888d009a0ab415182a90dce1bbc37680150c96036c7d58047004e008c5438aa9155a29bc2728aaa808f008444680270a5e3ab4022caf115ca00fc55e4043804220cc26b82e300b100fe2f48040807b29b45378a7114d216243e08f628077005400340018002018a01cc001013d00de000804480630004113402f800202e2016c0010999009e00083bc80470004369401780020baa007c00104e900360009024801700042d840078016001c0508ba880171bb4003c01117610006005800d000e1ebc3be8001000e177c2d0818f0121003600385df00021ebc4b285a1220a0242003c00f004e008c003800d0fd21fbc00b80a70f15005e00380010f321ebc00b402780461fbc01889632542199c2984023800e4b5a00bc29900d5003e00082ad18f5001e003800b855a0002003c0190042001c63c800b00021ec43d786f10d8a31d427684e7001e31ea003c0010016003463187b10f5e008415280270de2310463a82990d5a001c2318c0d1806025c45280f70a42120c274890918ee31ec2a286670316020426a400b8afa0004005801718ea132401190e4802f0004005802118f2139c007c8a718e5002e63c8c7b001e002c63a400f817631cc2798020801713b45c14001802e00640058021001e13c427c80010afa325a00bc00b0042003c00c80010afa00343f487ef0f1602ec10f400f800200e40058021000200343f487ef0f162fc427684f317da02ec5f5400b802e2f9c00b8bf300762fb4010800b17d6139c0698bf08017005c5f9800f0f6220ac0058bdd2426480a005c7b1002e2fcc01d8bed00da00345f280010fd21fbc005852b00ba14943c58bf1096a015462f805717be2fbc29e800d17ca003c0008767005a00bc5f18393101223040638be8805f00dc00083290e920b4a016c00f00021d9c00687f10fde0b6c05682fd0162074c4cd400b802e00345f280010ece2f640058bf7061e022462f8bde80172f643d8800d17ca00043b387f10fde1dd429a84911cf2014c5ef808906160c245f0800b17c5005e007800d0f6200b4017803b18da323c8f2848f0ef2302c2848e79185e307c00b8c4a8077003c000800d0fd21fbc2de80310cce03143c5402f805a0084007800d0f5e13d4017803b18da16f43338602807700b400080f9001e00b401084f5005e00042be80310eea32a464f8549090a128c3f7853701e200ec2e68c2f061e010c63d82a3052e312c62d8217032e06fc61c403b8002003c37292ac80631ebc01e402f801e000400687e90fde1e2c9ae8ca2805b0084016803b005e13d42758c9701a631d2017c0210076003c000800d0f5e01946328c8b0cce03c43ba86030c1a324c2d085bf02e20c3c2a68c271c2630d40068c6500021dd4649830f0ece00bc6218089006100be61380010eea05c42c0800f0aaa00bc018c1bf180900be0068c6519260c3c3d8879f0fe21fa43f787b3013a12f43a6853705b6076c30f826b19020bdc0f6402d801e00343d887af0f6600b464c8c67005e199c295860d180e05c425e82db05c61e0c622402f805e325c879804a805f19a4007402d8f621fbc0188021001e13bc01686690f621fbc018802109de00b400787af0c0618342df802f185a0084277800d00021fa43f7878b001e00342f7817100b631642d68809190d00be29580010b02003c2aa87af0f621fbc018882b004213bc016860d0c061e7c3f887e90eea0eb462382f7031228c2016cca300021dd46548581001e15543cc879f0fe21fa43d78011005e00b440682f709a61b9462d86b3179100ee19b8280801f000401c800e802f0b8c05f400f802e2f9c00b807300c22f7401f8bf30b862fb45f88001001e) (q (ReplayFast.packedGroup 4 0x2064006800b002600742d0802f006e006c0018011006a005c0198467000d000e40c800d0006002c016801b0e520014405801f00f600e2002c819001a002c01685a100ee19343048f2501a2193400e8015000a0ce4009802d1032006c007804f000e00c40158ff500420c8c41f400b8046002a01bc5a112c900d61b4834c804b00d400e400f8c92003a00fc0e1003d005e11f91dd1192230c4aa91c506d2009200ac019002e15f47268725006e005440b801b23e201ec1cd80ab00e900de3a4871b102e15f401b87a10e22259c287843b0c9a079440840379ac647c4037401180222f0a01ac011019100ce0088bc8806300441a0402f802235ea016c011148500a60088ba4804f0044588402180222cd200ec01115c5004e0088b58801700440148ea11785001e0088bcc8003001c33486ed002a001c3f2881f0f8600b42fd86e700021bbc70c80c50c0218cc005802120ae00243de802f014a03dc07f801d004e004a017c8a7055e00c48b1402d87be386401786bd0f52001c2fd87c3018a002c01086010dda01e40198299014a125434c87010e1200b2019c02f0f52001c2fd86010e7e20ac019402f800e17ec3e186330c02415c00a800900660f7c37786ed00f220ac8b1802f0776229c3de82ae8067001c300800b004217ec70c80c5014a) (ReplayFast.packedGroup 0 0xc80010012009c03e80191032000c00680250051000e00c82090076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43306 : (runProg 6 (evenMask 217) (s43306,get4 s43306 0) p43306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43306 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3247 127),Z7654,(R u1 Z4 1)⟩,⟨(R u80 (R u78 Z796 78) 80),Z4399,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6058,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2287,Z7002,Z2287,Z2287⟩⟩,⟨⟨(R Z165 u20 20),Z3430,Z7800,(R Z165 u20 20)⟩,⟨(R u84 Z947 84),(R (R Z4816 u42 42) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1659,Z6570,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7123,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z367 71),Z3644,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1126,(R (R (R Z5353 u42 42) u100 100) u106 106),Z1126,Z1126⟩,⟨Z1871,Z6766,Z1871,Z1871⟩,⟨Z2746,Z7247,Z2746,Z2746⟩⟩,⟨⟨Z575,Z3841,Z575,Z575⟩,⟨Z1288,Z5635,Z1288,Z1288⟩,⟨(R u102 Z2072 102),Z6873,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2920,Z7497,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 Z3303 126),Z7699,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4554 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 Z1539 126),Z6178,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7031,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3503,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1010 84),(R (R Z4866 u42 42) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1706,Z6662,Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7152,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z3696,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5441,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1954 102),Z6800,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2807 126),Z7274,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z599,(R Z3927 u100 100),Z599,Z599⟩,⟨Z1355,(R (R Z5757 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2189,Z6896,Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z7542,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4583 u42 42) u106 106),Z883,Z883⟩,⟨Z1580,(R Z6362 u28 28),Z1580,Z1580⟩,⟨Z2429,Z7055,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z312 7),Z3550,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨Z1771,Z6726,Z1771,Z1771⟩,⟨(R u116 Z2643 116),Z7177,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z480,Z3764,Z480,Z480⟩,⟨(R Z1205 u20 20),Z5494,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6829 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,Z7326,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4030,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1386,(R (R Z5776 u42 42) u106 106),Z1386,Z1386⟩,⟨Z2223,Z6919,Z2223,Z2223⟩,⟨(R u57 Z3034 57),Z7583,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R Z7759 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),Z4710,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6478,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z7099,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z330 71),Z3610,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z5274 u42 42) u106 106),Z1082,Z1082⟩,⟨(R Z1815 u100 100),Z6745,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7221,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z526,Z3809,Z526,Z526⟩,⟨Z1228,Z5569,Z1228,Z1228⟩,⟨(R u71 Z2022 71),Z6849,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2868 127),(R Z7359 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4275 u42 42) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨Z2247,(R Z6972 u28 28),Z2247,Z2247⟩,⟨(R u116 Z3115 116),Z7613,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3257 127),Z7667,(R u1 Z10 1)⟩,⟨(R u80 (R u78 Z800 78) 80),(R (R Z4431 u42 42) u106 106),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1484,Z6082,Z1484,Z1484⟩,⟨(R (R Z2292 u100 100) u106 106),Z7012,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩⟩,⟨⟨(R Z189 u100 100),Z3443,Z7814,(R Z189 u100 100)⟩,⟨Z969,Z4834,Z969,Z969⟩,⟨(R u1 Z1672 1),Z6586,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z7131 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z387,Z3651,Z387,Z387⟩,⟨(R u7 Z1132 7),(R (R Z5376 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1897,Z6771,Z1897,Z1897⟩,⟨Z2757,(R Z7252 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z580,Z3860,Z580,Z580⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5665 u42 42) u100 100) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6880,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2924,Z7508,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,Z7712,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4562 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6206,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7040,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u78 Z287 78),Z3519,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4889,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6698,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 Z2602 116),Z7158,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3716,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1962 102),Z6810,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7283,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z3967,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z5762 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2202,Z6901,Z2202,Z2202⟩,⟨(R u121 Z2962 121),Z7552,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4599,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1586 127),Z6382,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2433 127),Z7062,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3568,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,Z5233,Z1058,Z1058⟩,⟨Z1779,Z6731,Z1779,Z1779⟩,⟨(R u116 Z2647 116),Z7183,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z496,Z3780,Z496,Z496⟩,⟨Z1212,(R (R (R Z5522 u42 42) u100 100) u106 106),Z1212,Z1212⟩,⟨(R u7 Z1993 7),Z6834,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2853 127),Z7332,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z4213 u42 42) u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1391,(R (R Z5781 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2230,Z6927,Z2230,Z2230⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7590 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R Z7765 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4769,Z910,Z910⟩,⟨Z1633,Z6510,Z1633,Z1633⟩,⟨(R u80 Z2487 80),Z7103,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),Z5282,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1820,Z6751,Z1820,Z1820⟩,⟨(R u116 Z2703 116),(R Z7228 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨(R u57 Z1242 57),(R (R Z5608 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z6857,Z2035,Z2035⟩,⟨Z2888,Z7372,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z742 71),Z4291,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1434 84),Z5994,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2251,Z6981,Z2251,Z2251⟩,⟨(R u126 Z3200 126),Z7619,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3261 u125 125) 127),Z7675,(R u1 Z14 1)⟩,⟨(R u80 Z804 80),Z4462,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1496 u125 125),Z6118,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2297 46),Z7019,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3449,Z7823,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4845 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1692 65),Z6618,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z7138,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3663,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5380 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1902 102),Z6775,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2766 u125 125),Z7258,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u80 Z584 80),Z3864,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1328,(R (R (R Z5669 u42 42) u100 100) u106 106),Z1328,Z1328⟩,⟨(R u57 Z2102 57),Z6888,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),(R Z7524 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z7718,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z4570 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1555,Z6238,Z1555,Z1555⟩,⟨Z2403,Z7045,Z2403,Z2403⟩⟩,⟨⟨(R u102 Z292 102),Z3525,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨(R u102 Z1744 102),Z6717,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2629,Z7163,Z2629,Z2629⟩⟩,⟨⟨(R Z461 u14 14),Z3746,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1177,(R (R Z5469 u42 42) u106 106),Z1177,Z1177⟩,⟨(R (R u102 Z1971 102) u110 110),Z6814,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2826,Z7309,Z2826,Z2826⟩⟩,⟨⟨(R u78 Z631 78),Z3994,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1372,(R (R Z5766 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2210,Z6906,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7561,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,(R Z7748 u28 28),(R u65 Z62 65)⟩,⟨Z895,Z4630,Z895,Z895⟩,⟨Z1591,Z6406,Z1591,Z1591⟩,⟨(R u127 Z2439 127),(R Z7085 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3579,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,(R (R (R Z5248 u42 42) u100 100) u106 106),Z1070,Z1070⟩,⟨Z1789,Z6736,Z1789,Z1789⟩,⟨Z2655,Z7204,Z2655,Z2655⟩⟩,⟨⟨Z503,Z3786,Z503,Z503⟩,⟨(R u84 Z1219 84),(R (R Z5545 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z6839 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,Z7342,Z2858,Z2858⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4218,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u84 Z1422 84),Z5798,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2235,Z6953,Z2235,Z2235⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,Z7778,(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4779,Z935,Z935⟩,⟨(R u80 Z1640 80),(R Z6534 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2498 80),Z7112,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u7 Z340 7),Z3619,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨Z1827,Z6756,Z1827,Z1827⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7233,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z546,Z3827,Z546,Z546⟩,⟨(R u121 Z1270 121),(R (R Z5612 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7384,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4332 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1438 84),Z6010,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2261,Z6987,Z2261,Z2261⟩,⟨(R u126 Z3206 126),Z7637,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3293 126) 127),(R Z7691 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4476 u42 42) u100 100) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1530 126),Z6142,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z7024,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3493,Z7834,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4862 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1700 65),Z6638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z7146,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z415 65),Z3670,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1914,Z6795,Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z7267,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u80 Z589 80),Z3881,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1339,(R (R Z5753 u42 42) u106 106),Z1339,Z1339⟩,⟨(R u121 Z2125 121),Z6892,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z7532,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,Z7726,(R u65 Z34 65)⟩,⟨Z871,(R (R Z4578 u42 42) u106 106),Z871,Z871⟩,⟨Z1564,Z6278,Z1564,Z1564⟩,⟨(R Z2425 u63 63),Z7049,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z3534,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R (R Z5212 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1766,(R Z6721 u28 28),Z1766,Z1766⟩,⟨(R Z2635 u52 52),Z7169,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R (R u102 Z1976 102) u110 110),Z6822,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2832,Z7320,Z2832,Z2832⟩⟩,⟨⟨Z644,(R (R Z4012 u42 42) u106 106),Z644,Z644⟩,⟨Z1377,(R (R Z5771 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2217,Z6912,Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z7574,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7753 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z4666,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u127 Z1597 127),Z6430,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2444 127),Z7091,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3594,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R (R Z5270 u42 42) u106 106),Z1075,Z1075⟩,⟨Z1805,Z6741,Z1805,Z1805⟩,⟨Z2659,Z7211,Z2659,Z2659⟩⟩,⟨⟨Z517,Z3801,Z517,Z517⟩,⟨Z1224,(R (R Z5549 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u71 Z2016 71),(R Z6843 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2863,Z7349,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z720 7),Z4239,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1426,Z5954,Z1426,Z1426⟩,⟨Z2239,Z6964,Z2239,Z2239⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7605,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3424,Z7786,Z159⟩,⟨(R Z942 u20 20),(R (R Z4789 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u80 Z1649 80),(R Z6550 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2507,(R Z7118 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3633,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1121,(R (R Z5317 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1836,Z6760,Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),Z7241,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z561,Z3832,Z561,Z561⟩,⟨(R u121 Z1277 121),Z5623,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u102 Z2058 102),Z6868,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,Z7394,Z2912,Z2912⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4364,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R Z2268 u42 42),(R Z6995 u28 28),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3243 127),(R Z7644 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3254 127),Z7660,(R u1 Z5 1)⟩,⟨(R u80 (R u78 Z797 78) 80),Z4414,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1474,(R Z6062 u28 28),Z1474,Z1474⟩,⟨(R (R Z2289 u100 100) u106 106),Z7003,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩⟩,⟨⟨(R Z166 u20 20),Z3433,Z7808,(R Z166 u20 20)⟩,⟨(R u84 Z948 84),Z4824,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1663 1),Z6574,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z7124,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3645,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1127,(R (R Z5373 u42 42) u106 106),Z1127,Z1127⟩,⟨(R Z1893 u38 38),Z6767,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2748,(R Z7249 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u80 Z577 80),Z3854,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1296,Z5640,Z1296,Z1296⟩,⟨Z2076,Z6874,Z2076,Z2076⟩,⟨(R u116 Z2921 116),Z7505,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z3304 126),Z7705,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4556 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1541 126),Z6190,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7033,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),Z3505,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4869,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1712,Z6674,Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7153,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z3699,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1956 102),Z6801,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2809 126),Z7278,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z615,Z3939,Z615,Z615⟩,⟨Z1358,(R (R Z5758 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2194,Z6897,Z2194,Z2194⟩,⟨(R u121 Z2956 121),Z7546,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨Z884,(R (R Z4584 u42 42) u106 106),Z884,Z884⟩,⟨(R u127 Z1583 127),Z6370,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),Z7056,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3563,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,(R (R Z5225 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1773,Z6727,Z1773,Z1773⟩,⟨(R u116 Z2644 116),(R Z7178 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u78 Z483 78),Z3775,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1207 u20 20),Z5496,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u63 63),Z7327,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z683 78),Z4038,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1388,(R (R Z5777 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2224,Z6920,Z2224,Z2224⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7584,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨Z907,Z4711,Z907,Z907⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6494 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),Z7100,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z331 71),Z3611,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z5275 u42 42) u106 106),Z1088,Z1088⟩,⟨(R Z1816 u100 100),Z6747,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2697 116),Z7222,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z529,Z3818,Z529,Z529⟩,⟨Z1232,Z5573,Z1232,Z1232⟩,⟨(R u71 Z2023 71),Z6850,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2869 127),Z7364,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4276 u42 42) u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u84 Z1431 84),Z5982,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2248,Z6976,Z2248,Z2248⟩,⟨Z3116,Z7614,Z3116,Z3116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R Z3258 u125 125) 127),Z7669,(R u1 Z11 1)⟩,⟨(R u80 Z801 80),(R (R Z4432 u42 42) u106 106),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1485,Z6086,Z1485,Z1485⟩,⟨(R Z2293 u100 100),Z7016,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩,⟨⟨Z194,Z3445,Z7818,Z194⟩,⟨(R u84 Z997 84),Z4836,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1677 1),Z6602,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),(R Z7132 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3656,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R (R Z5377 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1898 102),Z6772,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2758,(R Z7253 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z581,Z3861,Z581,Z581⟩,⟨Z1316,(R (R (R Z5666 u42 42) u100 100) u106 106),Z1316,Z1316⟩,⟨(R u57 Z2097 57),Z6884,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2928,Z7516,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,Z7713,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4564 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6210,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z7041,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3521,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4890,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1735 u38 38),Z6713,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2611,Z7159,Z2611,Z2611⟩⟩,⟨⟨Z436,Z3729,Z436,Z436⟩,⟨(R u71 Z1172 71),(R (R Z5466 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1963 102),Z6811,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2816 126),Z7287,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,⟨(R Z1365 u28 28),(R (R Z5763 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z6903,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7553,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R Z7743 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z4602,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u127 Z1588 127),Z6386,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2435 127),Z7063,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3570,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1060,(R (R Z5237 u42 42) u106 106),Z1060,Z1060⟩,⟨Z1782,Z6732,Z1782,Z1782⟩,⟨(R u116 Z2649 116),Z7184,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z497,Z3782,Z497,Z497⟩,⟨(R u84 Z1213 84),(R (R Z5542 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),Z6835,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z7337,Z2854,Z2854⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4214 u42 42) u106 106),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1392,(R (R Z5783 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2232,Z6928,Z2232,Z2232⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7591 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R (R Z4774 u42 42) u106 106),Z915,Z915⟩,⟨(R u80 Z1635 80),Z6514,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2489 80),Z7106,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 Z335 7),Z3616,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5283,Z1103,Z1103⟩,⟨Z1822,Z6752,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7230,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z543,Z3824,Z543,Z543⟩,⟨(R u57 Z1248 57),(R (R Z5609 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z6858,Z2036,Z2036⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7377,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4329 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1435 84),Z5998,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2252,(R Z6982 u28 28),Z2252,Z2252⟩,⟨(R u126 Z3201 126),Z7620,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3263 u125 125) 127),Z7677,(R u1 Z15 1)⟩,⟨(R u80 Z809 80),Z4464,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1497 u125 125),Z6126,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2300 46),Z7021,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3488,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4859 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1694 65),Z6626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z7139,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3665,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),Z5398,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1903 102),Z6776,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2767 u125 125),Z7259,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u80 Z585 80),Z3866,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1331,(R (R (R Z5670 u42 42) u100 100) u106 106),Z1331,Z1331⟩,⟨(R Z2105 u42 42),Z6889,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2946 57),(R Z7525 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,Z7720,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4571 u42 42) u106 106),Z859,Z859⟩,⟨Z1556,(R Z6254 u28 28),Z1556,Z1556⟩,⟨Z2412,Z7046,Z2412,Z2412⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3527,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1032,Z4901,Z1032,Z1032⟩,⟨(R u102 Z1757 102),Z6718,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2632,Z7164,Z2632,Z2632⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3750,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1182,(R (R Z5470 u42 42) u106 106),Z1182,Z1182⟩,⟨(R (R u102 Z1972 102) u110 110),Z6818,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2828,Z7314,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z632 78),Z3998,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1373,(R (R Z5768 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2212,(R Z6907 u28 28),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7563,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,(R Z7749 u28 28),(R u65 Z63 65)⟩,⟨Z897,Z4650,Z897,Z897⟩,⟨(R u127 Z1592 127),(R Z6410 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2440,Z7088,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z322 71),Z3589,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R Z5250 u100 100),Z1072,Z1072⟩,⟨Z1790,Z6737,Z1790,Z1790⟩,⟨Z2656,Z7208,Z2656,Z2656⟩⟩,⟨⟨Z505,Z3787,Z505,Z505⟩,⟨(R u84 Z1220 84),(R (R Z5546 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),(R Z6840 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2859 127),Z7345,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z705,Z4220,Z705,Z705⟩,⟨Z1423,Z5847,Z1423,Z1423⟩,⟨Z2236,Z6955,Z2236,Z2236⟩,⟨(R u121 Z3060 121),(R Z7596 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,Z7782,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4780,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u80 Z1642 80),(R Z6538 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2499 80),Z7113,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R u7 Z341 7),Z3620,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z1829,Z6757,Z1829,Z1829⟩,⟨Z2719,Z7234,Z2719,Z2719⟩⟩,⟨⟨Z548,Z3828,Z548,Z548⟩,⟨(R u121 Z1271 121),(R (R Z5613 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u38 38),Z6864,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z2905 116),Z7385,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z751 71),Z4342,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1439,Z6014,Z1439,Z1439⟩,⟨Z2262,Z6988,Z2262,Z2262⟩,⟨(R u126 Z3208 126),Z7638,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3294 126) 127),(R Z7692 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4478 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1533 126),Z6146,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2313,Z7026,Z2313,Z2313⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3498,Z7837,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4863 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1701 65),Z6642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7147,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z3689,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1923,(R Z6796 u28 28),Z1923,Z1923⟩,⟨(R u126 Z2800 126),Z7268,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u80 Z590 80),Z3895,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1340,(R (R Z5754 u42 42) u106 106),Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7533,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z7727,Z35⟩,⟨Z873,(R (R Z4579 u42 42) u106 106),Z873,Z873⟩,⟨Z1565,Z6350,Z1565,Z1565⟩,⟨(R Z2426 u63 63),Z7050,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3545,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,Z5213,Z1047,Z1047⟩,⟨Z1767,Z6723,Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z7174,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u78 Z472 78),Z3757,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1198,Z5484,Z1198,Z1198⟩,⟨Z1977,Z6823,Z1977,Z1977⟩,⟨Z2837,Z7321,Z2837,Z2837⟩⟩,⟨⟨Z651,Z4014,Z651,Z651⟩,⟨Z1378,(R (R Z5772 u42 42) u106 106),Z1378,Z1378⟩,⟨Z2219,Z6913,Z2219,Z2219⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R Z7754 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z4679,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u127 Z1598 127),Z6434,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2446 127),Z7095,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3596,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R (R Z5271 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1808,Z6742,Z1808,Z1808⟩,⟨Z2665,Z7216,Z2665,Z2665⟩⟩,⟨⟨Z518,Z3803,Z518,Z518⟩,⟨(R u84 Z1225 84),Z5560,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),(R Z6844 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2864,Z7352,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z722 7),Z4248,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1427,Z5958,Z1427,Z1427⟩,⟨Z2240,Z6965,Z2240,Z2240⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7607,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3425,Z7787,(R Z162 u20 20)⟩,⟨Z943,(R (R Z4803 u42 42) u106 106),Z943,Z943⟩,⟨(R u80 Z1651 80),(R Z6554 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2509 57),Z7120,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3637,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1123,(R (R Z5330 u42 42) u106 106),Z1123,Z1123⟩,⟨(R Z1839 u52 52),Z6761,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7242,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z3833,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u121 Z1279 121),Z5626,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u102 Z2059 102),Z6869,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2914,(R Z7491 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4383 u42 42) u106 106),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1461,Z6034,Z1461,Z1461⟩,⟨Z2274,(R Z6996 u28 28),Z2274,Z2274⟩,⟨(R u127 Z3244 127),(R Z7645 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3255 127),Z7661,(R u1 Z6 1)⟩,⟨(R u80 (R u78 Z798 78) 80),(R (R Z4429 u42 42) u106 106),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1475,Z6070,Z1475,Z1475⟩,⟨(R (R Z2290 u100 100) u106 106),Z7009,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩⟩,⟨⟨(R u84 Z181 84),Z3437,Z7809,(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R (R Z4828 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u1 Z1666 1),Z6578,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z7127,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3647,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1128,(R (R Z5374 u42 42) u106 106),Z1128,Z1128⟩,⟨(R Z1894 u38 38),Z6768,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2749,(R Z7250 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u80 Z578 80),Z3858,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5663 u42 42) u100 100) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u100 100),Z6875,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2922 116),Z7506,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u126 Z3305 126),Z7707,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4558 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6194 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7037,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3506,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4877,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1715,Z6678,Z1715,Z1715⟩,⟨(R u116 Z2589 116),Z7154,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3703,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5446 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1957 102),Z6802,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7279,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,⟨Z1361,(R (R Z5759 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2196,Z6898,Z2196,Z2196⟩,⟨(R u121 Z2957 121),Z7547,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R Z7737 u28 28),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4590,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1584,Z6374,Z1584,Z1584⟩,⟨Z2431,Z7057,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z315 7),Z3564,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5226,Z1054,Z1054⟩,⟨Z1776,Z6728,Z1776,Z1776⟩,⟨(R u116 Z2645 116),Z7181,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3776,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1209 84),Z5503,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),Z6832,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),Z7328,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z684 78),Z4042,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1389,(R (R Z5779 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2226,Z6921,Z2226,Z2226⟩,⟨(R u121 Z3047 121),(R Z7588 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7762 u28 28),Z88⟩,⟨Z908,Z4716,Z908,Z908⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6502,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7101,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3613,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5279,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1817,Z6748,Z1817,Z1817⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7223,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,⟨Z1235,Z5574,Z1235,Z1235⟩,⟨Z2024,Z6852,Z2024,Z2024⟩,⟨Z2874,Z7370,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4278,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1432,Z5986,Z1432,Z1432⟩,⟨Z2249,Z6977,Z2249,Z2249⟩,⟨(R u116 Z3117 116),Z7615,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3259 u125 125) 127),Z7673,(R u1 Z12 1)⟩,⟨(R u80 Z802 80),Z4434,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1487,Z6098,Z1487,Z1487⟩,⟨(R (R Z2294 u100 100) u106 106),Z7017,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3446,Z7819,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R (R (R Z4839 u42 42) u100 100) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1680,Z6610,Z1680,Z1680⟩,⟨(R u121 Z2542 121),(R Z7133 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3658,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R (R Z5378 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1899 102),Z6773,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,(R Z7254 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z582,Z3862,Z582,Z582⟩,⟨Z1317,(R (R (R Z5667 u42 42) u100 100) u106 106),Z1317,Z1317⟩,⟨(R u57 Z2099 57),Z6885,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,Z7714,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z4567 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1553,Z6214,Z1553,Z1553⟩,⟨Z2401,Z7042,Z2401,Z2401⟩⟩,⟨⟨(R u102 Z289 102),Z3522,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4891,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1736 u42 42),Z6714,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z7160,Z2613,Z2613⟩⟩,⟨⟨Z440,Z3732,Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z5467 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1966 102),Z6812,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7289,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u78 Z628 78),Z3986,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1369,(R (R Z5764 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2208,Z6904,Z2208,Z2208⟩,⟨(R (R u121 Z2964 121) u125 125),Z7554,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R Z7744 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z4610,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u127 Z1589 127),Z6390,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2437 127),Z7064,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3572,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,Z5239,Z1064,Z1064⟩,⟨Z1787,Z6734,Z1787,Z1787⟩,⟨Z2651,Z7187,Z2651,Z2651⟩⟩,⟨⟨Z499,Z3783,Z499,Z499⟩,⟨(R u84 Z1215 84),(R (R Z5543 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),Z6836,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z7338,Z2855,Z2855⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z4215 u42 42) u106 106),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1393,(R (R Z5784 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2233,Z6931,Z2233,Z2233⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7592 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,Z7770,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4775,Z917,Z917⟩,⟨Z1637,Z6518,Z1637,Z1637⟩,⟨(R u80 Z2490 80),Z7107,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u7 Z337 7),Z3617,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨Z1823,Z6753,Z1823,Z1823⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7231,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z544,Z3825,Z544,Z544⟩,⟨(R u121 Z1265 121),(R (R Z5610 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2047,Z6859,Z2047,Z2047⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7379,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4330 u42 42) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1436,Z6002,Z1436,Z1436⟩,⟨Z2259,Z6985,Z2259,Z2259⟩,⟨(R u126 Z3203 126),Z7623,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R u126 Z3291 126) 127),(R Z7689 u28 28),(R u1 Z16 1)⟩,⟨Z811,(R (R (R Z4474 u42 42) u100 100) u106 106),Z811,Z811⟩,⟨(R Z1498 u125 125),(R Z6130 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u46 Z2302 46),Z7022,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3489,Z7827,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4860 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1695 65),Z6630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z7140,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3666,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R (R Z5421 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1905 102),Z6778,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2769 u125 125),Z7265,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z587,Z3868,Z587,Z587⟩,⟨Z1336,(R Z5673 u100 100),Z1336,Z1336⟩,⟨(R u121 Z2121 121),Z6890,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7526 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z7722,(R u65 Z32 65)⟩,⟨Z864,(R (R Z4572 u42 42) u106 106),Z864,Z864⟩,⟨Z1558,Z6262,Z1558,Z1558⟩,⟨Z2414,Z7047,Z2414,Z2414⟩⟩,⟨⟨(R u7 Z302 7),Z3528,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1041,(R (R Z5198 u42 42) u106 106),Z1041,Z1041⟩,⟨(R (R Z1762 u100 100) u106 106),Z6719,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2633,Z7166,Z2633,Z2633⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3752,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1186,(R (R Z5471 u42 42) u106 106),Z1186,Z1186⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6819 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2829,Z7316,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z635 78),(R Z4002 u100 100),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1375,(R (R Z5769 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2213,Z6910,Z2213,Z2213⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z7750 u28 28),(R u65 Z64 65)⟩,⟨Z899,Z4654,Z899,Z899⟩,⟨(R u127 Z1594 127),Z6418,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2441 127),Z7089,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3591,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1073,(R (R Z5268 u42 42) u106 106),Z1073,Z1073⟩,⟨Z1791,(R Z6738 u28 28),Z1791,Z1791⟩,⟨Z2657,Z7209,Z2657,Z2657⟩⟩,⟨⟨Z514,Z3789,Z514,Z514⟩,⟨(R u84 Z1221 84),(R (R Z5547 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),(R Z6841 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2860 127),Z7347,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4236,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1424,Z5848,Z1424,Z1424⟩,⟨Z2237,Z6959,Z2237,Z2237⟩,⟨Z3071,Z7598,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3420,Z7783,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4781,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u80 Z1644 80),(R Z6542 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2500 80),Z7114,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 Z344 7),Z3623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1112,Z5300,Z1112,Z1112⟩,⟨Z1831,Z6758,Z1831,Z1831⟩,⟨Z2735,(R Z7238 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z550,Z3829,Z550,Z550⟩,⟨(R u121 Z1274 121),(R (R Z5614 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2053 u38 38),Z6865,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2910 116),Z7387,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4358,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u84 Z1440 84),Z6018,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2264 u42 42),(R Z6992 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7639,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3301 126),(R Z7693 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4486 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1535 126),Z6150,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z7027,Z2334,Z2334⟩⟩,⟨⟨Z247,Z3500,Z7843,Z247⟩,⟨(R u84 Z1008 84),(R (R Z4864 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1703 65),Z6654,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z7148,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z421 65),Z3690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1951 102),Z6798,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2803 126),Z7272,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 Z591 80),Z3907,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1341,(R (R Z5755 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7539,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z7729,(R u1 Z36 1)⟩,⟨Z881,(R (R Z4580 u42 42) u106 106),Z881,Z881⟩,⟨(R Z1578 u63 63),Z6354,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2427 u63 63),Z7052,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3546,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,Z5216,Z1049,Z1049⟩,⟨Z1768,Z6724,Z1768,Z1768⟩,⟨(R u116 Z2640 116),Z7175,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u78 Z477 78),Z3762,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1202,Z5490,Z1202,Z1202⟩,⟨(R u7 Z1981 7),Z6824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R Z7322 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4020,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1379,(R (R Z5774 u42 42) u106 106),Z1379,Z1379⟩,⟨Z2220,Z6916,Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R Z7755 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z4682,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1600,Z6446,Z1600,Z1600⟩,⟨Z2449,Z7096,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z328 71),Z3606,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5272 u42 42) u106 106),Z1077,Z1077⟩,⟨(R Z1813 u100 100),Z6743,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2693 116),(R Z7217 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z519,Z3805,Z519,Z519⟩,⟨(R u84 Z1226 84),Z5566,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2019 71),(R Z6845 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2865 127),(R Z7355 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4273 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1428 84),Z5962,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2241,Z6966,Z2241,Z2241⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7608,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3427,Z7798,Z163⟩,⟨(R u84 Z944 84),Z4806,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u80 Z1652 80),(R Z6558 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2512 57),Z7121,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3641,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1124,Z5333,Z1124,Z1124⟩,⟨(R Z1842 u52 52),Z6763,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7243,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u80 Z573 80),Z3835,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u121 Z1280 121),Z5628,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2070 102),Z6870,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2916 116),Z7494,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4384 u42 42) u106 106),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6046,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2275,(R Z6997 u28 28),Z2275,Z2275⟩,⟨(R u127 Z3245 127),(R Z7646 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3256 127),Z7663,(R u1 Z7 1)⟩,⟨(R u80 (R u78 Z799 78) 80),(R (R Z4430 u42 42) u106 106),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1476,Z6074,Z1476,Z1476⟩,⟨(R Z2291 u106 106),Z7010,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R u84 Z184 84),Z3441,Z7812,(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z4832,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1668 1),Z6582,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),(R Z7130 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3649,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R (R Z5375 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z1895 u38 38),(R Z6769 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2755,(R Z7251 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u80 Z579 80),Z3859,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5664 u42 42) u100 100) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6878,Z2083,Z2083⟩,⟨(R u116 Z2923 116),Z7507,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3306 126),Z7708,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4560 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 Z1544 126),Z6202,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7039,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3517,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z1013 84),Z4879,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1728,Z6686,Z1728,Z1728⟩,⟨(R u116 Z2598 116),Z7155,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3706,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5464 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1960 102),(R Z6808 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2813 126),Z7280,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z620 u14 14),Z3959,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1363 u28 28),(R (R Z5761 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z6900,Z2198,Z2198⟩,⟨(R u121 Z2961 121),Z7548,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,(R Z7741 u28 28),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z4594,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1585,Z6378,Z1585,Z1585⟩,⟨Z2432,Z7060,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z316 7),Z3566,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,Z5231,Z1056,Z1056⟩,⟨Z1777,Z6730,Z1777,Z1777⟩,⟨(R u116 Z2646 116),Z7182,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z493,Z3778,Z493,Z493⟩,⟨Z1210,(R (R Z5511 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6833,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),Z7331,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u78 Z686 78),Z4196,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1390,(R (R Z5780 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2228,Z6926,Z2228,Z2228⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R Z7763 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z4722,Z909,Z909⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6506,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2485,Z7102,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z333 71),Z3614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5281,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1819,Z6750,Z1819,Z1819⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7227,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z540,Z3822,Z540,Z540⟩,⟨(R u57 Z1239 57),(R (R (R Z5588 u42 42) u100 100) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z6856,Z2030,Z2030⟩,⟨Z2878,Z7371,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4279,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1433,(R Z5990 u28 28),Z1433,Z1433⟩,⟨Z2250,Z6978,Z2250,Z2250⟩,⟨Z3120,Z7618,Z3120,Z3120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R Z3260 u125 125) 127),Z7674,(R u1 Z13 1)⟩,⟨(R u80 Z803 80),Z4442,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1495 u125 125),Z6114,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z7018,Z2295,Z2295⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3447,Z7820,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4842 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1689 65),Z6614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z7136 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3661,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R (R Z5379 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1900 102),Z6774,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,(R Z7256 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z583 80),Z3863,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1322,(R (R (R Z5668 u42 42) u100 100) u106 106),Z1322,Z1322⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2940 57),(R Z7522 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,Z7715,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4568 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1554,Z6218,Z1554,Z1554⟩,⟨Z2402,(R Z7043 u28 28),Z2402,Z2402⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3524,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1017 84),Z4898,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6715,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2626,Z7162,Z2626,Z2626⟩⟩,⟨⟨Z443,Z3742,Z443,Z443⟩,⟨(R u71 Z1175 71),(R (R Z5468 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1969 102),Z6813,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2825,Z7308,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z629 78),Z3990,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1370,(R (R Z5765 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2209,Z6905,Z2209,Z2209⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7557,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,(R Z7747 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z4614,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1590,Z6398,Z1590,Z1590⟩,⟨Z2438,Z7067,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z3574,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,Z5245,Z1067,Z1067⟩,⟨Z1788,Z6735,Z1788,Z1788⟩,⟨Z2652,Z7203,Z2652,Z2652⟩⟩,⟨⟨Z500,Z3784,Z500,Z500⟩,⟨Z1217,(R (R Z5544 u42 42) u106 106),Z1217,Z1217⟩,⟨(R u7 Z1997 7),Z6838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2856 127),Z7339,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4216 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1421,(R (R Z5786 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2234,Z6952,Z2234,Z2234⟩,⟨(R u121 Z3058 121),(R Z7593 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,Z7776,(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,Z4778,Z932,Z932⟩,⟨(R u80 Z1638 80),Z6530,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2497,Z7110,Z2497,Z2497⟩⟩,⟨⟨(R u7 Z338 7),Z3618,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1106,Z5295,Z1106,Z1106⟩,⟨Z1825,(R Z6754 u28 28),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7232,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z545,Z3826,Z545,Z545⟩,⟨(R u121 Z1268 121),(R (R Z5611 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2048,Z6860,Z2048,Z2048⟩,⟨(R (R Z2902 u54 54) u64 64),Z7383,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4331 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1437 84),Z6006,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2260,Z6986,Z2260,Z2260⟩,⟨(R u126 Z3204 126),Z7627,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R u126 Z3292 126) 127),(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4475 u42 42) u100 100) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1499 u125 125),Z6138,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2304 46),Z7023,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3491,Z7829,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4861 u42 42) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1698 65),Z6634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z7145,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3668,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),Z5428,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1909,Z6794,Z1909,Z1909⟩,⟨(R Z2770 u125 125),Z7266,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z588,Z3875,Z588,Z588⟩,⟨Z1337,(R Z5681 u100 100),Z1337,Z1337⟩,⟨(R u121 Z2123 121),(R Z6891 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7527 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,Z7723,(R u65 Z33 65)⟩,⟨Z869,(R (R Z4575 u42 42) u106 106),Z869,Z869⟩,⟨Z1559,Z6270,Z1559,Z1559⟩,⟨Z2423,Z7048,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z304 7),Z3531,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5199,Z1044,Z1044⟩,⟨Z1765,Z6720,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z7167,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u78 Z467 78),Z3754,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1196,Z5474,Z1196,Z1196⟩,⟨(R (R u102 Z1975 102) u110 110),Z6821,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2831,Z7319,Z2831,Z2831⟩⟩,⟨⟨Z641,(R (R Z4010 u42 42) u106 106),Z641,Z641⟩,⟨Z1376,(R (R Z5770 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2214,Z6911,Z2214,Z2214⟩,⟨(R u57 Z3020 57),Z7572,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z4662,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u127 Z1595 127),Z6422,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2443 127),Z7090,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3593,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1074,(R (R Z5269 u42 42) u106 106),Z1074,Z1074⟩,⟨Z1803,Z6740,Z1803,Z1803⟩,⟨Z2658,Z7210,Z2658,Z2658⟩⟩,⟨⟨Z515,Z3792,Z515,Z515⟩,⟨Z1222,(R (R Z5548 u42 42) u106 106),Z1222,Z1222⟩,⟨(R u71 Z2013 71),(R Z6842 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2862 127),Z7348,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4238,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1425 84),Z5857,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2238,(R Z6961 u28 28),Z2238,Z2238⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7599,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z156,Z3422,Z7784,Z156⟩,⟨(R Z941 u20 20),Z4782,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u80 Z1646 80),(R Z6546 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2501 u110 110),Z7117,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u71 Z361 71),Z3632,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,Z5304,Z1114,Z1114⟩,⟨Z1833,Z6759,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z7240,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z555,Z3830,Z555,Z555⟩,⟨(R u121 Z1276 121),(R (R Z5615 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2054 u38 38),Z6866,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2911 116),Z7391,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4362,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1443,Z6026,Z1443,Z1443⟩,⟨(R Z2266 u42 42),(R Z6994 u28 28),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3242 127),(R Z7643 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3302 126),Z7698,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4506 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6154,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2336,Z7030,Z2336,Z2336⟩⟩,⟨⟨(R Z268 u14 14),Z3501,Z7845,(R Z268 u14 14)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4865 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u65 Z1704 65),Z6658,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7151,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z3691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5436,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1953 102),Z6799,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7273,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z596,Z3915,Z596,Z596⟩,⟨Z1352,(R (R Z5756 u42 42) u106 106),Z1352,Z1352⟩,⟨(R Z2131 u106 106),Z6895,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2953 121),Z7541,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨Z882,(R (R Z4582 u42 42) u106 106),Z882,Z882⟩,⟨(R Z1579 u63 63),Z6358,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z7054,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z309 7),Z3547,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1050,Z5219,Z1050,Z1050⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,⟨(R u116 Z2642 116),Z7176,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u78 Z478 78),Z3763,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1203 u20 20),Z5491,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1984 7),Z6825,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2847 u63 63),Z7324,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4022,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1384,(R (R Z5775 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2222,Z6918,Z2222,Z2222⟩,⟨(R u57 Z3033 57),Z7582,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z4683,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1606,(R Z6454 u28 28),Z1606,Z1606⟩,⟨Z2454,(R Z7097 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z329 71),Z3609,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R (R Z5273 u42 42) u106 106),Z1079,Z1079⟩,⟨(R Z1814 u100 100),Z6744,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2694 116),Z7220,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z522,Z3806,Z522,Z522⟩,⟨(R u84 Z1227 84),Z5568,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2021 71),(R Z6847 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2866 127),(R Z7356 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4274 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1429 84),Z5974,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2242,Z6967,Z2242,Z2242⟩,⟨(R u116 Z3114 116),Z7612,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3428,Z7799,(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4811,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1654,(R Z6566 u28 28),Z1654,Z1654⟩,⟨(R u57 Z2515 57),Z7122,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3642,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1125,(R (R Z5342 u42 42) u106 106),Z1125,Z1125⟩,⟨(R Z1844 u52 52),Z6765,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2745 u61 61),Z7244,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z574,Z3839,Z574,Z574⟩,⟨Z1282,Z5634,Z1282,Z1282⟩,⟨(R u102 Z2071 102),Z6871,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 Z2917 116),Z7495,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4396,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6050,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2278,(R Z7000 u28 28),Z2278,Z2278⟩,⟨(R u127 Z3246 127),(R Z7648 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43306 ok43306)
