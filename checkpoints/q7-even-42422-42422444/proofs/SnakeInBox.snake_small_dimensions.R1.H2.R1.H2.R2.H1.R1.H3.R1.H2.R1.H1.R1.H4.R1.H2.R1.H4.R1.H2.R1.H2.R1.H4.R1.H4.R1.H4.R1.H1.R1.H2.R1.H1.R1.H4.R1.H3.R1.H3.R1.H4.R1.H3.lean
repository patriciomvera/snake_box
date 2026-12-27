import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s40656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 8560226107782356140102) (lf 90117)) (node (lf 6375612447) (lf 8043699234030272217112) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 1053967664244621408) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321755) (lf 7010456384819777716246) (lf 6510321755) (lf 6510321755))) (node (node (lf 112711552966797) (lf 819738704125280280) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229469349) (lf 6641602578033813061672) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554259650) (lf 7231844327605877866504) (lf 125358554259650) (lf 125358554259650)) (node (lf 125909249589412) (lf 7010555466210603302938) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10403111059) (lf 1053936880133685292) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 8560289124092278980616) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 6272640672762163413028) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1053962168632688730) (lf 5972893717) (lf 5972893717)) (node (lf 97318457409704) (lf 8412553067204515938358) (lf 97318457409704) (lf 97318457409704)) (node (lf 117112149942421) (lf 7305703363693911605260) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 7674755355251759988778) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3375461) (lf 8560289168072744091736) (lf 1335435)) (node (lf 14966841503) (lf 1053925882802733080) (lf 14966841503) (lf 14966841503)) (node (lf 516155) (lf 936853183950094398) (lf 516155) (lf 516155)) (node (lf 6376087639) (lf 6494019608349008805910) (lf 6376087639) (lf 6376087639))) (node (node (lf 647199) (lf 810733704162213916) (lf 647199) (lf 647199)) (node (lf 11745435815) (lf 8633886966795087544360) (lf 11745435815) (lf 11745435815)) (node (lf 5973270537) (lf 7231871349203642138632) (lf 5973270537) (lf 5973270537)) (node (lf 130857051930790) (lf 7674755346455666966554) (lf 130857051930790) (lf 130857051930790))) (node (node (lf 117108257235091) (lf 1053941275965161479) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8559955859918876213260) (lf 7449731143) (lf 7449731143)) (node (lf 1900760) (lf 7453277329477995986980) (lf 1900760) (lf 1900760))) (node (node (lf 972865490711134356) (lf 7526974227183351070744) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550824083) (lf 981884780768084022) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8781541968785162420236) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195179) (lf 7969885249331675054128) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 88521156264080) (lf 6715425576528734748700) (lf 88521156264080) (lf 88521156264080)) (node (lf 4228259873) (lf 8781280757807751200776) (lf 4228259873) (lf 4228259873)) (node (lf 53332690018385) (lf 7305793441184017317910) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695919) (lf 774711497837576203) (lf 1695919) (lf 1695919)) (node (lf 3288670245) (lf 918826689403387944) (lf 3288670245) (lf 3288670245)) (node (lf 58829979623499) (lf 7674638242969750470664) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 7231916398394055458848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 47830836387863) (lf 963872584167505978) (lf 47830836387863) (lf 47830836387863)) (node (lf 96768634470540) (lf 8412535051706494795828) (lf 96768634470540) (lf 96768634470540)) (node (lf 794705) (lf 7969687071156861091852) (lf 794705) (lf 794705)) (node (lf 3227907) (lf 7231979452087373643814) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 8412471985918548705304) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309015) (lf 954875277631717452) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 6272586620770541846548) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522875) (lf 8781532989073698357310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 8043618171436002656284) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 7674521149379438624776) (lf 14161633475) (lf 14161633475)) (node (lf 1925347) (lf 7010483408616565243930) (lf 1925347) (lf 1925347))) (node (node (lf 14026940557) (lf 810742494416699403) (lf 14026940557) (lf 14026940557)) (node (lf 128104447385737) (lf 8634103139577201721384) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 8560172030501967134728) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 7674728328156437577760) (lf 16040943823) (lf 16040943823))) (node (node (lf 7896026205551422750854) (lf 1053954472051294284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819243183) (lf 8634031088580233429044) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 7453223273088327909388) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 7010555475006696325162) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280076) (lf 7896017195049270280216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3691323417) (lf 8634040113371674230868) (lf 3691323417) (lf 3691323417)) (node (lf 51133398212635) (lf 6494019607249497178132) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 8781623065464292442182) (lf 155659)) (node (lf 4228112407) (lf 7896161310237346398232) (lf 4228112407) (lf 4228112407)) (node (lf 499771) (lf 855766400424722454) (lf 499771) (lf 499771)) (node (lf 6510321749) (lf 7305631311597431685142) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980976582794) (lf 954846693215076376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1026919682362613922) (lf 8043555127638289121320) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13893165251) (lf 8191075019440519381000) (lf 13893165251) (lf 13893165251)) (node (lf 15638225063) (lf 8191147086930162090010) (lf 15638225063) (lf 15638225063))) (node (node (lf 14161240211) (lf 837768496066019380) (lf 14161240211) (lf 14161240211)) (node (lf 102816082649251) (lf 8633913990591875072044) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260748) (lf 5903624713299868942348) (lf 114362968260748) (lf 114362968260748)) (node (lf 13651122103079349665842) (lf 7969741127546529169444) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88520954929301) (lf 125353386082400) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 918834385984782390) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 8560081960708442816524) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490077) (lf 8781623050071129653290) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 2214830105) (lf 6715371533333206204444) (lf 2214830105) (lf 2214830105)) (node (lf 105015911309487) (lf 1044949470611832912) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 7305703369191469744150) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187975) (lf 837755301926486044) (lf 1187975) (lf 1187975)) (node (lf 6715398561535624495238) (lf 7896026211044618059816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436383241) (lf 8191102041038283653128) (lf 5436383241) (lf 5436383241)) (node (lf 7047258153) (lf 8560226083593100328986) (lf 7047258153) (lf 7047258153))) (node (node (lf 99516339658901) (lf 837769595577647158) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055082509) (lf 981879283209945132) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 7010438364923710062604) (lf 14966989007) (lf 14966989007)) (node (lf 208914994659388) (lf 8560081973902582349860) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1269787) (lf 702645111196188696) (lf 1269787) (lf 1269787)) (node (lf 3557187605) (lf 1053942375477149750) (lf 3557187605) (lf 3557187605)) (node (lf 119311441649815) (lf 8781559983183671934988) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391789) (lf 8191291214212866113584) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 3422904355) (lf 7896017197248293535772) (lf 3422904355) (lf 3422904355)) (node (lf 1441185969645944864) (lf 6493920521460625080328) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332287299617) (lf 8191246163922941165590) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 2214731789) (lf 819747494782369803) (lf 2214731789) (lf 2214731789)) (node (lf 3288670217) (lf 954855486422417448) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385788735498) (lf 7231979435594699227144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 8191147090228696973344) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279848181766) (lf 1026922976333217803) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288719403) (lf 837768493180338228) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 6125039685380314759180) (lf 114912791199888) (lf 114912791199888)) (node (lf 3383707) (lf 8191210143922015158310) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539944263818) (lf 6862963498122637312024) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638307581975) (lf 963882476886474828) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 7969687075554907602964) (lf 6510288981) (lf 6510288981)) (node (lf 3440961) (lf 8560181067388035842110) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 55528088969221) (lf 7896161312436369653788) (lf 55528088969221) (lf 55528088969221)) (node (lf 5704818755) (lf 5903651732698609958920) (lf 5704818755) (lf 5704818755)) (node (lf 15772442787) (lf 7969714100451206758426) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 837764098019508268) (lf 11879587985) (lf 11879587985)) (node (lf 8560081976655523119240) (lf 7822230229749414133804) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 8191246156226359771144) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 8781532972581023940640) (lf 7449944113) (lf 7449944113))) (node (node (lf 1677910037) (lf 116557293027412) (lf 1677910037) (lf 1677910037)) (node (lf 16040452267) (lf 8634040095779488186420) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 7010510422517748121612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195157) (lf 7969786166841337839658) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 8633886957998994522136) (lf 88521223397517) (lf 88521223397517)) (node (lf 1405152774043533336) (lf 1026937269984690260) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 12765570287955624935450) (lf 7305703368091958116372) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3375437) (lf 8560199085085080240196) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 8560226109981379395658) (lf 548883)) (node (lf 10805829783) (lf 8634031073187070640152) (lf 10805829783) (lf 10805829783)) (node (lf 499765) (lf 855771897982861344) (lf 499765) (lf 499765)) (node (lf 6241820701) (lf 8560009908611962896406) (lf 6241820701) (lf 6241820701))) (node (node (lf 385041) (lf 83572212629528) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 6715425583125804515368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436399685) (lf 6493992579054663139336) (lf 5436399685) (lf 5436399685)) (node (lf 16040878279) (lf 7969849208440028119066) (lf 16040878279) (lf 16040878279))) (node (node (lf 29139004497941) (lf 954862086377865268) (lf 29139004497941) (lf 29139004497941)) (node (lf 6862972516324592599178) (lf 918828888426643500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 6493920523659648335884) (lf 5436465227) (lf 5436465227)) (node (lf 15168323762) (lf 7453250307880231714852) (lf 15168323762) (lf 15168323762))) (node (node (lf 119307817394327) (lf 128649974775819) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282405043) (lf 8043735279319965663286) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 7674701295563557027852) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195173) (lf 7969849220534656024624) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 756690505747988508) (lf 6509830169) (lf 6509830169)) (node (lf 105015844192414) (lf 5534653800828964536328) (lf 105015844192414) (lf 105015844192414)) (node (lf 1004422578034032798) (lf 7231979443291280621590) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302667) (lf 981870486713761803) (lf 1302667) (lf 1302667)) (node (lf 22542605918217) (lf 8633895973994342301736) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159889) (lf 7305676339897124077576) (lf 7047159889) (lf 7047159889)) (node (lf 1908905) (lf 7969732118148251156512) (lf 1908905) (lf 1908905))) (node (node (lf 810733705035423890) (lf 981884780365135883) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11068316684945203691532) (lf 1053936877919010860) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040714443) (lf 6125012663782550487052) (lf 16040714443) (lf 16040714443)) (node (lf 7449862207) (lf 7674755351953225105444) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590831888008332066826) (lf 6641584554839210524696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148162724) (lf 8043735281518988918842) (lf 12148162724) (lf 12148162724)) (node (lf 999917878962176198) (lf 8781695091172493295628) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3522861) (lf 8560262124484747264048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013838499) (lf 8633886960198017777692) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 5682272789415183171592) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 8560226081394077073430) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 3288473609) (lf 963862688562855976) (lf 3288473609) (lf 3288473609)) (node (lf 97318121824421) (lf 963862685677174824) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410282221763) (lf 8191210127429340741640) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 7305766425083811184672) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 100615985504407) (lf 981896878013235276) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 8043699249423435006004) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 7231844329804901122060) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 8043555118842196099096) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 8412697194487219961932) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 6493974571253223391252) (lf 14564384981) (lf 14564384981)) (node (lf 3227975) (lf 8560226103384309628990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143932933) (lf 3539327) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119098552483) (lf 8634031075386093895708) (lf 95119098552483) (lf 95119098552483)) (node (lf 5704818693) (lf 7674539163777948139528) (lf 5704818693) (lf 5704818693)) (node (lf 13134604255219359170596) (lf 6494019610548032061466) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1204243) (lf 963864884028997643) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 8412526040109193527340) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8191264170624869285896) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 8781541979780278698016) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 48930482233367) (lf 117656804655190) (lf 48930482233367) (lf 48930482233367)) (node (lf 1450033) (lf 1026919677798645812) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7305676342096147333132) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7674701312056231444522) (lf 3277079) (lf 3277079))) (node (node (lf 87971467575444) (lf 7896026202248525037592) (lf 87971467575444) (lf 87971467575444)) (node (lf 11584834534455804051482) (lf 8412697199984778100822) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610245066907) (lf 7969849205141493235732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375445) (lf 8781587035567761784900) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 8560262142076933308496) (lf 1204359)) (node (lf 12819095707) (lf 981868288093667352) (lf 12819095707) (lf 12819095707)) (node (lf 4094074909) (lf 855775196517744678) (lf 4094074909) (lf 4094074909)) (node (lf 6510338139) (lf 7305658333195195957270) (lf 6510338139) (lf 6510338139))) (node (node (lf 385035) (lf 756690508633669660) (lf 385035) (lf 385035)) (node (lf 10846928735012479320070) (lf 7896017203845363302440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973352519) (lf 7969732104954111623176) (lf 5973352519) (lf 5973352519)) (node (lf 130857454813382) (lf 8560172040397571784730) (lf 130857454813382) (lf 130857454813382))) (node (node (lf 83417800140907063963435012) (lf 981883684142137396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8633913991695749628042) (lf 8043735273822407524396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 8560054952304818077732) (lf 974935) (lf 974935))) (node (node (lf 119307280490633) (lf 6346382606463792283672) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550856883) (lf 8043744286519220420662) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 7305793435686459179020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 7305793455477668479024) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 725166411895472272) (lf 6862963500321660567580) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 516157) (lf 6272523563778688778248) (lf 516157) (lf 516157)) (node (lf 1004422578034032798) (lf 7969849206241004863510) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1433735) (lf 1026906483658555403) (lf 1433735) (lf 1433735)) (node (lf 57727649128487) (lf 837761896110571560) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593296452) (lf 8781415865796572561416) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61030076801067) (lf 6494019613846566944800) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 954862087519273109) (lf 1026920779927552054) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 95119232770189) (lf 7822239241346715402292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7231817308207136849932) (lf 1712209) (lf 1712209)) (node (lf 210014103650366) (lf 7305703377987562766374) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120407194837147) (lf 7822176175558769311768) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 981886979791339578) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 7674521155976508391444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3359035) (lf 7674728344649111994430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92369178402950) (lf 3391869) (lf 92369178402950) (lf 92369178402950)) (node (lf 15235080355) (lf 8043600157037493141532) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 7010438362724686807048) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 6051252716781923729434) (lf 1876195) (lf 1876195))) (node (node (lf 5436219409) (lf 92365419511819) (lf 5436219409) (lf 5436219409)) (node (lf 128104984289447) (lf 8412697174696010661928) (lf 128104984289447) (lf 128104984289447)) (node (lf 129206509461699) (lf 7453367386077380771848) (lf 129206509461699) (lf 129206509461699)) (node (lf 909419) (lf 8191210140623480274976) (lf 909419) (lf 909419))) (node (node (lf 6715326495144419672198) (lf 112156629106699) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468967) (lf 7896161325630509187124) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 7969714092754625363980) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7969930279830390702118) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 6715425574329711493144) (lf 33537051025429) (lf 33537051025429)) (node (lf 104465886920854) (lf 8634103159368411021388) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311374647448) (lf 7674566191972782178324) (lf 119311374647448) (lf 119311374647448)) (node (lf 3408201) (lf 8560289153779092930622) (lf 3408201) (lf 3408201)))) (node (node (node (lf 81000834017446539126980612) (lf 756688309610414104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565667) (lf 8412697168098940895260) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8781343808202534502408) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 7969759136447480545306) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10134659219) (lf 94567060471852) (lf 10134659219) (lf 10134659219)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249052440094493409292) (lf 8560226073697495678984) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 958563) (lf 8781587015776552484896) (lf 958563) (lf 958563))) (node (node (lf 18143619751945) (lf 119855827910746) (lf 18143619751945) (lf 18143619751945)) (node (lf 401449) (lf 7822257256844736544822) (lf 401449) (lf 401449)) (node (lf 102762974726246480931749908) (lf 8560054939110678544396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195163) (lf 8781505956480817807402) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 8633895965198249279512) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 8634103164865969160278) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244826) (lf 7969930269934786052116) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490133) (lf 8191264204709729747014) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 8781587036667273412678) (lf 155653)) (node (lf 2080595991) (lf 918817893310365720) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 720652914045222924) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241869909) (lf 8191048005539336503318) (lf 6241869909) (lf 6241869909))) (node (node (lf 774704907479523466) (lf 819738698689216523) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 125906229502117) (lf 6715389554328785485864) (lf 125906229502117) (lf 125906229502117)) (node (lf 125358554316997) (lf 7305631303900850290696) (lf 125358554316997) (lf 125358554316997)) (node (lf 127558718357668) (lf 7305703371390492999706) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 12013723795) (lf 819754091852234763) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 7822257251347178405932) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260804) (lf 8781650052977196253192) (lf 114362968260804) (lf 114362968260804)) (node (lf 811091) (lf 6494001601647080685604) (lf 811091) (lf 811091))) (node (node (lf 2214797321) (lf 1053962166686400523) (lf 2214797321) (lf 2214797321)) (node (lf 97318457409680) (lf 7822338321638029361206) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 7453277316283856453644) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375389) (lf 8191291210914331230250) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 8634103130781108699160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516151) (lf 999910175803162698) (lf 516151) (lf 516151)) (node (lf 6376087631) (lf 8781415873493153955862) (lf 6376087631) (lf 6376087631))) (node (node (lf 647215) (lf 819740897712504843) (lf 647215) (lf 647215)) (node (lf 12282306727) (lf 6863008542915004121128) (lf 12282306727) (lf 12282306727)) (node (lf 7047012361) (lf 7305658325498614562824) (lf 7047012361) (lf 7047012361)) (node (lf 1908841) (lf 8781559990880253329434) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 1053941277911760948) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538124898341) (lf 963864884700430380) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (node (lf 958557) (lf 7674638258362913259556) (lf 958557) (lf 958557))) (node (node (lf 972861642219094152) (lf 7822122132363240767512) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6863008549520194945170) (lf 8412697182392592056374) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 7674755338759085572108) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260715) (lf 8781541988576371720240) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 6862999529118679597084) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 5534689829625983565832) (lf 499761) (lf 499761)) (node (lf 53332690018337) (lf 7674728322658879438870) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7600842271574581133446) (lf 774711504212951080) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26940786647049) (lf 8412634124301227360296) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 7969786148149640167432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 7305703374689027883040) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84022336846697872777953286) (lf 981886979388424203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 95119165653132) (lf 8633895980591412068404) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027440332) (lf 8191048000041778364428) (lf 14027440332) (lf 14027440332)) (node (lf 3252619) (lf 7305766428382346068006) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 8633832914803465977880) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691307031) (lf 8412670172889455689804) (lf 3691307031) (lf 3691307031)) (node (lf 6510288983) (lf 7010456383720266088468) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 29140078370853) (lf 837755299040804892) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 7969669054559328321544) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 7305631313796454940698) (lf 1859779) (lf 1859779))) (node (node (lf 10805715081) (lf 810742500255236140) (lf 10805715081) (lf 10805715081)) (node (lf 128104984289417) (lf 6715425585324827770924) (lf 128104984289417) (lf 128104984289417)) (node (lf 8634058124478226456714) (lf 7453376393276635529224) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 7969876233336327274528) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 1053954470104891403) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 8043744285419708792884) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 7674584201973245181964) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 7231916403891613597738) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663780156267462668) (lf 8043591147639215128600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 434217) (lf 981901273442500692) (lf 434217) (lf 434217)) (node (lf 52232909840411) (lf 8781415872393642328084) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244363) (lf 8560181070686570725444) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 8560289158177139441734) (lf 286731)) (node (lf 6375596055) (lf 8043735262827291246616) (lf 6375596055) (lf 6375596055)) (node (lf 4094124085) (lf 909809595953266710) (lf 4094124085) (lf 4094124085)) (node (lf 6510321741) (lf 7674566193072293806102) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707914) (lf 981868290979348504) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1026919682631049378) (lf 774711501327269928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036163) (lf 8560009900915381501960) (lf 14430036163) (lf 14430036163)) (node (lf 16040927431) (lf 7231979445490303877146) (lf 16040927431) (lf 16040927431))) (node (node (lf 7748434236364146507923) (lf 918833285130780683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204361715875) (lf 7822338316140471222316) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713499443340) (lf 6051198665889813790732) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 8191102056431446442020) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 125351037239307) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 8412634131997808754742) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 8781442889593360089100) (lf 117112082825364) (lf 117112082825364)) (node (lf 3522845) (lf 7231979457584931782704) (lf 3522845) (lf 3522845)))) (node (node (node (lf 873787397950750854) (lf 3539301) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 53328528777241) (lf 7822176177757792567324) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 999917872384557144) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099727) (lf 7674638250666331865110) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 918820090991050763) (lf 1302673) (lf 1302673)) (node (lf 1384489) (lf 8043600163634562908200) (lf 1384489) (lf 1384489)) (node (lf 7047159877) (lf 8560036922513145774088) (lf 7047159877) (lf 7047159877)) (node (lf 860201) (lf 8781587012478017601562) (lf 860201) (lf 860201))) (node (node (lf 117108525703317) (lf 918834384642424843) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538393350157) (lf 8412697176895033917484) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 7453160222693544607756) (lf 16040730831) (lf 16040730831)) (node (lf 7986864223) (lf 7674701308757696561188) (lf 7986864223) (lf 7986864223))) (node (node (lf 50031738724379) (lf 8412417942723020161048) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557072917) (lf 8634103147273783115830) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631495) (lf 8191291194421656813580) (lf 122609976631495) (lf 122609976631495)) (node (lf 3440941) (lf 8560226095687728234544) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 6644129827) (lf 8043591149838238384156) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 7010429355525432049672) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8560181045397803286550) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3288473613) (lf 819747500486737960) (lf 3288473613) (lf 3288473613)) (node (lf 7046832169) (lf 8412670153098246389800) (lf 7046832169) (lf 7046832169)) (node (lf 113813212455107) (lf 7305766411889671651336) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 8560081971703559094304) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279781031942) (lf 1026922978950807610) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719399) (lf 8412553066105004310580) (lf 3288719399) (lf 3288719399)) (node (lf 14027440272) (lf 6272613637970259607564) (lf 14027440272) (lf 14027440272)) (node (lf 3178761) (lf 8560145025396877279270) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 7527046284777389129752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642841255) (lf 8412679180088710447180) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 6051252713483388846100) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522881) (lf 8560199081786545356862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 55528894341157) (lf 8043735265026314502172) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704884293) (lf 6272586614173472079880) (lf 5704884293) (lf 5704884293)) (node (lf 1876069) (lf 6272631660065350516762) (lf 1876069) (lf 1876069))) (node (node (lf 14027071633) (lf 918828891043889196) (lf 14027071633) (lf 14027071633)) (node (lf 1044928033423917192) (lf 7896017206044386557996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921925) (lf 8560181037701221892104) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 7674737335355692335136) (lf 7449747505) (lf 7449747505))) (node (node (lf 48929945346069) (lf 1026937272601968724) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226791) (lf 981883681256456244) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 7453232280287582666764) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 8560081977201117233194) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 6863008534118911098904) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1053958868151566420) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 7674638249566820237332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391821) (lf 7969930296323065118788) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 8781587038866296668234) (lf 548899)) (node (lf 12819112095) (lf 8043744270026546003992) (lf 12819112095) (lf 12819112095)) (node (lf 499757) (lf 909815093511405600) (lf 499757) (lf 499757)) (node (lf 6241755165) (lf 8781370837496880168982) (lf 6241755165) (lf 6241755165))) (node (node (lf 647185) (lf 1026904287253135384) (lf 647185) (lf 647185)) (node (lf 10846892702916925472774) (lf 6862999535715749363752) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973270597) (lf 7231862342004387381256) (lf 5973270597) (lf 5973270597)) (node (lf 16040878247) (lf 8191210137324945391642) (lf 16040878247) (lf 16040878247))) (node (node (lf 46731190542357) (lf 963869285364187188) (lf 46731190542357) (lf 46731190542357)) (node (lf 8633859947400709554314) (lf 8412634126500250615852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 7674611236765148987428) (lf 958565) (lf 958565))) (node (node (lf 119307280507017) (lf 128652189450336) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 954863183003811894) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 7969849200743446724620) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 8191210149419573297200) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 8412471988117571960860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015844126878) (lf 5682227753418909384712) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610177982622) (lf 7305766419586253045782) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 1433739) (lf 981870490002604060) (lf 1433739) (lf 1433739)) (node (lf 57727112241189) (lf 7822257249148155150376) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973352457) (lf 7453250292487068925960) (lf 5973352457) (lf 5973352457)) (node (lf 15638241449) (lf 8191093047033168429088) (lf 15638241449) (lf 15638241449))) (node (node (lf 954848893111279762) (lf 100064618610742) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11068316686594672459788) (lf 8634103141776224976940) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (node (lf 210014640652382) (lf 7969930278730879074340) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85232590957989897410068490) (lf 6715371531134182948888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148162708) (lf 954865382027067450) (lf 12148162708) (lf 12148162708)) (node (lf 999917878962176150) (lf 5682272796012252938260) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3424565) (lf 8781623053369664536624) (lf 3424565) (lf 3424565)))) (node (node (node (lf 756688309946753158) (lf 3187075) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15235063971) (lf 6863008536317934354460) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 5903633718300100444168) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 8781587010278994346006) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 5435957257) (lf 981877083783626763) (lf 5435957257) (lf 5435957257)) (node (lf 92919941079177) (lf 8412679160297501147176) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243971) (lf 8560145008904202862600) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 7453340377673756033056) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 118208171548823) (lf 981896874993221643) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 918833286473154612) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 7305631306099873546252) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 774702705234247704) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465887019174) (lf 8634058123372137234508) (lf 104465887019174) (lf 104465887019174)) (node (lf 119311441764505) (lf 7010483405318030360596) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260743) (lf 8781587032269226901566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217805837) (lf 702645106632753163) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517145063587) (lf 8043744272225569259548) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 7969687068957837836296) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 7010528444612839030810) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1543675923) (lf 963864887586111532) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 8633886968994110799916) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249052440094493458500) (lf 8560199052099731406856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 202317522141232) (lf 7969930276531855818784) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1677910025) (lf 117654187327499) (lf 1677910025) (lf 1677910025)) (node (lf 3288703017) (lf 1053941275965521972) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 7453250294686092181516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293463) (lf 7969849217236121141290) (lf 3293463) (lf 3293463))) (node (node (lf 87971467575436) (lf 8043600154838469885976) (lf 87971467575436) (lf 87971467575436)) (node (lf 11584834534455803985946) (lf 8634058128869695373398) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245001371) (lf 7305793440084505690132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391829) (lf 8560262135479863541828) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 8781623070961850581072) (lf 1335431)) (node (lf 14966579355) (lf 8412697165899917639704) (lf 14966579355) (lf 14966579355)) (node (lf 4094009373) (lf 936845487368699952) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 7453232285785140805654) (lf 6510338135) (lf 6510338135))) (node (node (lf 647179) (lf 774704907143184412) (lf 647179) (lf 647179)) (node (lf 100616656707747) (lf 8043591156435308150824) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047094343) (lf 8191093033839028895752) (lf 7047094343) (lf 7047094343)) (node (lf 130857454813350) (lf 7453376403172240179226) (lf 130857454813350) (lf 130857454813350))) (node (node (lf 83418980732527781374738436) (lf 98965106982964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417261) (lf 954857685445673004) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 7010555471708161441828) (lf 974903) (lf 974903))) (node (node (lf 119307817394313) (lf 6641530511643681980440) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282388643) (lf 963870382258569270) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 7453367388276404027404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260711) (lf 7674728336952530599984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 88521290514584) (lf 7822194192156302082076) (lf 88521290514584) (lf 88521290514584)) (node (lf 4228358193) (lf 6493884492663606050824) (lf 4228358193) (lf 4228358193)) (node (lf 53332690051161) (lf 8191210135125922136086) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 1695879) (lf 1695879)) (node (lf 2751782921) (lf 8412553059507934543912) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535097922191368) (lf 7010555456314998652936) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 61030076604459) (lf 7010528447911373914144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 1053942375476805643) (lf 1237015) (lf 1237015)) (node (lf 97318390243469) (lf 7896026217641687826484) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 7305604284502109274124) (lf 6510223437) (lf 6510223437)) (node (lf 3162371) (lf 7969786164642314584102) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 7895963151853741735960) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405351) (lf 1026922976333529146) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 7969669061156398088212) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 7969876249829001691198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 819740900531290140) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 6125039693076896153626) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 1026913083346157608) (lf 9731940489) (lf 9731940489)) (node (lf 128104447402121) (lf 8634058103580927934504) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314800843) (lf 7674728314962298044424) (lf 129207314800843) (lf 129207314800843)) (node (lf 909391) (lf 8560145022098342395936) (lf 909391) (lf 909391))) (node (node (lf 7895918115861830975622) (lf 112159514951756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449600047) (lf 8043735278220454035508) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 8781370831999322030092) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 8560226090190170095654) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 6862999526919656341528) (lf 18143888187405) (lf 18143888187405)) (node (lf 450613) (lf 8043744303011894837332) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 7969714097152671875092) (lf 1794139) (lf 1794139)) (node (lf 3424585) (lf 8781650082664010203198) (lf 3424585) (lf 3424585)))) (node (node (node (lf 95118293082253) (lf 774702701744422923) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436579) (lf 8634058096983858167836) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 6125039683181291503624) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603460) (lf 8191120065332397817882) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 10403094675) (lf 94564442800139) (lf 10403094675) (lf 10403094675)) (node (lf 90068884478223274941366282) (lf 7896026213243641315372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 8191327221019652587528) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 8781623044573571514400) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 119853210615819) (lf 2214797333) (lf 2214797333)) (node (lf 97318524526761) (lf 7896044233139708969014) (lf 97318524526761) (lf 97318524526761)) (node (lf 102762974726248130400518164) (lf 8781415867995595816972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244315) (lf 7969876238833885413418) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 7822257240352062128152) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 1026940568519573594) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 8781587009179482718228) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539285) (lf 8560199086184591867974) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 8191327255104513048646) (lf 286725)) (node (lf 4228112411) (lf 8412634115505134338072) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 1071933684980760588) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869901) (lf 7010483406417541988374) (lf 6241869901) (lf 6241869901))) (node (node (lf 918820095555379338) (lf 819738704393715736) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 810742502202319010) (lf 7822194198753371848744) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 7674566185375712411656) (lf 1630279) (lf 1630279)) (node (lf 16040927459) (lf 7674638252865355120666) (lf 16040927459) (lf 16040927459))) (node (node (lf 14161207443) (lf 819754097556504628) (lf 14161207443) (lf 14161207443)) (node (lf 129204227498147) (lf 837764095133827116) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 5534689831825006821388) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 7305658340891777351716) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1053962168901124186) (lf 5972959257) (lf 5972959257)) (node (lf 97318457376912) (lf 7896125297933001785398) (lf 97318457376912) (lf 97318457376912)) (node (lf 118761551708356) (lf 7674638245168773726220) (lf 118761551708356) (lf 118761551708356)) (node (lf 3391773) (lf 8560226092389193351210) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 6346436651858344083484) (lf 1318945) (lf 1318945)) (node (lf 516127) (lf 972891876573773904) (lf 516127) (lf 516127)) (node (lf 6376054863) (lf 7010555464011580047382) (lf 6376054863) (lf 6376054863))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282290339) (lf 7527091329569755938856) (lf 12282290339) (lf 12282290339)) (node (lf 5973352517) (lf 7674593206973476683784) (lf 5973352517) (lf 5973352517)) (node (lf 860261) (lf 7969930273233320935450) (lf 860261) (lf 860261))) (node (node (lf 117108525670547) (lf 1053941278180196404) (lf 117108525670547) (lf 117108525670547)) (node (lf 24741897609229) (lf 8412679162496524402732) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 5682272791614206427148) (lf 14027448523) (lf 14027448523)) (node (lf 958525) (lf 7969786163542802956324) (lf 958525) (lf 958525))) (node (node (lf 972865490711134344) (lf 7895909108658213191704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 8191264172823892541452) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309867) (lf 7969903263730184568880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 7527082315773431414812) (lf 2885984291) (lf 2885984291)) (node (lf 499745) (lf 5682263782215928414216) (lf 499745) (lf 499745)) (node (lf 53332689952801) (lf 8560172038198548529174) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187857) (lf 810740295393411083) (lf 1187857) (lf 1187857)) (node (lf 2751766537) (lf 7896161319033439420456) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 8191147077034557440008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 7674638256163890004000) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517438318590189256710) (lf 981886982677020730) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96768634421388) (lf 7822257255745224917044) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912791199888) (lf 8781343810401557757964) (lf 114912791199888) (lf 114912791199888)) (node (lf 3318163) (lf 7453340380972290916390) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 6641602569237720039448) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7986405415) (lf 8634031101774372962380) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348761) (lf 7305604288900155785236) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375425) (lf 7969885257028256448574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 55528357437477) (lf 7822338307344378200092) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 8191029983444245594120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 7453205266386399789082) (lf 1859747) (lf 1859747))) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 792726454291169416) (lf 6862999537914772619308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8634058123378647646346) (lf 7674737322161552801800) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407344681134) (lf 8191237162221244547104) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 18143619768341) (lf 1053954472319729740) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 963869282746941492) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 7969732107153134878732) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 7305703380186586021930) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736230924) (lf 810731502253277208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 434201) (lf 8412697198885266473044) (lf 434201) (lf 434201)) (node (lf 12765570287955625001034) (lf 7010555462912068419604) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260747) (lf 8781541999571487998020) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7969930299621600002122) (lf 548875)) (node (lf 6375858207) (lf 954846690329395224) (lf 6375858207) (lf 6375858207)) (node (lf 4094124077) (lf 765696606900404250) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 7969714098252183502870) (lf 6510321693) (lf 6510321693))) (node (node (lf 139275) (lf 83571944194072) (lf 139275) (lf 139275)) (node (lf 1026919682631073957) (lf 8412490009113151242280) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14430101703) (lf 6125057697579801018376) (lf 14430101703) (lf 14430101703)) (node (lf 16040927399) (lf 7453340374375221149722) (lf 16040927399) (lf 16040927399))) (node (node (lf 1220629) (lf 918833289358835764) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 7896125292435443646508) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968211596) (lf 6124985642184786214924) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859763) (lf 7010528450110397169700) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507029) (lf 125353654517856) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 8633995060882726027318) (lf 3959857203) (lf 3959857203)) (node (lf 118761551593620) (lf 7305766414088694906892) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178785) (lf 7453340386469849055280) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3359083) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 7895963154052764991516) (lf 6509830173) (lf 6509830173)) (node (lf 860289795624386718) (lf 1071978764957499486) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 7969786155846221561878) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1433745) (lf 954848892238331932) (lf 1433745) (lf 1433745)) (node (lf 26940786663461) (lf 819747497601056808) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973254153) (lf 6494019600652427411464) (lf 5973254153) (lf 5973254153)) (node (lf 1908965) (lf 8781650062872800903194) (lf 1908965) (lf 1908965))) (node (node (lf 117110136316053) (lf 963870384875814966) (lf 117110136316053) (lf 117110136316053)) (node (lf 11068316686594672508964) (lf 8634058105779951190060) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 13893198023) (lf 5903651734897633214476) (lf 13893198023) (lf 13893198023)) (node (lf 7986864191) (lf 7969849213937586257956) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738740763) (lf 8633778871607937433624) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025196665124454420) (lf 918836585008037946) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 8781587004781436207116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457325) (lf 8781587024572645507120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2751602697) (lf 3424627) (lf 2751602697) (lf 2751602697)) (node (lf 11208532131) (lf 810733701276532764) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 7674512142180183867400) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 8781541974282720559126) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5435957261) (lf 837761893560287243) (lf 5435957261) (lf 5435957261)) (node (lf 57727649128457) (lf 8634031081983163662376) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 7674701293364533772296) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 8781442900588476366880) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 87421443301523) (lf 1053944574500093963) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 8633913994989921583156) (lf 4228259887) (lf 4228259887)) (node (lf 14027423888) (lf 6493974566855176880140) (lf 14027423888) (lf 14027423888)) (node (lf 3211529) (lf 8781505954281794551846) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 7822194189957278826520) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841239) (lf 8634040108973627719756) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 6125039689778361270292) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 7969930293024530235454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 88253503491431971867082756) (lf 954848889352650780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778626117) (lf 7231817306008113594376) (lf 6778626117) (lf 6778626117)) (node (lf 57731139018789) (lf 6493992588950267789338) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 918828887084204043) (lf 14027202705) (lf 14027202705)) (node (lf 1044931881915957384) (lf 8043591158634331406380) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388921869) (lf 8781541966586139164680) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 7969885240535582031904) (lf 7047094321) (lf 7047094321))) (node (node (lf 18143619768329) (lf 1053958868151468043) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 8412697181293080428596) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 6494019602851450667020) (lf 51132995625029) (lf 51132995625029)) (node (lf 3211543) (lf 7305766430581369323562) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 7527091320773662916632) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 8634103163766457532500) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 7969786154746709934100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457357) (lf 8191291225207982391364) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 8781650089261079969866) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 963853889584152600) (lf 14966595743) (lf 14966595743)) (node (lf 499741) (lf 936836691275677728) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 6272631657866327261206) (lf 1826911) (lf 1826911))) (node (node (lf 90119) (lf 1053925882802143243) (lf 90119) (lf 90119)) (node (lf 10846928731713944436742) (lf 7527082322370501181480) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047012421) (lf 7305649318299359805448) (lf 7047012421) (lf 7047012421)) (node (lf 15235342503) (lf 8781505947684724785178) (lf 15235342503) (lf 15235342503))) (node (node (lf 46732801155093) (lf 963869285632622644) (lf 46732801155093) (lf 46732801155093)) (node (lf 8633913991695816810634) (lf 8633995055385167888428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 7969759141945038684196) (lf 958549) (lf 958549))) (node (node (lf 88520954912905) (lf 1053967666459263076) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8191210129628363997196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 8560145030894435418160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 1409392645) (lf 1409392645)) (node (lf 88521357631641) (lf 8633832917002489233436) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015575691422) (lf 5903588682303826657288) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610177917086) (lf 7453340372176197894166) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1695883) (lf 85768349646859) (lf 1695883) (lf 1695883)) (node (lf 3288670247) (lf 7896044225443127574568) (lf 3288670247) (lf 3288670247)) (node (lf 7047094281) (lf 7969759126551875895304) (lf 7047094281) (lf 7047094281)) (node (lf 1925227) (lf 7010510433512864399392) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 100062001020939) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318390292645) (lf 6863008549512073887796) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 6493947545257412608012) (lf 16040714439) (lf 16040714439)) (node (lf 210014640652350) (lf 8191291207615796346916) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87421711769747) (lf 6862945483724127797272) (lf 87421711769747) (lf 87421711769747)) (node (lf 99517749035156) (lf 8412670162993851039802) (lf 99517749035156) (lf 99517749035156)) (node (lf 972895731106496662) (lf 5903633724897170210836) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522869) (lf 8781650074967428808752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 83572548509830) (lf 3219847) (lf 83572548509830) (lf 83572548509830)) (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 6124994647185017716744) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 8781623039076013375510) (lf 1859683) (lf 1859683))) (node (node (lf 3288604689) (lf 981877087072370728) (lf 3288604689) (lf 3288604689)) (node (lf 128104447402149) (lf 8634040089182418419752) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 8781505937789120135176) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 7674701306558673305632) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 118209782161559) (lf 981896878281670732) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468971) (lf 8412634130898297126964) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 7453205258689818394636) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 8191246172719034187814) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477275) (lf 8412490000317058220056) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465887019158) (lf 1026932871938179148) (lf 104465887019158) (lf 104465887019158)) (node (lf 14564384921) (lf 7231844334202947633172) (lf 14564384921) (lf 14564384921)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511)))) (node (node (node (lf 80999653353768227677749252) (lf 702645114081869848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905424130211) (lf 963856088607408156) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747289283) (lf 8191047997842755108872) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604255219358924836) (lf 7305676349792728727578) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 6863008545114027376684) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249052440094493458444) (lf 7969930263337716285448) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 202317119488048) (lf 8191291205416773091360) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 48929945346057) (lf 1026938372113596502) (lf 48929945346057) (lf 48929945346057)) (node (lf 3288703017) (lf 8634103146174271488052) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 7969759128750899150860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326231) (lf 8191210146121038413866) (lf 3326231) (lf 3326231))) (node (node (lf 86321998758028) (lf 819738701508034584) (lf 86321998758028) (lf 86321998758028)) (node (lf 11584825526706189451290) (lf 1026938369496318038) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120410684874907) (lf 7674737328758622568468) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424597) (lf 8560289157077627813956) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 8560289163674697580624) (lf 1597575)) (node (lf 12819095703) (lf 8634058094784834912280) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 999895882152001584) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 7969741119849947774998) (lf 6510338127) (lf 6510338127))) (node (node (lf 385031) (lf 810733703893778460) (lf 385031) (lf 385031)) (node (lf 11342766243) (lf 810740298346299432) (lf 11342766243) (lf 11342766243)) (node (lf 5436399625) (lf 6494001586253917896712) (lf 5436399625) (lf 5436399625)) (node (lf 127558517047462) (lf 7674737332057157451802) (lf 127558517047462) (lf 127558517047462))) (node (node (lf 86321931657363) (lf 98965375418420) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7231916400593078714404) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 6715317487938654404632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388627) (lf 8412679167994082541622) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 7453376395475658784780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309863) (lf 7969876242132420296752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 88521290514576) (lf 774704904257503260) (lf 88521290514576) (lf 88521290514576)) (node (lf 516145) (lf 7453115184498247565320) (lf 516145) (lf 516145)) (node (lf 53332690051153) (lf 8560145016600784257046) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1433759) (lf 1053928081825431563) (lf 1433759) (lf 1433759)) (node (lf 7046766631) (lf 7822338313941447966760) (lf 7046766631) (lf 7046766631)) (node (lf 12101532535098593280008) (lf 7231916385199915925512) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1630363545429098570) (lf 8781415878990712094752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 30238247673875) (lf 918836583665713163) (lf 30238247673875) (lf 30238247673875)) (node (lf 792728653582860428) (lf 8043600170231632674868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 663629) (lf 7453178237092054122508) (lf 663629) (lf 663629)) (node (lf 3187075) (lf 8191147093527231856678) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 8043537104443686584344) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405335) (lf 7896161338824648720460) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348821) (lf 6051225691885624573972) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473723) (lf 8191237178713918963774) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 7305586267904576503816) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 6272613645666841002010) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 1053934680841994280) (lf 10805715085) (lf 10805715085)) (node (lf 97318121808009) (lf 1026913080728879144) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314768067) (lf 7969876220142187741192) (lf 129207314768067) (lf 129207314768067)) (node (lf 909359) (lf 8781505950983259668512) (lf 909359) (lf 909359))) (node (node (lf 7896026202252887867526) (lf 1026932871938015243) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879702699) (lf 954862083492184116) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 7010501415318493364236) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 8781623047872106397734) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477269) (lf 7527082313574408159256) (lf 33537319477269) (lf 33537319477269)) (node (lf 450601) (lf 963886874932985940) (lf 450601) (lf 450601)) (node (lf 52233044189259) (lf 6493992585651732906004) (lf 52233044189259) (lf 52233044189259)) (node (lf 3457353) (lf 8781695118660283990078) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112710479126669) (lf 774702708119928856) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517413531813) (lf 1026906483659112476) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366530) (lf 6493974564656153624584) (lf 116561924366530) (lf 116561924366530)) (node (lf 127558718603428) (lf 8560054946807259938842) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 12013707411) (lf 94567328907308) (lf 12013707411) (lf 12013707411)) (node (lf 90068884532267569981440010) (lf 8043600165833586163756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8560262102494514708488) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 8781650066171335786528) (lf 974947) (lf 974947))) (node (node (lf 1677893641) (lf 119856096346202) (lf 1677893641) (lf 1677893641)) (node (lf 97318390276241) (lf 8043618185729653817398) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307530437) (lf 7010555458514021908492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 7969885246033140170794) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 837753100017549336) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 1053962166686449754) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410617757850) (lf 8191327227616722354196) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359063) (lf 7969930297422576746566) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 8560262136579375169606) (lf 548869)) (node (lf 6375596059) (lf 8633995044390051610648) (lf 6375596059) (lf 6375596059)) (node (lf 855786745484361882) (lf 909808496441638932) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 7231844335302459260950) (lf 6241869853) (lf 6241869853))) (node (node (lf 918828891648401546) (lf 837753102903230488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1026915284316102818) (lf 7895981175048344272936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027664488512300269574) (lf 7969714090555602108424) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638225095) (lf 7969786158045244817434) (lf 15638225095) (lf 15638225095))) (node (node (lf 12013756563) (lf 837768490630152203) (lf 12013756563) (lf 12013756563)) (node (lf 129205167038635) (lf 8412553061706957799468) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 5682263784414951669772) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 7674593222366639472676) (lf 679987) (lf 679987))) (node (node (lf 5972893705) (lf 125351037239303) (lf 5972893705) (lf 5972893705)) (node (lf 97318323159184) (lf 8043699250522946633782) (lf 97318323159184) (lf 97318323159184)) (node (lf 118761551708308) (lf 7969786150348663422988) (lf 118761551708308) (lf 118761551708308)) (node (lf 3473693) (lf 8781587021274110623786) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 6641584557038233780252) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341815) (lf 999913474338046032) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 7231916392896497319958) (lf 6376054815) (lf 6376054815))) (node (node (lf 1187979) (lf 837755296490422283) (lf 1187979) (lf 1187979)) (node (lf 12282355879) (lf 7822239234749645635624) (lf 12282355879) (lf 12282355879)) (node (lf 7047094341) (lf 7969741112153366380552) (lf 7047094341) (lf 7047094341)) (node (lf 7047258153) (lf 8191291202118238208026) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136283283) (lf 837769590141796363) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538393350181) (lf 8634040091381441675308) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448519) (lf 6272568601973985820684) (lf 14027448519) (lf 14027448519)) (node (lf 761917) (lf 8191147092427720228900) (lf 761917) (lf 761917))) (node (node (lf 972865490711117960) (lf 8043483061248158040088) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557187621) (lf 1026920777310273590) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881943) (lf 8560199054298754662412) (lf 122610110881943) (lf 122610110881943)) (node (lf 3375405) (lf 7969930285327948841008) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 401441) (lf 5903624711100845686792) (lf 401441) (lf 401441)) (node (lf 53332555735073) (lf 7674737329858134196246) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1140957193) (lf 810740301231980584) (lf 1140957193) (lf 1140957193)) (node (lf 57727112224777) (lf 8043735271623384268840) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 8560081958509419560968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 7969786161343779700768) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546404981246148614) (lf 102263910301754) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 6051252709085342334988) (lf 114912791199888) (lf 114912791199888)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 6715389545532692463640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7986405399) (lf 8043744298613848326220) (lf 7986405399) (lf 7986405399)) (node (lf 5973401625) (lf 7674539170375017906196) (lf 5973401625) (lf 5973401625)) (node (lf 3408193) (lf 8191246185913173721150) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 55528894308389) (lf 918820092333621276) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 8559964864919107715080) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7674566195271317061658) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 1044931881915957412) (lf 7527082324569524437036) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8634058124478159274122) (lf 7969885227341442498568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449944145) (lf 8560172043696106668064) (lf 7449944145) (lf 7449944145))) (node (node (lf 13745439023113) (lf 963886877818667092) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 8412679166894570913844) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 8560027917512914272268) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7674638261661448142890) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 8412526029114077249560) (lf 88521223397525) (lf 88521223397525)) (node (lf 335897) (lf 8634058127770183745620) (lf 335897) (lf 335897)) (node (lf 12765570287955625000986) (lf 7231916391796985692180) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3342667) (lf 7674755369545411149892) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 8191291228506517274698) (lf 286739)) (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 4094124061) (lf 909811794976522266) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 8191075027137100775446) (lf 6241820749) (lf 6241820749))) (node (node (lf 253969) (lf 83569326358539) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 8633850937998068514856) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 6272631650169745866760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15637995687) (lf 7674701303260138422298) (lf 15637995687) (lf 15637995687))) (node (node (lf 46732801122323) (lf 954862086109429812) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167022243) (lf 8043699245025388494892) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305676355290286866468) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 128651921014880) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959873587) (lf 7896161326730020814902) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7453340366678639755276) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 7674701315354766327856) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 8043537106642709839900) (lf 2214797329) (lf 2214797329)) (node (lf 105015844192430) (lf 5460866824533992112136) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610177982670) (lf 8781442895090918227990) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1695889) (lf 963856087935844363) (lf 1695889) (lf 1695889)) (node (lf 2751782949) (lf 8412535045109425029160) (lf 2751782949) (lf 2751782949)) (node (lf 7046995977) (lf 7010528434717234380808) (lf 7046995977) (lf 7046995977)) (node (lf 15638241449) (lf 6493992592248802672672) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136348821) (lf 963870381587218443) (lf 117110136348821) (lf 117110136348821)) (node (lf 11068316686594672508940) (lf 1026915279752134700) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972619) (lf 6051225687487578062860) (lf 14966972619) (lf 14966972619)) (node (lf 7986733119) (lf 8191210142822503530532) (lf 7986733119) (lf 7986733119))) (node (node (lf 85231410240267290920763402) (lf 6346436649659320827928) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 8412634134196832010298) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 8781623033578455236620) (lf 122609976533143) (lf 122609976533143)) (node (lf 3506477) (lf 8191327243009885143088) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2751668233) (lf 3252619) (lf 2751668233) (lf 2751668233)) (node (lf 11476967587) (lf 8412526031313100505116) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 7969660047360073564168) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600452128) (lf 7969930271034297679894) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 2214731785) (lf 837761898996252712) (lf 2214731785) (lf 2214731785)) (node (lf 7046766601) (lf 8043744278822639026216) (lf 7046766601) (lf 7046766601)) (node (lf 129206509478091) (lf 7969849198544423469064) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 7231979448788838760480) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 100615582834835) (lf 1053944576715079738) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7010483400919983849484) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 7895981166252251250712) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 981896875395989580) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 6272613642368306118676) (lf 6510288921) (lf 6510288921)) (node (lf 3211591) (lf 8191291221909447508030) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 88255274414894044227608580) (lf 8412670146501176623132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6778691653) (lf 7305604282303086018568) (lf 6778691653) (lf 6778691653)) (node (lf 13134604255219359170628) (lf 7969741122048971030554) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 7674638256168252833928) (lf 918828891312324652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1044931881915941000) (lf 810742497369554988) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 42336231399437) (lf 7674755336560062316552) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522337872) (lf 8560181050895361425440) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 2214797335) (lf 981902372551442443) (lf 2214797335) (lf 2214797335)) (node (lf 16040583343) (lf 8634058110177997701172) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 7010528436916257636364) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7453340383171314171946) (lf 3227927) (lf 3227927))) (node (node (lf 720662262378037388) (lf 7822239225953552613400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455804051498) (lf 981902372954128470) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610245066955) (lf 8781442893991406600212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490125) (lf 8560226106682844512324) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 8191327260602071187536) (lf 1138823)) (node (lf 10671579287) (lf 8412679151501408124952) (lf 10671579287) (lf 10671579287)) (node (lf 4094074925) (lf 999887086058979360) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 7010510428015306260502) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 253963) (lf 756690501989793803) (lf 253963) (lf 253963)) (node (lf 10846928735012546469894) (lf 7822230227550390878248) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4765294601) (lf 7674584199774221926408) (lf 4765294601) (lf 4765294601)) (node (lf 16040648871) (lf 7674728324857902694426) (lf 16040648871) (lf 16040648871))) (node (node (lf 46732801187861) (lf 981883680853491723) (lf 46732801187861) (lf 46732801187861)) (node (lf 8633913990596238000266) (lf 7896161321232462676012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 8191120070829955956772) (lf 958517) (lf 958517))) (node (node (lf 119307817394325) (lf 6198808653873847435288) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170899) (lf 8634031089679745056822) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 8560145011103226118156) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 8781505959779352690736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 6641602571436743295004) (lf 88521223381137) (lf 88521223381137)) (node (lf 860289795624386718) (lf 6051162634893771505672) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122609909481630) (lf 7674701301061115166742) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 1302663) (lf 85771235885084) (lf 1302663) (lf 1302663)) (node (lf 26940786663433) (lf 8043618178033072422952) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159817) (lf 8191120055436793167880) (lf 7047159817) (lf 7047159817)) (node (lf 61030076801099) (lf 7969741125347505913888) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 954862087519248530) (lf 100064887046198) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318390292621) (lf 7527091336166825705524) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7010456379322219577356) (lf 16040845519) (lf 16040845519)) (node (lf 210014640521278) (lf 8191327236412815376420) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 102815008792731) (lf 7527028270378879615000) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148048020) (lf 8634031091878768312378) (lf 12148048020) (lf 12148048020)) (node (lf 999917878962077846) (lf 7010438369321756573716) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178809) (lf 7305793463174249873470) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92368641532038) (lf 3375485) (lf 92368641532038) (lf 92368641532038)) (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 6272568599774962565128) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 8781650060673777647638) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436088337) (lf 92368037216296) (lf 5436088337) (lf 5436088337)) (node (lf 97318121824393) (lf 981877084186689576) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416439491) (lf 7305793433487435923464) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7969849211738563002400) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 112159246516300) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243495) (lf 8633995059783214399540) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 7674566187574735667212) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 8560181054193896308774) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 8633850929201975492632) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617260679318) (lf 1053954470105055308) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564368537) (lf 7305631310497920057364) (lf 14564368537) (lf 14564368537)) (node (lf 3342663) (lf 8781623061066245931070) (lf 3342663) (lf 3342663)))) (node (node (node (lf 81000833945388945089052676) (lf 756688302966505483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413499043) (lf 981870487116922908) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 8559982879317617229832) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7674611231267590848538) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 7527091331768779194412) (lf 58827831861283) (lf 58827831861283)) (node (lf 12249052438445024641036) (lf 8191291192222633558024) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974965) (lf 8560226086891635212320) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 1053959967663112203) (lf 5972893719) (lf 5972893719)) (node (lf 401453) (lf 7527109351664846848054) (lf 401453) (lf 401453)) (node (lf 102762974708232082422267924) (lf 8191120057635816423436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162395) (lf 8560145027595900534826) (lf 3162395) (lf 3162395))) (node (node (lf 87971467526284) (lf 8412535036313332006936) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911276715) (lf 1053959967663194198) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244874) (lf 8781541973183208931348) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473749) (lf 7674755370644922777670) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 8781650092559614853200) (lf 1204363)) (node (lf 14966579351) (lf 1026904284635856920) (lf 14966579351) (lf 14966579351)) (node (lf 4228341815) (lf 1044931878425788464) (lf 4228341815) (lf 4228341815)) (node (lf 6510338079) (lf 8560036930209727168534) (lf 6510338079) (lf 6510338079))) (node (node (lf 385055) (lf 810733698323546123) (lf 385055) (lf 385055)) (node (lf 100617059377319) (lf 8412526037910170271784) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159879) (lf 7010510420318724866056) (lf 7047159879) (lf 7047159879)) (node (lf 130857454583974) (lf 8560181047596826542106) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 99516071190675) (lf 1026919680415924276) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538393350187) (lf 8634031084182186917932) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (node (lf 1908953) (lf 7305703376888051138596) (lf 1908953) (lf 1908953))) (node (node (lf 7969714099905612644488) (lf 6862891440528599253016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 8634040096878999814198) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 7674737324360576057356) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326247) (lf 7674737344151785357360) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 88521290481808) (lf 8412490002516081475612) (lf 88521290481808) (lf 88521290481808)) (node (lf 516129) (lf 7969624018563054534664) (lf 516129) (lf 516129)) (node (lf 53332690051105) (lf 8781505945485701529622) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1695903) (lf 1053928084040663068) (lf 1695903) (lf 1695903)) (node (lf 57727112241161) (lf 8043699242826365239336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 7305703361494888349704) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 7010555469509138186272) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 30238650343447) (lf 963872580610506763) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768634470564) (lf 819754094670823476) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223437) (lf 7674539165976971395084) (lf 6510223437) (lf 6510223437)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 756688306724732952) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309031) (lf 8043735291414593568844) (lf 4228309031) (lf 4228309031)) (node (lf 5973401685) (lf 6125012668180596998164) (lf 5973401685) (lf 5973401685)) (node (lf 3506491) (lf 8560172060188781084734) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 7822257242551085383708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 7453160220494521352200) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 6493974574551758274586) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 1053934681110429736) (lf 11879456909) (lf 11879456909)) (node (lf 128104984289445) (lf 1053934678895755304) (lf 128104984289445) (lf 128104984289445)) (node (lf 8043708269824413548682) (lf 8191237149027105013768) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 7305793446681575456800) (lf 7449960527) (lf 7449960527))) (node (node (lf 7896026205551489900678) (lf 1026932874555457612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 7305649320498383061004) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 8781650069469870669862) (lf 3211535) (lf 3211535))) (node (node (lf 85835946946058649289785356) (lf 7822230218754297856024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 450585) (lf 8412679184486756958292) (lf 450585) (lf 450585)) (node (lf 52233044189211) (lf 7010510426915794632724) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490121) (lf 7674737355146901635140) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552868493) (lf 810731505138958360) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692598437) (lf 1053928081825988636) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358017388738) (lf 7010483398720960593928) (lf 125358017388738) (lf 125358017388738)) (node (lf 1044961022799544484) (lf 8781415875692177211418) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 102816082665643) (lf 819749696624312364) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 8781623031379431981064) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 8781695102167609573408) (lf 974931) (lf 974931))) (node (node (lf 48929945329673) (lf 1026940568519524363) (lf 48929945329673) (lf 48929945329673)) (node (lf 797232803100295312) (lf 837769592691966006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530389) (lf 7231916387398939181068) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293467) (lf 8781541985277836836906) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 7822338305145354944536) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 8634103167064992415834) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 5903651740395191353366) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424599) (lf 8191291226307494019142) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p40656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a8d3c24d050d412e034904aa34b14cc350476381c64452052c7630149036628880d8a34703b48d0c5270185467e076919d8a52030a8cdc597178d44d689a8078a333108c529476f85c6015a029c18b00a51d8601d80a500761d743b08853109e1d2c3b7805102860aac1dc82a8a32f01848a151958ef21f3a8bec45122f9446e88d80a4a1ef0d4487b519381da463a8c8c7cf0fc321543f0518f80d20d7406144e380d6138a8c6c1d310e94476052911d0289462e06f918889cf01ac2735189808e0d7c0615185840a017c8c251878792441a8c2c0f723070f248a15181815e0e1287ed0fd01491d9e3b380a4a2ff00ec0b68144a2fb1aec264517b8eba02928bcd0f9052545de0b991069097216c425870895471084551517580760ac40188050a24f05b406782b70696441e01d9127101e1e74148800f000a441a893c03b0ea61dcc893511ba2360a5a8b9c31b06fd45c688f877aa21b0054052910d0e7d1e9640787a4a2df03042a5516d808a087c2d3815aa2d7093c1a047d78f861f5a8b4c80f0efd44d689a80a4a2cf0ce43b4c24f05091d7e3af80a482331da408c5165849a0a123a7c74f0eb10be61f682f8a2c718042aa86170bcd43be02390eea2c308648afc3610865457643487bb90b61eea8adc04301ca015a041c06501be0cec041515986be0aa28abc0ab016e014a8aac6d70d4143be1af90eea2a721a4402c85b10091d963b280a48fe7200440e886e8f73216c3f947498e921ee28a8c7190c361cda8a7c219086d01560218054a29b0e3c21383f0a207037488147698ed221543a6514b8a56030a8a4c5370c69451e06d91328f430bec052910d0f41451612382988f33213c3cc474f909e1d3a8a1c03d014a44740a540d981b202928a0c8670f7144fe075823e8eaf21543ab504d8e121ca48268848a27b1cdc432c729209a219289dd035104143fe38490ff104144b6030803f048e44b417d8797227321543d0511ba2361e6289bc03f225944d63ae88530ea944ce0328082a2631d8405247d1909e1f42897c79d101e1f52896c247052501560b18054a25711442cb8486a25305cc41c474381ee446239ec03d01a20b240b980a50eba1d8439e87430e961dbc893c0510006050a892c06b224714940615121a23a029288cd1190149447e427876ea23b1dbc88dc84f0ec144663b190930285440e03281ed01051dae429876aa1eb00f401880cf02da20e602880a521ea1d2a3bec8390ef91e568818794a22f080c0a1511580860152889c8530f29444602180528ef321543bc510f814a1de4886c8550ebd442e39e878d046543f687e87648393019c0e4510981f205623b8c77110721e6a883c14300a244163b5910390a61d2a880c78f10aa1da287fc8671091226e0e9889aa10701ac84150fd85221d163a2879ca1f721a4417c85b105d43e63ce80a50e8a1d920e6c067039943de1238290839b04040e650f590a61d72879c0ad086d43c6023836b21df0934154405980860162876c86d10831bc43a3c747108143ae03381cc886314cc31c442f886202f421750e984ae096438850e782aa0f5a872c07d0a19438e11b81f6a1c304a486fc39107654376110843321b7030431b50cb8e52193c86588588f8b421c01547498e921f1286cc64d0e2a154440b87f50ae9434e2ab85d121a5435e38d8736a1ab04a486850d3825e161a868c3930765433e32590cd8fe6432e42d8814a19308dc09581f0a18f155c2e990c58256161a861c393025a0eca426c84d0e111fd642887f4a183041c38850bf901620743df50bd8fe2200e4338802a17703a41bf47fd8b321fc443387fca1731004201839f06251ece42887b2a16f0d9c18850b586ca0c4a859c47b0a0542c626a8502a15f1ccc377854d90ca219c41d45438a8602bc2a650ad8e2a16fc2a88572a157009c23e50a984a2093c20250a788021014034824f06ce0c4a852c5af0b56042a851c04301ca0b74029506388b6418a850c06b0a5a116c273509fa13e3bb424d8ef2a13f12c424f8eeaa13b427467a849b19cd427684c8cf9093e339284dc0ab015e18d284cc4b1093233aa84bc04301c6065402a50958fa6424e41c8770a1231a1c388508f87260ec2846c0b5017600aa845c7130cea4226394882510a22172843c25104a61c42842c0490a5a123a841c52f09cd41c602180eb20e1420629b80c2a0ff03fc2b4507d8e1616ca83dc2150c6141e6013845708b204dc83bc3af0e2141d630c864ea0e7038c021907183360152120c0f9026508ee12080ab047541be294854aa0db02f411e506b8086039416e8056a0d3010c1708056a0cf03a41c15065823e09dc015506380d614b426f50618a52152c0558634a0af085411c463380d6115482b462f8c6602fc317505f8a4e152a82ec04301ce015a82dc2150a5218d282cc04301ce015282bc4fb0a4a137a82ac527091d414e2b085630e1e0ec4828c27b0055413e30284c10bca1ca4401904d90ce215a825c3690629412612a8310a08f1304360482390b6208a822c32d20871ca43d6884310bd4106387903f85460f5a81ec70f042e08641ea503b8c0a13042f550398c02179a81bc0ff021207c281ac86710c940ce08481c6a063156c2ae802aa05f0ddc37a502d871e107c815c40907dd40a63008617204f15542f250258c1613ca811c3770659) (q (ReplayFast.packedGroup 6 0x1ee4411866f0e0615ca2f6c6210bd94a6e2ac858aa5330a0c1da529787260ed294ac081252706fc0fa528387224a0a948c849104e1b0a947c70b0cf6115c23e528d8aae161a945c39107694a260df928789aa17f2942c47b0d014a0e0aa83d4a5030c1c202527f8db21b0293ec65b0d9949ee21083f2a4f313542fb52778f12217293ac80f0fd149ce3dc861b24e32054325526f88ce1612936c1bf0bf149ae32f802aa4d318642f452678fea15d2932c3670865498e32f865d005538d63068e34a4c3203c42b525f8a72192a92ec5590bed48fe301923ea4b704bc1da525986ee0cba92bc11703c5495618386cea4a7202c2f552518cb619f21fac857071a45041fa524f860e0ffa926c30724970e4c1ff5249871a0fd2923c24f06254916031805d1e89490e09783b69e8b14fc27a4e3580be017420a822d03c1386e71a8e1b07863d12920c6570d8548fe2a985eaa29f0d9c1fd914ea47b1fb43c347d5807e1f543e887452262002c149523b80ca03740614e039c06080c91d4e039c0638041058e929c070824102820d1c0548ee10382051c7548e61a7835b1af948de10a80eb2339425601e859710be42540a55233806a00f4064923310b248d63b58754a467076c03a52318cc21b32065c0cb09de00e484e4e359c3638d2917c62b245b157c2fb522b842e04040e252298be240ca913c6610dc948961e081428eaf01d43ab8232a447041c1c981c4a41b039490652218cf211fa90fc15902c2169c0d3521d81f6083c0f381c4a4370a341438395076501e6066803909e201e20e4c1c5039204242fb50fd80be00fc1ab820521f948662c9814aa36f19a48db4ff99ff2145428f8ff69ff3403c2898ff88d231a44388521781d2058c11f521588be1174388521381d208fa908d17d08f9483e1098432a41b0b8c02b520b86c20e0a904c24322ea1e54148520787220ec2902c0ed0709480e022821d0185480619d8382a3ff087c0ac51fd86c60e0a8fdc5af0c6d47e632d867aa35301148d451f7818215128fac3ed040a06ba8f9c43323e310d41cc8404a3df0d84110919ea10308848404139826604e407e83b0a3db1b948f5c6610da547a607291148f1f03e40b047578eae1e3a8f3d17d09014796229848ea1030dbc84051e38cc21a728f0c771052d477e2948636a3bb14cc24751db8786445a8ecc38d07dd475e2788076a3ab00a414451d38c9208ca8e8d14110ad473e22985a5091d4736014847ea397421c14351c98b2e052a8e3c123238b09cc01551c3877210b28e0d087051546fe10e91af81f205628d1c36f086546161e190f70ee2445a3aec0db00ad1d6607b81fb0eb21d5488f875d028606bc1dc83eb085945fe2298480a2fb116422b8710a2f7037411f517980a2441488b514586de10d289ac0dd047906560718195222144b642e912b9036192a893c0eb0a89446e27990f58fde21723b0c0470ec1427602e9134a13300fc8bc5025807e446a811c1fd21e90be603082f890cf018c8be486386ae4612430c0412289217e28d912a90b71a8c84e485983fa46ba3b7c0490edd215602491a290a707f48bf485183fa449a427c35122592136259909880a300ec02846738e2619ca0d7c05f035d0a4601f829080f3017403c42fb80c20bea0d8c05f036106ce02f81b280eb017403a44c580c61312243c041090d0a5601f8294853300fc14c4293807e0a4a14bc03f052d052e01e814a828b00f40a24147807a051a0a4c03d0291050e01e81428987018c26144c780c6131a03bc05d00ed210e29f9024875b1c5c1d645778e2a15da2bdc7150af515e638a85788aeb1c542ba42fd80c20bf2264c063099115ce38a85729067104c81146758e2619d2337c7130cdd19c6389867080a70114029482d90a221323ffc8510ffd1f6e42887da904b2144412481d90b621623f5c85b0fd51ea642d87a88f0b216c3c24015909e00523e6c85322f51cee429873a8f971f343e547c18f9a1f023dac7cd0f691ec63e687b08f171f343c5481b903a206a405c81d1015200640e88008ff320743fc47ef903a1fba3efc81d0fbd1e2640e8788904f210c41947ed90861fb23eec8430fb9204642188268e13219c384480f90ce20b23e1c7c310211e4e40787928e7f215439f479190aa1e42394c8630e512176430872890b32164394485790ae1ca2424c85f0e511d0642e87288e13212438440158e82005239fc73f00291cee39d8014a1ef00fc87b511781ee00f488b5159808e456285ac069216942de03490b6a0ab012482a51bd81d641ba26fc06b09bd022e032808a810f019404342a9808e0aa2270c06b09c1139603584e4863301a418c431180d20c42189c06906250c560348314a09301a4824431780d20c5a0acc04502b1057e022815e82c301140b0408580ca0212044c06501110576022815c82b701140ad503380ce40ca0e3c067038d071603381c48397019c0e5448f8092123a842c45b210946ee0739068a373036c88a5109842201140c49108a36f199c01547ad90861eb28dac65b0da545a615b9168a36718d431b91778abe17f28b4c0d122ed1e768b4879ca363080c885c3c3220d386e1df83c11c351f9e30d8b208eef1f0c3f3475d90a61dda06cc0d500c60364324910b0eb946be0798165028546b6033821b233d46ae013848080af010c02b51a98422) (ReplayFast.packedGroup 6 0x10c67d8c650b2a33a29ead3d9017202dc0248047008a010c9f085b727c633ec6328ca919d20f0c2ca93d512594f8e9ec93e1009202ec054854b202e12847ff53e1817602dc02480450c6e18d42af85b498a705dc62953df82de310a9eecc5302d2311a6dac18302fa05cc6da53db85321dc40a553d98e3e489a971d2e310254d9e2119366a44f02ec05c8049008e3d5634e92270d3d39260248047008a39241e18f54a7af02e405b8047008a4f561ec83d7073210ca9e9c7cb10e14f460b681791b714f3e19a837ea54f0a0c95383b0a79b011c022839107ad4f2e0228043279631840b78c84a797060c0b98e0aa793012402393c78cb21a729e2d38324e14f0e36486cb0d314f061a59098a21705cc88553bf820e03f40f853bd873210029ddc24327730d6414953b780d601a436b86bb129e198436a53b5817e02bc0c8823ea7671b843308698a76313fc22a84dea75f03d40eb81b08be317c487553ada1d20aa29d5c5e303654ea610180f702954e9e2b093a588c61c429d1c0a9014e4e8622a802aa73f06240ad539d86a20a629cdc20902954e66266922ea72f14c4362846309c14e5638086fd0bf217dc0d484bf07e24d4c35e53939092209c35e53918aae1c429c7c55b08fd4e36237938b8cae19ba9c4c21325fd4e1630c93850e061bfc35e9387a1f61cca9c2c61925d24dda9c1c6090b921a949c0c46f253915be381856f0ce54b5630492d4a6ff021c0f9537d89aa142a954d2a90cf54dee42487ed09f14afe36c8657257e1af29bcc397024e0ed29bbc6010c32179287ac6d9261a195c410880f0d79210e30590f510854dd60408340a3d701ac03491eaa6e70dc4378483f904a20fa9b8c06500d20d0a7a6c06500d20a0c1a14e3f9c7e0f0c7a6536f80d6019428453578c121c549ab536d84ca19d29b5c53d0ddd4da603580670bf54d9e71d83c31e914d96310861b12f94d8e29f912ca6c34c04326535fa06a1cd29aec4271ef14d6e38183b7021a15e29acc7f90ae54d5e1c78427265d4d0636b8734a6731c341d84d259b824ce41f68d24a66f04340fa4fdb9b96074c6854d2580ca019c69293389afb0c9418e8d7c9abb35741908f1a9e033c04131826b11b53c064638265123d3a5632b86709b8301a46e08e9503a6075c6e74e959b8201940348d0f03a2352a70acf0d1c2a0f247804e6d8b9624462a98574911301ac0338db2822339b4088887f022e2222088c11302222442736c8751142045445647fb8f6a1fea735c06500d2019c6978e6b064239b26d9c5590bf9349669883c91b6637fc0ed8d249d2700b40284e5b9cb64d0499b801f016205640b080b3085a3a4a342c6850e213a4e05a80b30162029c03580690baa4d0c31a823d23da1b447498e95116622dc45f86190db23f6a74ac1ab26ad3a4e035806900ce39cc7468e911d26398474a86430d76264a9abc97d130a1b641168edc9cb7108499b4d3180ca019c72d8dbf03b634c29aac8490e8e1bba9a9c8270f7921064208848a6a32124408866e9b83019403480671a6639740ed8dc0a4c3498435f534f90ca1cd2997c40d265d4d3642487470de54d2e13e8342a67301940338dc3a672370a6f8cdf103ae364a99cd3391ba6075c6a74dc39b86398208cc0c7023201429a4c54b0a114d1e30c85e6a68b3a4476b81d31b254d0e035806722ed4d060328067267e44240fa533f80ca019c0f9533780ca019c99b88a9267e44240f9533fa66e22a499ec06500ce07d299dc7471091499e9338740a54b4a942b94dc39b86076c69b533983a2074c6894d5983ae356299bc1cf125202c403580b3085a02d40538067047a251c8d9822d08463b642fd89458c32251299ad10502854cce565846d15794cc60aa8557212216d2997c2f310ae45041f7532d84b60974388532b8e22097420251918a321144243919109914ca628e8451090d4c9e07b911ca64b4b3c273532386ae083489853218562090c136417582ea052298fc21907f6071298ec0e92637084c061531981d24c5e10a80c2a62b0d7419a9311849e0c4279fc02725f240c40994cc7a622331c15d8f3ea627038c888531185960ad41648caaa6070114981530f8abe49b2986c6570ce54c2e97f80c300ce1012984c4ed09d63452983cd1d02ea3412982d1530bcd4c0e02485b68e9f03ac06e8d1a80eb1d3c03a53019036217297fc06906ce030a97ec0f301ee341a97dc10721d5447601e911ca5f3198c38852f7815e02b437252f5815e015a979c5a925e3085c0808160a24307f48908148a5df0fec85b52ed8d7e4bae20e82f107fd4ba6405886f1012209c36c86bd070f1bf43994381870e02b41c04f7985e61b647bc52e7810207da972c44525b94b8e81a8732a1b31c9c2de90d8a5c30f0470e52df8aa216f42ba52d58aa24b5296ec7270b7a4b6e30d915125b3193496bc81b10dd4b562de91510aea1fd443552d38846435a968c12907654b3e2af85f8a59b03ec0e252cb8db21cd2964c41d22a14b1e385867aa58b0d9c21a52c38ab21612960c5d1254149ee204927aa57f19bc418c82510614af60408344a5774a942bd52b9a4ee38d295bc26107614ad638b8848a56713f42a152b18d4a4abe42492ad8e8e1bd2955c0e1010d4aa622a847ca54f1c3434052a58ff22172951c6190c021932950c5590b0d4a7e1c98404a53b))) (q (ReplayFast.packedGroup 6 0xaaa92c0bf0869523e208948eaa47009c27355218c362fc2a8fc6a52115547688a82ecaa3715043295519817e0562a8bc35d063154560128027063203042735513817a02fca75551186ce543e10c8432aa1b2014938550b804e04d2a84c4091691541e1f18adaaa0b009487554f5803a53d2a81c561005554063a088250fea53fe2e4846f0af615cc1d5856ea9fb1c6c2118734a9f70ff438854f9846a030aa7bc237026953d605d84e69487104452154f3a17e48faa78c7f9105153be298836929d553b612e824f0cf953ae18c802909cd534e5ad94d316c153a610b94e78202071aa72c4231685538e075854aa9c314c437254df8d5a4fda93bc22d24ee0792a6ec6b304fe1a0aa05c6ad2815536e2a09300a9b320bca6bc83d0ddd53562a086eea9a74e145ae54d185da0cd417554cf88de422aa66c2890689532e30c861b17b5532623080270b724e9c1cc8158a98f154c9bb54c58ae61664248864aa98717242df8b64a98300ac1d0885b8ac61c42426c85b109942f62a990bd247d52fe9bb90bda17a15caa5ec803102552eea2b81a4a973006c05c8318a96f0f8c56654b5817a08faa59c24f0d0152c68a892d727cd52be23790aca95b123c35054ab87b62ea2a54c7192279529e1eb8434a94b45445b454a3a4fe1b64a50c82710da1cd2a4fc6af0709448601e9120a93b16ec390549b845a4c02418c8310ce15266237930ca92f0f8c56554958822105452354938e2651faa48c6a52719523e20a8a50a91b1504957548b8d4a19ba44ec411082a2272a44c5c317bd521e2e18be0a90b08c44cd548384aa0d9418c4dd19ba210f46e95481815a02ac18c8025038937f6213914d22ba1cd26fccddb1bf219146fe43f588160fd2a3fc657252151f61b486e4948710542048a42a43f083c11e475781921d5a8d8c21f243d442e15d91b09afb0aec8854d5d9afa3572991c03f264542561059094a2d30d2c8b454018a7250029fac4a327e939b63018e6ca70b1b649c253ab840e4eaa90cc20b24314c860189320a3af03348eb531d86c24c72934c2150c6d489610492248bdb15542f648678c0249a217cc35305f1218628c886690bf0d5443040418082217a83ac60120e945961699164a8f7066c9895433843650caa0bc035282d4e7e108939ea8f308848a252df8c124b7a42cc03d10b11dbe072876ea493102c92445f1843617c29f1c5d127c548a610d9228a0930d94824546da8da021aa3bc4e309c200a4230926d062d51d618980c109c151ce0df85faa8e306fca37c5f90e1e1012924c05f00c24922a36c0ad015e0c4c01484e0a8d714dc1b480c2a39f14cc8e754698a7e192aa33c06312ee40a44c15465837e510a821d043065d518e1cc83d2a8c31c64399545f804a0a22a2ec70d0d391e5614b879500a1516e38783d6a8b30e4c20050ef85a243baa2bc15f0f1e069a044c0e10111515612182af0521514e29b82210c694e76123939c9cd31ee42ba4df188e64c326accdf11d2135066a08d591cd151460c08c42a403037c9005401893a506a9fbc6590d31216e9fb885a99fb101419a90a6909b4fdc67c884d19f94fdea0093f680eb00b403a44318b5610c2a27c675289b20fc37845f1821217c2a25c7710291512607c818b0265511e16f83350cf251161278286a88715642fc544184364b32a1fc71122fa50f6332802aa877114c82a5439880a10da85ac255216950de1ab83bf204901d6063807500a1506608485f521d53c1678282b7283150d60c180cf00a150ce29785f30c6950c633384d30d9928fea189433146e099c51f543384c609945275431944a28cc1358a26a85f087421a542d860e0cfa6ddd1710365313e62781731b7550ae208838b209950460229411092e127472154298c06154c2b95427902a194a9fec24327f94c069808652a84b176c3185423850a1a02a10c3b9229d35060ed81d11a81507e105941d8b2e0512a0dd41b095212bc800541b9fbe12d47f1541985623c7aa0bc1db019201daa0ac67b0e16162aa09cc81190a12446415411808a010c62d940f892231829fac49b27e950361e48850a817196433d540989fe0212a03c2f32059501602480450e1616e2a01c70f0b715006250849d094640629ffc247213144de1a89136a4130ac490453fd855a4f029dec1bf27794fee3018910a7f33b7c24e8ee0a7ef4fdc25984b5200d4fde7fe84b720014fd624a8cdaa7e7196433e53f18e1616d29f7c7e10f2d4fb61ab9186a7d700b441c4e63801a121a6a9d3eb1cc6075c6a953eb83b6074469d53e18ed6050a9eac4d50d994c9e040850c98d3080c9934c359866311c61781d3188930ce6198c3503ae31a2619c1db03a230ca886c26b0ce939262a0893299f733ec38f93d5221a39229ecd03525a5443605b80a902c608fc9ec910d02de4f829f4c7b9102a4f9e304864ca7c30124022804318ce126c62e53d98092011425a849d1c9605b4777510d8092010c645849b190539269ea93d919f602ec05b86370baa392209fc601227904f609f813d22194f660248043200a402c25a8ce8a00b127424d8d009c9315044464cfb9c924f54024804327c233ec24e90049e7315442b94e49a7aa012402293e10b6e4f5c72484b327b1392649684991c913c1678282c31e714f9615682b119854f8e02480450aae16d29ecc049008a) (q (ReplayFast.packedGroup 6 0x2e82a9bcb2906ee2fbc38c947f083a1cd44368747202b14f4379495b882e25e44be90b30a1614e40368957250a19ec13086a30dde20f43d483770665255e385865f0cba54dc2c545dfac72579c2ef847b0a86255c20b88f911fa2c44ab084c10a7a2c8c310900e92af177c23d96390e2e1b6480a884910ae209c81a8803208e255c4ad95612c79405636c847b0c0a255c4ad90152ac311e42ab85d1251a049432c802b073e1c422efd6392bce177cab08727082e2c44b1a84c12c55558638b86d92ac2212442b8827206a200c82396352c7b2f24a30c62128c1411e36c84c1208e584c35e82f1083a1c0c20181a9207558eea7e8b88aac31b643029635202b2f243108bc90e321ccc436874716220ddc37886a307ca587450145df8e2e1044859850b01c2178429c86d92c76177c42487470dde1a8c751c67b2ac21a0a2f0c52b0a95177e2f090150bbe3a8a2f0c5dd0bc23ab2b1dc1eb258f16342c5871f258d58e638b8b3117fa105ca05847b08f22f5c302853d10921d1c4c9898f06ee40bc37986a30d561b5c56f86590d360a7401590312c6f0e8438856358aae17442c256338d3a1a6cb18c535091d588605e8221217157deafb95fd2c4158be1ed8b90ac43428432c86ad2c4158b620e947eabef5194af3d0a12bce570e23d95c30cf61c7ca9f85850b1a14340f595f6ab67180442b88031092209c30c886726ee06a438186ff0d8644f417895b2ac572c8cb14c5550c424ba42f25625ac4a2e82b13cba10c0a2e22ae1c70b2b85589636c927f2c261af4178841d0e06100cb11c1a90bd55886a6f869d0a620db43725617a4fe584c178841d2af2585aa99c5552a65587e356961d8bae1c82b0dc6d90e321cd2b0cc3db07ca27d2b0bc423174217b45cd561588f6502aaefc5d72bbd584e36c86bd0f931bf439a47ab86ee1eac3e4883306660bc403683ff03ee10741128448ac231a8ca4e560f883a518a99bc7170e8221243d987ad075a0cc40369336ac1b1754a95560b8d461c82b04d49d2b05581e0df930f28e2134426685f9216a51f438594acac0b0bc441956038d661c829f4c5bd27d158061bb86f2abff14f427a55fda8e2558c533547f873251faafdc5410de557e6304860117cd57de385870f2beb429c34055f384d6422aaf8d10d104620f481755ef80560e7ca1f55ed86ee08a475755eb8a82192aaf4c45509c9579e271853129bd57562ab95d4ab8711ec2c594f50e1a197c23195c109ce03ec05f85252b86071aaf2c6a30cf5578e0ac85b8abc3182c3008bd294f718343008a7aabbf04ac2c652c9a06a4b22a4dc60d2935548630c9520abbb182c3008bd0abb7108c8a855d980ae0692aebc26b04ce2a2aaeac5d10b61574e3d98705075951fea3f83feaba3186496955cf8cca1c42ae6c4352171572e06f9132ab932d4c3028b6aab6b1c2cada5575873255d407d8404ab8f104c57755c588265592ae1c06b0056115428681eb0b155706202840106ce0c4aadfcb6d0c022dc2aded5bd149a181c5b555bd8c02183452555bb974e18045d155b984d62a22adbc399272156d615286a0ab67107420155b1896212ac24f8fdeab5f18845fa55ad8e1a0ffaad1c7b3104a0eb4ad18672ab4f1564ad355ab8cbe09d433e55a988da4c32ad3c5852b4b115423f55a388ce04342c555a1ab422d4c3098a4cab43182c3068a44ab3f0e6438854b3a9660c4aacecb910c022e4aacdcb190c022c6a535ca6b0c02181c5364a6b97c6183453555998732101aacbc3db172556561ed8ba4ab2711bc9acd38d26b220a2a64c461299128de20a8413146d56263089588a99353242ea85b0a967197ca5955918caa19eaac7c6030c122ff2ac6c5c908de15caac5c10d07595626301860914ed561e22a8480ab0b10fc32655838aa64a92a31c2a328c555de20b9576ab030ea4826557f88262172abec6030c122daaabdc6030c1e18245e755798352100aabbc26b2a8955d61cc84052a8e071aab9c389080947c60e391f1080549061789240aae3531442e5551aaa220a2ab7c61b0e6555b63048a5aaad70f74550526ba4d619f2ab4c3e51421559e1f28a0eaacb08c498054c5903620043fc87190aa2186ca625563aa9e13340df94710bf21c2c38790a708021a041b384ff062607cca7b801b2711558638690a6aabf0e641eb54b18c3652c2aaec5f50e214a9638a92a4aab7107489e54f780fa07cca7b81f4aab30f8c547555782aa16caaaac26b2931529e1f18a8ca8ff42d4a315477845a08a44f2546da87a1c426f8c4730e2a21743a0947f0fde209427b83251be14e9623093a494cf299ca3690b500d651dc0df930f03e6030405f84d7211a07d485c825b273e529aa3ac26b1be1299e012802728e92996533955514ca182c53655558c1a184c5e04a678c1e18243088a66aaa7108c5c955518ff215eaaa7c567038617e29f4c61b27d24b7aaa6c39925f1552e30d9360aa93116c29684e0a3e3071c8f85547873210ac1ff55458cae550e8448670a727195c9c955419a6e35143988d429b6336b46c586ed1b6154fe27d85250b0a156c2ac84e6aa7b14942a554eb815a02bca75553b845a08a450f553980d640c42c2858708aa54de092802aaa6b06ec0fa55338c421792a98c86f22a154be38c8621227954b696b864aaa571ac4390552989ce149428655278242) (ReplayFast.packedGroup 6 0x69c08a89bf06e6274a35bc6b7285517ae0df84110352019c38b8bfd1662263c2a9968106ee2074394885d107a1ec440585eb097e57dc36b83e307b61ab434d8adf05462ea2afbc6f30de214e435185090cfa01b4130833292d34bac208871706562c6c5f595f706ee1b6499d8968a5d706fc97586032b1e1b64b158577837e5a94a4e8576ad4b1acc1f18ad68aef019c0df89792d022ca41bb86ad0cf619f42bb84770fee59443a382750de21aac56b4577873206fc4bc81bb00ce0cacacf854f0cf619f423384770aee59442b48115049a439c50c52eb837e0cac58d8beb2bee0ddc36c8969107640d4a7e959d07324bac9764969865625a40dd80670de61bc429c86a30a0611dcb529650a5db20f441d882f206a1ccc39c86fd25d94bae1cc832b17d61b644b481bf17c606ec03385dd0c422f74a02959f0ac2594497586f10d465a9693582750d562b22975c83d107620bc81a927f25d6584ab51c60b0c122d3ab50c6d90e361ccab4fc6d92d3b20744348732ad3721a439c56998a5e1382a59d4b308095a5e23590acabfb06fcafe85faad2b157cb195693a5524a3c2fe569191de2b9ab43c405216a439ab33c6590cfd55ce1789572aaf755ecb4352718aa611ac29d9691285213043dc966724e15a46235853b0ae613cc3f687f6a97f154c26085c908d652fab47c4a70c9557d69a395830352119cb3b95f4ad1b154c81c54b3ab8200a4184847d29655a2e0f881f501ba021ab44c02908f95a1eb43860b0c022efab43cbc10c0a2f8ab42d677214e19f2b41c6590e214d1e2a99346ad03197c32e9650a15359dc33d867d08ee42a4b2856738d5e4f24b39867cacff1a7434d90a1091a47b2b3ec375255d59ee3b482852cf30e7c1ff55f7a86657daa02c1bb036e06fc033865f0cba4234a029650acef1c3432f95c0acb310042019659073e590ab3ac1352cb959ce13a9650ace312747d0562181625882b37c529099a140aab1d56328e559b62978636acd70ddc957534980ca01ac05380b52691596603380172ca942f630190bca9db53b4b21495592aa594400c85692cb12556012856912a959a6b2383feacbf006c12f8309018559664aa95ef211a011c02480b90dca1a82b21d65f2ca158a603380212b81558607590e4a9eb1804ae1500d815202eca7a85df8a96140a195cfa9065611ec2a184792ac213942ef96290aae431c2e893e312aa5944b348925121a21fc48c85410b9e13048065629865611ec2a1956108f2177c31796292166150467d8c272c86254480b857d0b064cf44aa9650ac87595c09585d72c86161c0d4854f2cb22054327822503ee021c06d81a6acd3247448d9650aac31564a3281bf0bfa14bcab056678c322dbaae1d1630c2e5432573c41315cd55962098aeca58f104c57552858c02192ca5e85e886570cac2ac888928ca06fc2fe96210a5e5592807c69d0d320a84372432b86563ea61c98957825e0eca195c9572bbe58d42ef9629065625462e785c313c10cae94285df2c6a255cb1490b32cae577c4a885430a823fb43258c27092a12bc40a8fff19ee207483191b9222a03948078dab1f5213bc1958ae6a50b177cb1a89572c5242cc4a885430d5a150480e501f8a821b6480f90b38c3618645b14957ab864b1c859850b250a01f42c2854b0e3e02ec4ab867aa80b18d4a02566588262bcab14cb6b16ca2d4c5b995c9098258a2b31c4c12b6559862098a80acbf02e4189565da2f61004b2dc21303e14a16385870f0ab64a1485381eb2a515966402881d08262bcc573903b15d9595e305860116a15956200840300d2591ab29c06700d2100a99fc0a7016208fc99f5651ac8e00acb27c1bb2b815936b268fcf0c923b62b26c6430c823b52b25c6451f4d592676b8fcd0c8a3f52b23c39f074200aa4abc65d12ae0194a945519a142138ca8c85b8ac8b1504817517b83e245ec0fa5643825607d48648086aa5354a428556418a1658fe070854aa2030d74189411b82364404119563d9742589c5c4963790ae200c81d45df8bbe15640df85fd28ca14bcab088892c425596b1a8636a6c7182c9b1556188f6115427049518c5e5584b1a45df8bbe2544ab0c4790c5e155c30a8cfb0ba2161c0928955005642344b0c0b10c6925561cf865f0e2125462ef96350c5d23be260938491d7185ca8690288e8700f43a145dfa81611ec2ef871712c2150c475841111de14ec30588490e8e254436c96110ddd2546477853b11de182c424874708f2119c9bd930100da08940f981f700ce06ec2c086d90dde1a8c9e495ee91df11e423d895112aa55842a08bc70c36170c80b857d0cb258dcaf748eb88f61c5c30086192aca105c9c286d9098223bc47595610a822c3438c85c32a5a1ccaab2c6190c02212442b8827206a200cb1e512b8c36170c9b049818b9e55924b0d40b08f6177c38b95e112c22f4c5968981130a558429f841717e6217430d85c32255258623387170c32104442b885d1006206c4b0853b26f6432c036822503e606a42f386ff12cb10fc89e496188f625944b085412ac2192c2e18bccac7b1b6439987390dfa58e637f841d0d7e40e4abcc2f12af1579e2dd8a018d5a1c824becbc7218e28024adc2a30cb21abc34d45dfac72177c4be89790db2256c23d8bcf2ac258f24adc6d91652579c4ad8bcf2c6a58f6a9b962b87b6)))) (q (q (ReplayFast.packedGroup 6 0x4bacae056ad8a5e18c2b55c41316555aa650b83df17395a9e29893a509cd53c62bc94f1271536ce0df8db2ad4b2dbc1f28a1c8fbf20a43ef84bca483098484750bd898211cca1490bd0fee06a4413924108095a4e56583e7141d5a3e1f28b62ad130f6c5c756858e3a4132abbc7132aed59feae08405004a00a42b4932cacf71c4caa25677a9e219d2b21c10d0b7615d2afec5b30b6a14cc31a54238a7a13ca854c13503e123e61b693ac865702bc31b401b803606fc19596432152590c00d81bf2cee0cacafe962111f24b14387839f074217f429784e10c6e1154b4581350baa1c843599422ac87006cb04c1bf100d57d62b09050ab8b04140ae55c3ac12192aa76c7150b965712a69c0eb047e152605f8548a69b0a048475285883a0bc4925527186ee104c9a6504f8826172c810503b8a5e138a806c5610e212efe29284e2969f12fc2338502822b06a408a4b0b8826534a00dc6ad003521061bb8840921f14f4b35480787260456853908e80370454195801b2692403423b8807121e2dcc5ae8aef12362dacae387152afa40ec42b881d0e5206a4401883d0f6248fc25f96a4921f006c9a4900d08ee201c08a832b16162ba45b08b5b121e150436c83770c32591c97686f29617006c9a4900d08ee201c23381150e2a18245858b6f15da55942a094d2961718242a985c90ae61fc44018619268e33ec0d4903a900f53b41c9924b080a08640dd908f04f6590c828401ba09e0454195957b100e2d4c5e08b11179e0e4c00d87150aa6104cb3d8bc910ae06a43108ae79006179a403c32b2af6413c08a880716162efc5a7861921aa006c504841313fe18bc2ec823118564d82403c32b2af6413c08a8715100e2d4458784130036172442e94c5178d201e38a832b2af6413c08a85c9100e2b9c30c8857206a200c96995f507322cda403c32b2af60e4c86a801b2cf618bc2ec81a9100d40861189360900f172430c93472042201c40287f5102a5a3ca14504f822a0cac274927107264354b3d81a9003618bc2ec92852b862f7458d8beb17c6283431085550b8e104c615904eab8713a486a832b2af6570c594846b280a104cb4255c38aa611aca0290bd254a13042098b30a80b16fc2e68a14a50b13a4195811524e2006c1c9967b03524354abd967f2d1214ec50492852b8613045f0401b87260cacb3d81b7037658a4a0296932d4e006cb21d3cd2c854a1650494cb250928262e185cf14115a2619584e92af65a24b3f56a788fa414433f56938ac25a9ab21c3932c5200acb2180b9086a492ab44c6192ca159fe195811524e243542749689141659fc1ef8b90ad1313a4195811524e20e4cb3d81b703764354abd846b0a761724b49928f0a865a9c31785d902b65a247278feb202e11f42cb84531ff95a9ea028710ad271724b4252738b9249cc856568988262c82b42c715072621743fc857b2c0304341d9527189d255ec9388b7316ba2dacae3871510ae40d4401880f208d49c6274957b24e22dbc5768b5b2aca1c5429d94d3903a20f4b00527189d255ec9388b610982534a938c5c924e104561d28114ad0304d4b45565188d614ec2e490cf285158f640387f52851582640d88449d470de454449558a76260208ac32b0d5a04540df95fd0c2a33ec81d963c822b10443568115065658244aa96512af63a8ab2cc46b25493a8e38b8ea30db22074434883d29fa2bf45c383770a761bca751c71710ba202c40e88692cb256cc30c81a909823a8cb508b82acf759dcb4256738db253f2b00c6d92c01403680696810cf55966ad993470c3213049698b82ac131ab408a832b12aa1c5cafc881d10d25744b2c81a92b2a3a8eb048ea2aca34f2432c903b0cfa19ec9a481b708ee59ccb28967b049a451434d495586562554b3fc6592b3e0cac9474955873258a49e486590cfa19ec23b89552ce653b4b28967b049a10a4b3f56598e2e57e442e880b103a21a4ae893472b2957465f395d1172d4b1620292c5080158ee10995d8a9670ddc37848f9837e23e2975c0252ce923e6195839929651ade41e9644822b4bac20881150e2e1adc3569659103a217442b88691016203c47c832b2c7923e619586d92d1258ec82388f8ad1359dc1cc9685a14e5704b44867eacb30cacabd963dacee5a4aafbc3730de1558e5889047165152ae29e92aea153558c30a8cfb21514bae08a86ad1d465a1481d8477073202dc05c84352cb142a6356903ba69242a280ac37706f22a2a395c4d12c8d1ade08a94ab07321ab4b4245778b7e2fda08ac1bf03521c5c1958411022a55ec40e885d10ae21a4405880f0aee17ac35b83992d061ab494746b7882258ac38b885d101620744348553247e40ec2f3963d2c761cac35b496986ba0ffa2f5cbe3208e2f022bbc4110e2e55ec42e880b17d62ff42a985e729562cc438b841117ae0ddc40e883d073240545fe862117ee1b5c356968329be16843904115882206fc38b92eb12d217ac40e88690db204542bb88f9a9fa2e822bbc6d908221c5c42e880b0e521ec440e8869107a06a4033923f097e53f44998aff2d020ddcafb41158bd6104438b885d10161d043fa87290f62207441e81a900ce1b642bb8553247e12fc08a96a511f25a0433d960988ce5822b52c6d906ee1964afb41158d461acc38f86f10dde14e4281850908ce07ac0f4875d0af2) (q (ReplayFast.packedGroup 6 0x577c233948a8f571c4c20987ab0c02186440e885710d2200c8b193472072153c37f901f0e661b645f047ab86ee435400d95b30c125a3c3d594a90e321c6c5b18bdb2b2a56ea3d5d0d516de57e4135812b2bbe407c233870f0d4a1eaab47c61b2166532c5f9826b2bbe1b64233966f8d4a513aad9c4130e26207443495b325a656eeadd8bf317321b64a3f962f883a1ce2addc71922a21ccc20e86d928fe2e92ad9c713082621243d6881106ee186c8598bf304d61b64199930d272649c4ad1c06d08ce12fc2825595abbe21a4135846710464c3299bc3090352581c99b87e7139e18044e88b21165a08c42e287190db21ccc437881b2ae7150432849cf8fce4f4caac89cf164e08c436c955b10de206c2a09074aab74b4c39c962d15f5556638c9163101621bc96991510e66107436c94e5a8fe2c029e9c7e713a22c8459682310b8a1c6436c92e3a5c6193299bc713061206a4b038c2d0c02104c1bb863d266e2fcc50986d9295208c438d8b9928fe107439c93d308914cde31e83770c021c6499b96a529531b64399886d0e8e57ea99bc3930c8e255cafc464787260ddc20986d925da1ccc379886910e2191c942c7a90f960cc231ec3770c02186c31e8bf30db21bcc41e88470f521f2c60e4e57aab651fa616c41310ae200c40e88690f8e21243d68c1d25a60fdc8b190390dfe44f4399841d0db251fc5cf43f78826207443487c710921eb41fb823126c20cc42e2968e87ef284c1fb8a1c983b104c7af823106620f9485943f78e3230b2198c37708924a14920883286130c2472b90d52c0e18bc00d952106621c5c2088c1d16662cac1fb8b24a1931b6438c969c983b006cb0383091cae18bc86a952106621c5c20890c9183a56ec85c913d08462eaa864c717073251fc20290a72cfe10a417890b5025643241c183d703ea07c40c7806d05ca410c30091fd87c62b6285cc7172a423074add969e985b1b643994c1d8e321c6c5ce43f78e321b64300969c86632bc45b38b752b7e104c38c83770db21ccc434881d0e2a30746168b5f219247f2184ce572c0e18bc18483f7073251fc20290a72cfe107421482f1216a04acaef85d721920e0c1eb81f503e2119c390818f00da1a8c172833108225564389938b2d922084300903522a22c821fbd6070c5e395c184871307ee107420084030e1e0e24178901f0822108c85c8849104e4cdc58094a58db25b4299bc26b266d42e6304959c87ef581c3178e5706121c4c00d841121720fdca5283db2b2a2e7c30094a8a173581c3f390b90e1e407ca728601227a1c6438d8afaa9cb1f9c5908b190e32182489e4f178c12566a3f3c6190fcd0fde18484110e26435413590b90e1e0e241cf828b294a3cbc1fb8f1707b6539430095b3103a1aecb4d54e58cae1c4c5cc871922a244f443586092b4658baa52c6190c360f6c5cc50b9a58a08d40f8812b2cfd0c4e38d913c86131c4c86a90b306120e64a3f967f083a577c2eb94a508ce1c84351938b104240d436c8738861343548598309083a1004201839f06260d741b494e52db642e2184d0d5230a42cc38994a52172104c184870f227a407cb5f51858e321c6c59d50b98cae1c4c5768ae315d61c6c85c92d286135294ae08405258a0c2405580bf07061b94b6e50b98db21554434882f109655ccb68501f82563bf62eb85869caf006c72b96072d520e641c996b7267e0e7cb37841d080642e485a835d015a02f411f81f305165b6272bce572d520e4c1cc933f073e006c1458efd017a02ac1c191152da63ed635882ee9ebf186430d8a129dfb573405691151dfa100c85a835d2dad3bf61b583612dad395eb548393267e0e64b03862f2166395c20e840321720d741b494e508465b6c5714e57ac0e5aa41c98713294a42cc1d0839902ba4cfc317901f2b9a02b411f91150db21ce4434882f2da20bc4201836b06de0d847af8ead1cae340c77e8fb5056a060c8c2501fa94a18bc05e80ab017e152c372901eadbb42ccb6dc6d906ee3ed2b6cd1b92daf0b94b6956d583e245ec05e8213217159beb5b871708225884a9086012cdd5aa6b54932aa9435284b6856d387ca0f6c1f189b2ad53581c200965d2b8200a401285690b02101485a96d308565aa2b69d5c10052581c96280ab017e152c2738502ada3195c35f56cfa8fa52b2b54c15b07ad59bea5496a8ac430f9450d54a596de5294b32860110c9581e0df960714ce4d0c987855f0c5a18ac2fe932b2a9213841c9839907421154ae6968b2c6a02b409a80870baa07cc0c485b494cf06fcb66870f0ace101485a968b14ce588431b92c5015e021c1eb939f03e5581e0df960726864c3c2af86150bfa33ec268964726574cacae05607837e006cb6285590aca1204b0396212cde18dab03c1bf2c0e17eab3ac70f214e159c2ac908f2ce9299e0df8a670bf55b360df926d0bfa5884b3656cb8de61f2c3238448ad9342249c54331882e09ac88683312d8f1ec4415504388260ddc82156c5837e17f493684cd2c4218dab61c6090c022f92b60c8230e2e105c135881d1d2a57e2b5fc6090c022d6ab5ec26513615aee23a9646ab770f6cadd56b996562754300854113015ade5a083df13cd5ad641f86f4a78b15049e245058a721412b59c5410d4a4e0ca6b56b187b627ca3d5cbff165a19d420988250f555abe26685faa5d7) (ReplayFast.packedGroup 6 0x281411885c526c21c544ab8bc293972fc4a90871913962db438b913d083a108ca3f8ba293970e4c86a8a1b046217149b0871512ae2f92392c3270036104439287ab88262bc2392c7250229191e2ea87208c7b18044aa43f7898237c2193c71306120c9c31e860107ee186432387ab162a2bcc29f84112196207442b823110d2200c4eb92d3218e2c048218b1e8f571864300871308262074394885710d21ec440192d30f5609ac41982f112fa0e641f283e313f25834558497d8c3218041ff8405083a06a489e86ff20711eae30c86010826207440a83770f562d5a1fbc6010e2618641fb864715e62c9c2088719227a107421194e48c8f2c64208969087ef1864300871306ee104c1fb881d102a21a496986470f5714fc3259611255d191e5e68b8d2c5a454231ed60706120c9c31e858f0c8e182cb2b957b07ca25f2323c7130f562bb459684110c8d1eae389837708261eac5e9853f25611eae38984130c8f207441e86d9266d18f6b038309064e18f430595e1178e1b6438c861b0e6621b43a393368c7b1c4c31e87e716422bb4596871908225a7a31ec71308262074434863d0db22dbc5f9861b07b656ea31ec413103a21a493894fd0a7e56ec30d8bc687ef2c6420b9690864f1c4c184960721aa0454869957b29aa1864193957907ee2c544eb853f08e608c42e587ab20e90fde30c8393256d0c9e1c9871308262c6440e87290e821f1c3d887f5066208c45038a110aa611ccb008578822b4354184960707ee180430c81150c7a2c5459389d70a7e0c9caac463d8c32180436c93850982272c58682310b8a1c649714115a1aa0e4c08a8c2c87ef0fdc587860b27a50fde1fb860b2bc218f45e387190c8d0fde20983f7103a1ca43e387b1183920c629f93008f574334a1443278b8a192c0d4881325925162184c32700360c24b0387ab1cda175486396c325d6273c5788b33163a104436c8830939f18642ea8413250a2dd45f68717103a215c434880325a64d1c4e78baaa50b104c1bb86d910624a145af52eb96562ffc5b686d906ee104c942c717103a20f4b0586f09cdb1eac193801b2c0e2f6c9428b750e2e104473652858036581c19387ab06124cfc9428af10e2e1044b5c528580362f6c30086d90c3233ec2098831209e1744b1a84752c8e4bb4b059644a09f559c5af4bdb97b6286a3d5c32700360c24b0390d521a65b0c3d592850e2a4bac5998a230c32413a975d0d50726186436c883108264f9c4ea48318c321c5440e883110d20e1a942cb1d141e2fb41bb82310db24a14afd47abad862cac50d8be5082608c438a87aaa0874d1c4e7c1a92a0d0c9e3898309139e0c9c300861919f6410ca54890115e6104440e885710d2200c9698b01073255a458f93470352541c97554a9a0860c9c30c8cfb139e0c2436c8b190822238cb5994a896331804389881d10ae21a4401880f163152a636c841115d252a4b1a5043864e186430089cf0e260c24b03841306ee2074394885710d21ec43da8803101e4b4c58c8e6d218e52dc9a381a92a0e2d0c135883306660bc40369042aa0f0e64b4354b796c257441cc90e7054652da736c6190c02207443492d30e821fd442b880319f60c2499f95692a0e4d1c0d496d525d604341cc8e6d13f155a62ab85d12c6a4a3409284752bdd541eab48b609633186432b86d90e7258e43994327939e0c24b03832715da2cb436c83e513a2431cb598b18864f273c184960706ee0c9c2ea90c72b2a1824ac58b6f07b62e941cc90e70546541aacacb5b17ce1b6439086a30de25b0441e4327939e0c24b0383270c125a94ac5c4130e26556e424881129210c9eb52955b0ba258d423387210d460c9cb22555b94160f945ad49cf8612581c1c990d521a653543008619139e55e4aad89d727cf08c42e593e7102a1ee44028e6d268e04340d4965caab70c24869960721aa535430c89cf2ab655e61c98b1f256f1b649769336a1730de485c49cf8c0243541c987130826207439488570f8e1ec44018331044a08c495b89cf268d4ade3008a11270a4adc28254d5a9aa2c64596955b8db25acaa6ac71308265354304881d0e5221243e387b110220cc41189491143953565058be704621b6499b9285882620f49428846a95311d499b964725d920c630c8601103a215c4348803101e1ce49a386bf083a55e2193c83f27150c7e32b86f1063e0c9c41896d0a66f1a94a6a50b98d4e1bc2282c4bf06ee104c38987290f620ccc03688331092204498686bb08ce14149385043880a07d41c4958a964b155cb1a93e32d764caa4e7c1a9080a07cc178806d20851eae40e87290f8e1ec419843098f56006cb038309035254844e790d5266e42e4aac8b24a1734cdc300801b2a42104ca548bf916ce1b6438b90b9103a51fc434962ea953180438c9163101621bc42e87330e2e1b645ba5337803654845958bff17e22db420983770db21c6438b90b90e660e64a3f886910e24bb420e96cb1039273ea9093370c02273c61686f70df640e4405886f25a61ccc39b86d929171074a3f8baaa66f54845958a1b17fe2fc420982310db21c64399886910e21ea43e5833117b70f945b647ab861206a4b03933721aa1c4c3d587e717b61804aac8b2715d61b6420888652ab52f6e3f3871316422cb457687190cae1b64208873310d2208c40e86092b36))) (q (ReplayFast.packedGroup 6 0xe4c389841310ae21243a090351006203c40887f507620ecc130810d2a8a4c3435187210b762c0448885ea8b83173485e45058bba0c243958115140e14145778b290b822c6c86383e513a5170638986032ab514162ee83090e56195c08a8505218e155c2e89635267e161c2338b2503d61b6439086a327162084411880f107a1af437784bf0a721422282c9cf140e17041bb85050c061b645ae826b07162bcc564947f083a1ce430a886b16411416389884910221414135949116b917062e08603143517063898857206a170428249cf940e2dac13583770db22cac579838b15ae51fc20e87390c2a21ac58c49cb8ba21c82435c5d502aa4104aab45dd86121cac08a839321aa434cb14886b0bba2ca458d89d30c060e9a4bcc3b32c861c822eec97921a643541c985dd279a0ec41d982610a0a180c36c838b13962b222eec5dd24821416389850512fb1b649c94979a1aa0e4c4bc8a190db225f41d883b304c20e2c56b89cba38e1584aa6497d87be2e82435c72712fa272c2098b29074f154c1d345dd8c06273a1d3c6a508de17349ac438b8d4e0de4a268e9486131cac08a8309140e0e2c1d3947f083a1774ae4957b10d618145888bc904d61c64310873710d2208c98684672bbe0f94501486b87161cac08a83a7179e045436c95368bbb1c4c42488110bba54bc5918b65179217b613595a88bbb2dac594826b16024c321d3c1150e261cac1848a0707160e9c5958b0d10ae0f6c4018b8917361304a9943a796d62cfc5b295c9084654ba1c5c1150612281c39586570e2617b41c5839928fe1074511886b165a177459187190aaa188439b88691046212c1d386a51d29177613583770db22bcc39c85dd0c422c3c87a4b2d95de2d9431083770db24bb4593c6a50de12c56012964e9447281c3898857109221ac81a8811144654bc591826b261a2c3e23395df164d288eb0d8b64940f1044ae3486b96d62ca4596841104d60ddc36c8af28717195c3898a070e4e288c5778b2916462bfc36c855529fa0e2c4354a2386ee2cac36c8a2304d62bcca7e946117352bce32b886910da208c3d4882f0e8e4c3419986bd2b461bca511cb3f29fa21b43a383df0de22794351961c940f195c3898a2315de2ca45918a0715fd288e38984132afe215c4059035101e2c3cb0b4a078e321554a1545ed86121cac32b8713022a2bcc20985ed07120e6450d8a232afe215c503880b206a203c135850507b65892579c11515de2ca458d8b230822188457986030e32395a2f6c1150e560c242098b1528fe59fc20e81a9171a2eac3018bdd16ba2ccc310826b06ee1b6443492ed10461ea440286f3261a0cccad185ec97572f8c5968869104652425c6c4130e2655fc42b880b206a2cb45998553247e179c3108b6504d61412599d61b17b92cb6b0d8bee962b1c4c2098a1b144655fc42b880b206a203c5958b2d03522c52596c40505e25292595d62b16d52c9e1f28a14964328341f28b5c96332dac1f28a18962b48fc587c5050b8309acb398b3e86130e4c4ab8309072643543958713022a55ec2e0841307620984aa286a3141d17065948b110b822c6a403c62117910c261c989570e5604545878807061206a45948b1b15fe2c8c36c94fd0aa6180c3109304961f0e4c86a801b28fe10acb3f83b10376056c1eb91a705aa283e2ec87208613045439590d5100e06dc58a924b05e22c3c1848a0f0c06554a507c42317410c26507860317ba18841844b158c5e10d41b78361161e283c3018bdd0c425b6a587c41307261c4cabf884910ae202c41390350762098428296168b832c8c4e985c121792c361ed9626960311b45e74af395de2ca457f8b230822180c2a9838b0e81288eabe86032c55286eacb8b5c941f2e841ef8a18940f2dac59f8b652b8e2d742a996848e57281c1c3d30f0c2a33ec2af81bf26560e841cc83930c5618b48d993432b9a02b43958159141e2c941c3472b8abe06fc99593430baa1cacaa485b52d16021c0c481f2941f08fc8544a07940e1564b664a07940e0e940df96cd14ce1c2c38785672c52100420295c1214e107417890b529ee283cb2f84cd28e61854184c6d90611283e0df96cd0e1e101485a85650e1602fcb674a07837e0454b66870f0802101420e82f1140e43545b287190db25282503c1bf2cea5b324e7cb9307be28324e5c41313a525f62098b1a905b099cadc438b87161c7441647258b924f1231ec5d125190e1eaa485b50ba25a02193d2d90e6d0c26b6890fb0e71045600d960706120c9caee81150e4a272c31e8619070e23bc5ba8b330e2e207440a883d0a7e192cb08902e870f18645ec8b550e2e207442b88691006203c9698b8b073225f417886d9070e1afa31ec7251396577486a90d3139e18f438a86fb17da283c260823126ee201429d881520e918f6b31863d1445273e5028bc30b9e1864118871526c1272eaee8b2b17fe2f444e58b6d0e2e14fc58549cba1aa434c50d8be50e2a2552392d5dd08225aac2098af116262ccc86994bf16390456b03801b06120c9caee872513960454a9089cf140e1c5c4778b74940f2074b31886917f24b4ca459150939f2f2c5aa87190e2e44f420e842328fe2e2a08ac01b2c0e0c2419395dd0e4a18bc4e583932a42273c08a8715140e255c5f64a078982308c4ebd3a509c9273e86a83931796) (q (ReplayFast.packedGroup 6 0x108c2108af4aaff10841f855799952554aab4d17723be17eaab3c6090ca5558e05380b306fd556e32e955988ee19eaaaac123037a07d25fbc1bd17ed554e2af8710a3af03048eb554586ba0d8c367553786ba0c422a4c0ab0a9154ce10b815aaa33592c76351d7815e0dfa01cc03923ad541e1288284989f313c0be816918c553e610b810102b153de10c90eaa9cb00941424b05882e102c5824ff98a363fe28ecc40b23b1535e1b3831885f71aec17d54d588c2137aa5fc12f0b1652de38783b2a9530f5c1e9821d02b52f9632d8be4a943513442d95f4a93f1c2c2fe498f8156263aa45c6d70d9d51feb3685fca8eb06d40f88211021551be2cb8c68a8c31344281544d87221c42885c173221550f66608f9b092e3e7aa15c567037a50acb4c85fca85717dc2fc84e1037a42329f3c62d27a706e42fc53c9a48204940dd810b03e20644b2e530ba0a24b8c98553c599521c429d3d2e30e214e4e97192d0a6ef114c9714aa388462a8a9afd1b103394d667c88f2d063a3dca99cc3d7266f0414388532b815a02ac219530b82460eca982d00b200a4072976d3390cf94bae091802a8ed3196c36987690cf94b8e1ca8397005532a61cd8ca89e7b168c3884be597ca1b3a654c39d005515162948544859b4b8c79e82cd19514b8e15c82bf19894b660f481eb034d4b2630592c89847308c8bd52c98a76194a854d4cb21514ade21084090e6e45741f952b18ac60e7438852858b92170c5ac5241a06200ac0928586a477020428451f388422d228e3c129076d43ee38783d287eb1c5c1fa4b7b8842108c5bd50f593c618844f050bd887a10fc763502b884240aa854cbdd0c422f8a7afcf5f1432188450a4a098b922822567c61b0c322b3a764cec9087a111c76c4ec99f2610fc7644cc78812331a823c1b90bf9331e21083ef22ba1ce215eccc7059e0b2c15e8c9ca0875b4c54883df1361410607e80ff0e2139b605780bf047d395e356869c9be30e741e94c2d846e53e2611c21503e130760f9819703e9306e10a821b03e52fbe11f81ee97cb196c5f7867d04f209fc33d86d308aa14c40358c1b17ca196c37193c90e2200ac07e93bf020e07d42fc82152475306e22a853100d6137c9d8937506c60e1405480e900564b9c07d81f297df196c5f7867928152ffe60d92ae97f3011405b843307b12fde2b385f897e710845494bef868619f419f807b06c6527a5f2c06b0ace4f240154bd38cb60c1c3678bd3037e51bc201836f044247ca5e9c65b060e1b3c369853117a6137c22a940a97a7196c18386d300d61b3c040937509a60d0c1b1827f04f20e1405480e9005606ec0f94bd1a4da51cc5e6c56509c12f1e36c90ae9757105caf94b8dad122d62599c46f2d91286e2a9860314352cb67218c5b093a3902595c5b523fe16c2591c2f116452c960df85fc964712fc3614b21815a02ac21a4b198cae1af258ac6030c1e2e1a588c36108692c3e8e283b0961b15849d3846496031b643784af38d4a1bd2573c82329ad299e237966e94470dcc7924a1b95ce215a4e7c7190c4215549828732931f02bc31c49898c062e824bed03b2a3125e6302963692af1c44488c663287921ae332829d0d391fce0df84008e5711d42c5467380520a1a2f6c7f30b35179e08685e68bd7431c4f445e788ce16322eec43506de0dac34f45058db21a9c18f43f78ac24be21c3c6d92d4243ec35f432390065a3218fc713063e207442b9545107a203c378831d2da10c7e18f883d104620bc74a83232da10c269d1850c822b0f8c56e401b822a006c184898d1312581c5fd8387174e0e6458a83f717d214142ab943f2c6917069af883a8a0b0c2408a801b0732255c5b88c010db22cbc1bb8bf50c424bb437886a307ca1c842eb8a1e87ef045400d830918021b641cc8b2f06ee104c38a86030aa620743a0883d0fea1bc4351897916e20fdc1f287210baa287a1fbc6030e2a0c2408a801b0bce2fd21c3c309022a006c1c390d507be287a1c3c3db16e10c2608a830916620fdc5b9826b082e1c4c1c38bfd0bba2f5c302884910220f6c5d4850517d61704b1a95b708ce195433945e7a8fe1074a9745dd870e04541848b3107ee2dcc4c789930a0a2facab485c1822a0c2459883f716e60e1c2828beb06ee2ff4135841717ee1c6431083db175251fc20e873710d221c43d487cb0666112403683e5044a288409581f68a0b2ff413584170e26563c2a9885710920f6c40187ad175220cc1cc82f107fe101420e81a92a5e179c5fb83e507c61854510886b15bd0e1e282811506120e1c5fb81bf16620fdc5b9826b082e263c1bb96c50e321c3c2ac8567080a10041788367083a53dc19683db0f4e2ea481a842b0e6e4c2c30a96ae8a0b0e1c53343f78726255c18481152c122ff4598841321aa28841c9871317d6563c2a9881d10921d043e387ad0fea0cc41d9810d030a15d2184c5c10a0a0c243958713022a281c1fb85dd16522c44260860512f917762e885570b0e0494b1a90c7267e4f8c2ee95c92c320e64a1f45ddac6a119c3898857109240d4401880f10224c341358b6b208e2d4a1fbca070e2655ec42b90351006203cab18713140e55ec42488110bba17ac1fb955516a517ae5b59475179d17765e085ed16b9170628283090e5604541c990d521a617745948b1113a6170458d45ddaaf6) (ReplayFast.packedGroup 6 0x5d8e23a84d10a155d8632d8027060e0e8492a91b5080a14c40e184deaebf01a403591b4aebb0c1ca168bfd8686037c0424a7b94f629fc3038bfcaeb709f419f483f8d4a20fabacd749211d5d5e35090850d99509e9c19426aeab17cc83d5753953a2dc41328aeeabaf47542404263abae2cbc1318adca1ff43fc33757518e960142ba7c5010109539ea7392c4ae9b037c0fb574b8cc21b3aba4c307061e0a1aba3c37d06895abe1b896aeae7f1a84b9f83cb0e215b1e1798e952d8e20caba2c36b21e2095e154825707615d0e1328e94ae831694842573f86d64eb2b9ec4610bde139ab9dd04100555ce62ac85872e6f17f4a2085f6ab2f1034acb573586061012b99c28327e55cc613f867cae5f14f437a572d89523e72b27d64f00554c6629b9318ae570b1416496b5ad6a19d2a39c4d528e535d610d8d74ae53157ca6a57278aae5c960aa85b48bdb1c642f68736ae47154438c91510c3616f42f6411b81e607f408d47fd9e7215443fe5721884e0e3c1f7555daaba1012b8fc7150e2e277a955c4fd25555c7607d80ff0bf15c6e03483692d01584e1ab82969cfb018402f8e7ca3c70b4c12683d11bb70dac154486586d20c6235ecddb104e1af4b0986f910c9376e43688490dee1cd26ebc7150c2220726e2cdc51a2d36fe6df8d0c9b9b478c3724dc99a3a37240e98dda9b8b375c0e98dc49b7f36fc0e98dccae33030c01082a8ae1b00c4b86571786de1b920c2c16f0306061463156a5856e5a92185c6e306161b3ab8ad32d06215c4e67485e319c55c462ed81c6ae1f19e41454e0183fe3802b86c2c300a15c2e0828160ae13086c0e25707843e057a9efc17b044a36d49ef570580c2017c6995703804e11fab80c029004e0e8c8be4c7b878631eab7fc67b051159364f2861b13c1474e06b91d2ac935934b2456fd8cb21ab433e56fb84aa0d9415456f981f2455c0ac517ba2f608440f85533820254cab7bc0e3047d5bd60559114ade70b5c02b4013801a004c84c49a58c3608c411689a4adab1964b6a56f181f20572b77c12d076d5bb63069360add71c3433e56e98542030ab73d2e30056047c1d956e58cc6122c34e56e3825e437ab70c261240d5b7e38585f90bfa118cb4c56dd8e1e16cab6cc6d915ce3a5241fc53d08da1bbc41f866eadaf40c42c256d58d5e19f2b67c4dd0bed5abe32b8811104e5abc33854d9a9b21af2b66c22b081e4c02b65c0452caa040401556c588861bc2b60d2370a4e16c2186c30d05fe006a891c20f00ce03ac89156bb841e0712b5cc1eb038d5ade0348065067a230a85bc28521a242daa34c24d05514676073804304424672a08c3150622097436651c98416472291ad417246a21622a2c0e70a8933ee364947c97f3196c367491b8cc24952489c84d1226011c02283db125a0f5c387891a909b33ec426491b8172011c48d959f17f14c0e25f86cca2c7182ca344f438356458a70cc5510b3133ee30d8cfa98f70f047a14c55892e3fba4b8c7bb07dd24ce308857a9237011c02288d78e1a0f5a446c38d0e1121364268cfb0c2a02dc05480470086235c48d897126061754446817302de08fc63d48d7909a012402380450086315470c84a311ae387a48dc84d19f602e405b8049008e165c9eb8933078210d47a1484dad6e0f0c48d96b9111a02ec054854b11ae0124021801d109a50442eb8e570901246e9eb8933017202dc0248045077e10d471948d792361ac446b56b9a7ae0f7c49956b7a7ae24cab57d6d104c20bc419f4e578cb201240238e56a79b495418395ac92370f8c1ee891b279a24cab55d0df051145a61e191689ff318547fc55898102142a535d58914d528de2088a36a9df1b24a7752458c1649129cfc0f9273d3cfe0148f3e827b00f409e56a98e264d8288cc03d22314cc62e99330a25f4ca48978296ad4b1e6c3a880512d3f00141494c6980be31a2b4dc18d29f15a5e32592d70e6d5a46389881cad1f09f41d856898f725a1e3079696ad0b0e5c1d9568181d6452ab3fc2610ce959d620983770891564613e908ea6330d8c98c504d845a183432643a98e821fd42ba92a50752119cac8904cacdf186486b5663817a02fc37252ed85024bb2b2fc06500d6142ab2ec15727e1595e3049272ac9f32a442d564b829e0f5ab21c1552aae58f638783d4ac7311ec33d5637854658cab17c0db010d5726b2b95c8ac5b438c2fe50bda17a3e442238ed6a74302ac11b93a0ab07180cac1562b8e1a0f52b14c151086527ae21089eaac4f08842195625a41e0672b0dc5f70bfa48bc10d80c2a793591c9e45617a4ca084c10c81f2ac234cf4095933ea79340c49e4802aac13197c13c867cac0f03fc0fa54b5815a52d2b00c20f21d557ee0fb95f583e603ec09a55f3837a04740fa55e1873a43aaaefc02b03765952aeec56108c957461cc90e6ab9b2d74a148b6aab8f14ecae0c61b225956ee0f395b9a8b256ce10992c4ab5358f4a63558b83ee07cc091958aab470e4497c559785e60cb2572c40915c923ae30088eaab2b11e42ad858aab17019c0154f2180ce01a42024f119ac23c841908f10a23714ec304911aaa0b5414188487d90fa013c4614f0d9aba3d846b783291e194e8687581f2a1c701ac9d04f158252438a6bac221080135966b28f691b0e0c947924d659aca0c741948d749acb35941908f1495eb))))) (q (q (q (ReplayFast.packedGroup 6 0x102c20b88e88223056c1ea40179112005c0328023003e0084099958b026901be03780b500461a8c24781110c8e4cfa088c0b5004601bc24786a30c8e02d4011806f091e1a8c4e580b5004601bc24786a302ce044439082a30fc616a41ec411182ce02d4011806f091e07bc058801f02b204cc053823d016a01ac03386a30a9604448ca92ed23d645dc535813d10ea22b445f88bb074e22ca088c01f0266029c88a806500ce044416684b51a36371c6ec93d123190b3662486ed189907be35180a7222a059c0f780b5004601bc247854b23d601ac03280670a1245dc3f241ef8166029c3e78cae82cf007c09980a7016208f405a802300de123c05980210d4621f48ca82cd02b20aa4216816706fe3d3444c86a903dd0b361c887e307aa16a43904167816a008c037848f016602c4035801f0042019c35181590552059c17a869b236641f20b3c0b310fa4654058802105521f4c00f8133014e445411e80b5004601bc247806b00ca019c2d085a50bfe22640b382cd186622dc30c88b28fa721f400f8133014e02c411e80b300ca01a435188c312be029c059802106fe1f4c14386592ebe02d405980b1002e029c372869b21be5c6243ec01f026602c4053823d0166019403480210222230c1c287d306820a123e9c0a7222a0194034833d113621f43e988ee918702c4053823d00d237046e78875046222da44dc06900ca0cf40338c45188e24a444d8c2e827b02cc058843300ca019c09e4167857e059a44cc0b3016210b40328067113204f609e8dc28fa70c941908ddc8f9f09f41c1406f92724654461806f009602d405980b100d6019c35192ed0f9e0a8c21a8e5b23d646cc65786e5201e17ec13e90ef0e1616e4479894f0fa62402479c8f31282251c474861b2db523ce05980b1086a04f461c82f311fe23dc47e88f30e261024300952e987301a42518f6c986f1c3434c4c3185460bb24cac28b05d524e649c806e89f301cc27c4993a3da1b4209ec421027924e63518939016a029c01187210bae152c9a4847d130924e699f8938930b1a8c251941a927302c40538239003e04c40328067130a128c49c498591420f9443a48c3918601ba4b0c0b3014e0194034895f870a0d020ebcd4d03ae397a4a5cfdb1b79233e6a38e5903ae372a461c8cf0fc6230a454c0b301623c842194167803e04cc05880a704720194033894b016602c42168e5b1152229443a841f1c2e059c6ef48cf816202cc21a88c3816a02cc0588017014e01ac032802300d2019c8f6965523660e1436885fb06820b3c05380b3070a233c3e988c2929734c46df81d103ae352249ccd531b8924a60328069121b30e44868c37063a30ea486c321064a3242037c06f2ebe02d405988d18dca537a3e9c42100d20ddc7bc8f93132618644c2406f80de1f4c46841ef80ca019c0f78939117634944a548ef80ca01a46878d0b063a3442468c0a700ae019c05980b10d4610d400b80232caa396c05a806b236617ecb05934900d247b436880a700ca1f3c80782d70e1616e488a90730332307446886a512bd234646888bf116e23bc45948d1816602c421a806500ce370c5bd93651d911f963f28925123a2464477890c8fcb0f6c1f288848fa701bc3e986a305461f3a3f1c0b30162051421947d3814e015a0a2c3991e4104f6211892880e301ac03486d280df17740388145027604f465880b3016201ac03480670d461f3c17a86990e161c3433085b928720ee415187d300de33c42cb88d10d4e25d2037c06500b6019c3f186bb1882340c0378c788fc701a40338cad18d51f4e46f86a713291f3e05a80b31ea9177603580670bf602d4277c0b100d6019c8d942f5816a02cc035806923d905166588023028a0bd40388889092a120462d42f5827a02d405886a305ea4d0c31a42f783a608ca17ac0b5016201ac00f806702c218e41e8949f0d39051609e86a3028a02c42ee80b501660f447aa4145996201ac032802300ce31446188c6518be178c28f820708a2051426187e30fca1f443be8487275e164424a8c4318c6316c2c18480828b01ac62f80651862008c27484ef08fe316a09eccb1191e315a038c0b512c101be10180f708a214642cb85e3212a01048c887cf0fa61de43f09093275606c4261814505ea0bdc03780710279315e05a8023016602c400b806b00d2008403386a323da46ccb2a86990d3e17ec72d870b055216e465782d118ae33543748cba98af396c62b806b00ce2dec9b28cf118ea340c1f693b698af01ac034806718d632cc62b8cb701ee0f0484a4caf8166029c032806905de0d0c1c14c8f816a02cc05880a700d60194034802100ce1a8cacc971323d647b48d9838506820a1c6478caf196e1cc465c571385461a7494fc70d07a546560348067253d33b60209195275532b607b9095196d323e0328069067a323c353899511fe0bcc4a54c8f91be5adc17988ce987330e46478329195932c60338c6f00d232c40358ce3016a02cc05891ed236617ec67686d12e261aec4c257758052009c1d157738cb21a6435086af2df552e613e91c694c70d0c1a294b9231d297ebb98a630c12297abb9c60d0c222ecabb8c0272edf1594bb6c5fd2e1217dabb5c33706c2101410c80c2aed318343048a6ea57f14342848467097e4afabb3c12b25cd5d96bb283032cd15d9601581c32ca9) (q (ReplayFast.packedGroup 6 0x127c7594c458782341224fc49f1a2e5d448388d20893f05d4a2a8d132ea2348403780e3093e347c10a853323125dda24fc17528aa344c24f84ab8e62348a24fc69702e9063e16b977682eb3534ba88d21188a5d44690947b2ea234840ba849f1a2d05d6255852b0ec6063c682921902c616ec1558d0d2ea2348403790bb2876343c2c78c8f226e464c68881f902ea2152255d21905563434ba88d2100de010c69184ab20e634743b18163031e34141e1918d0962127c3cd8d1b1a2e424ca1d869b0b1e1c2c386814701e250fa255d7511a42345483984ab1a3951ee2588d1aa4335d44690947b1a3a12c482e8d1a991f5d44690806f01c6010c90c8c8f01855156071805705b63484a2a8d1720e3354c68d9071093e3472a2ac04301c6084c037836b0186149c68d84b11a9947868f08148a433084c63c50bb8a6a038c021806927120da468980c323520d5c10a820f1a0a347c1e492fd24321dcc3a294551a165ddc16e83352175486690c8d4caeef10f468857518d6236d2b8cd20d1a215b6e2208d08ac171bac6915599841200f41e493db2262450cac5c799001e0a629edc00900164f6a9e0c061048e4f04a75c2ab056e015c617549f868e0d7c1b08d0d1a26091c1e493a985321dc49d44cb19a4602b428b85231a36213e8378d1e82eb163c68682471a3a34140ba8d1306de082c68f884f0e1616ac350484f9a0a082c68f82031a0e163c1238d1d02ea344c1b08d1106de348c05c80b30b6a122ca4f8cb11a321aec4278d0b210e00ac08390910dd234820bac347015a08241e482990f36424c0a4817502c64454617549f85e21b8cba55481896630baa1ccd0507a2344aa0dc68d1a4202bc05580ad014e4ebc61780e722ee346c3768d10a7ff126468e53af8d2e4eba9efc3d102c24cde0819336856309141a882b105254f760728c2f01da4f4624e8d1aa76f058c0b681591a0937162c785971b89371e6e38d08a75f345c346934b8946348298cc2210d92480e2fe863881b30fec2f88049044214cc97f80c501b234440728c2f24064c266be8d0ca40741241be96fb0796475e34a871081b30fec2f8853304424bfc06c8d190be653ac87586cb218103661fd85f10a66088497f80c506ce00f403185110ece1ddc06c8d1d239e169468a9309091e113c262802923771ad418c40d9807a0fec034817101b2073c98f9481229e009c33093c4a33b163c8c691938f36424c1e18148a31b0d641e18296a30f0aac82e5177808603940614d3187720f446988d04a2db03b47b68d1aa2d334441648225009603bc0d38163018a02b4a1a970d000a342c62886792782343412682d52d560aa21a9c06106a644c283ec4b71a413f6e28985110a2a145c68b8d191a3e348c0359319195e34427bcd1e51edb12a468a43cd879a30bc04980a30a1e05540a881630f2a345c28f86371a3d1e561dc91e5091e345490a8033079e343415d87949eab128468e4f2186960d4468891931a1d0f360aa818f1e42346c7598d13079a3d5468b852119660dbc6914f55a42a4152790c1550a26144468b90851a313ace21f8d089cbf06448b64e59a2fa00aa703c0472e1a0144685824d006600ac8be8d149bbb07e40fe81fb1a0a341c0c985a70202056a6e7c5370dc9317e6a98d090936317a6e5cd051b93064c68e4dc79aa61d3a6e2c1611a09370662b8d089967147c6598d1e9b7f354c68d4dbd893e34826dac0e300ad354e24e8499185e35368398d1c9a9312746174d4786ca350605583849a6305bc88b4d039a4a343c0348d03185e111c688836101ca34c4683805f204a42641e182431a0a342c90182dd066a475a698c3611a4a343c1fd950e9a4b01849ff4d03807e060c6818cf100c2017c1dc8d0f229e341a628c1f9040207f468f8c511a09340e3e690990e960014a1a4cf1852e409488980012ea1338636b828f090a46ec34f4cdd85720ab415b8d211a1630bc65c91bb1a3532e624d8d21093a30bc83480e31891213e156831d109d32de11085290086039c97f836f210201ac8f64cb38a32144c68c8d1b00d64672658c5f3214132be10a853300921a2c690806f191e48dc0618d1b01c612d46174cada2d23412647c36f18f310f46894c759a0a4c1c8c34c6b85a6469a629c21d18a6057c2d38d1d0932128468d9059185d314e6298c2f0326063c68e8d09093e317e690920d18af111c6884c53843a128424e8d1d1a3631462d391de9893111c6844c478e62344a622c4ab1a29310e03786e70dd2346c688836110a911362268521090d31062d78c3b8e62347a61cc07b03ed30ce6198cdd093a3faa619c491092e33d24a7c6490c823aca4a0c13321bd24e62108ab2925310845da4901884610845c048ff8b421c4247ece0b0c82383a47bc8f7190e05cc70648f7830e314a479c4090822276a477c18302e6381a474c1fd0b2a0522471c0f32231230e2919022917f1054a4d48bb880a08641ff48ad845222b245bc42108462dfa459c6090c1a28aa114c231045228c2456c9bf045a265a44dc6350bba030a44cc107038921f66da93df27b920c624e849119c11f962538ffc8fc7175431747d3a552120a3e7c029090110b667b84a31ffd0ea6097933c827b04f4484840d11c50e9e094933c86ff182c41842f58aa20ea2166c06500d24d2a0f7cd411b91059e23d965e827b) (ReplayFast.packedGroup 6 0x154229845b0a16151202ac5330086013424785a51a3a0154686868f1a4201bc2588d1b01ce5ba482e40d9809a0d1c1a7877280ab14cc24785af1a0a16ac2c7849f1a12010c02680551a360acc6478c571a421a1c34590911a460d64634959901b2341c68982ab00ce0fe402b93c521e5315e15980551a3614cc24f8d09009a01bc0fc80d9068e0d2c3b9d1771a210366299848f0b1e16bc68281fd052a344c6478d2518d2343c06c8d068567015468d849f1a1214cc24785af1a0a07f42c780a30a2e348c3458d2103f20f0c8f042958792512cb0941f985660ae4685906b1a21015624f8d090a66123c2d78d0503fa163c021804d01ce0154691868b196e3484689806f0792030c0a4836902eb1dcc68787452739015624f8d091a0a07f48c3919c809b05d4617849f1a12013468f82212ea101360ba8c2f015601540ba8c2f093e34240268d471a090136bcb8d1b0a2a05d4617804d0432340c689404d809a34340ba8c2f03f20d2c688906b1a16090c68383c323b60abc3b98745052907e6683805f25fa5e5c68d8515191e013468681f9078644620bad7971a36323c0ba8d17009a343405f84b3095212d468e8d151a4247948e7868b0b1e16a468f8d231a0a315c90c83592b3231a468982191a0d3ace3458d209a07013468697971a36323c68181f906ae0f24b9e90249a075e5c68d8c8f02ea345c0268d0d017e018c02f80991a32341c22d82170432341468995990b1e123a647c0d301ae50720bad7971a3635240ba8d050156323c0c99114991f5e5c9ff8d1a82eb5e5c68d8513009a34340fc81751a12035c64785971a3e088410d8d131a0e4bf41ab83c900be44640b1816d2dea30ba647d7971a3605d468480d70a26323c68982191a0e340c0b78c689a070134686834b1a22323c68997971a36144c24e8c2f009a34348358d0b055e0f0c6814c8faf2e346c24e8c8e82eb5e5c68d8513009a34340ba820f042a084c6178d071a3e344c069859710c5323e6478c2e98af147c68b85230d16348a12cd32d0631024633086c90d350136048804d1a12127c1089023185d013602682590306024662b876b0122344cbc28eb2af2f02fc055854aaf0b08446229784af2b0354068941d9a12127c617409198ae1dac026821d283a0242bc3c6971a4550760fc821d0432088468292fd283a347a62bc04d0e965e1c62b8c2eaf0f0134bc38d2105b20b546888d0b2f270344b8640919a2e341434b80911a455e1e02680bf095e345425b84a31a3a345c34b91e51a4616a40488d04af0b08441078d05222e341a99ac49f1b81315e24f8c571a11013602682111a12351e10e9750809b351c6828c2f266a013468e84b709425e06690868f1a2d5dee0b98c2ea66b34241098d13042a347cbc284aa809b0134bc28d22809b30bc0b680cf009a07e40c7977b266a000400180312232342c1a783552f0e3444bc08d0ea66b05b4026977b019e07e4bc9805100124cd2bc9d219007601340fc80cf2ef645e441c8d0706b60864689578f8d1e3482026c2ab015601340b19111243230ba026c2ab0156015c02642cb85963442b9ec2ab1a8f02ac02b404daf2634843468d23009a341410e821f2e790136bc98d210d1a348c3478d170a4230bcbc7804d1a3e088410a8d46af1f30bc05e82a9049a5bca6a3d78f1a11013668b85971a4607e41dc81490eea1f5c243804d001a004488c834f06aa34446a38d0eaf270b3c61757858d1a1a5c68b8d212eee127c8388dc0aeff1a34690521983063424108902382e634120c7c5210a46147468b8d1f2e823462048c2ab031e084c684809102da096662b8c2e831f344c0c7825891875e146844259985e05cc68982591a12085461d42599a26096469082d92f09024610c8d0700be315c61780912432230c81152198442347c29182191a0e017c97e81f9017e02f461780cf012251bcbbf8d1681230d3c0489218aef70ee405580bd05525bec1268d0f1a1601841aa979111865dec61757918782344abc7c2ab185e5bccbc3c2591a4230bc12697870d1e345c24b8d150cf25aaabc6c6971a2d096612c8d23185e1a5cbc5c4a31a2d5e0e2208d1284b330bc06782591a0e086cb9ecc3b1a250966689809104b2345c2909782a04709346854259844a04ec0d4822300be024405f86d7185e5e2c12c824d04aa342c163902321d21474b9e8d18af17344c0488c2f2f06147468c978b1a1600c416383c122f15e2e22d80bf016e01bc6179787095e34548718ca90d2a5e2642d848eaf0f344c877978588823442bc1c0f700be07e41e09118812302fc05580b7185e02441aa835b069e343c6898d112712087410c82211a12341497e8d1f02da5e046858031058e01443a5876b10a6507c2c78d1723ca12bc68a5781a1de10ac98a577f80be31a43b0858f0066479468a577d809201bc06183610dd23442461c213044234244618d1eaef70a7402b573d8d9e5cf2a0dc3552836348abbcc06f068e215468b90712eef128c6175751887e344ab79c2c51a1546a607491a8a8f7011c1e7871122fa04148188568a8ab1b9c37592199a420b64688519385b6463624d8d20a177127c6244d038486127c68480d702de07f402182950f36424c0a481431a06111c2cb92fd06b2344468f80671a4603948404c5785ae315a838c0e52de535360048142991f))) (q (ReplayFast.packedGroup 6 0x40468380150a52347c1038d2481ab46840268c8f2632346c2938d1701aa30bc0678d090b563d5206acc8f1a36149c24f8d0901aa3444906869e889f0404683844f040e07ec68f8d090a6614a46df8d16889f113c29685251a2e346c057849d093230bc6e49114889f0404683805f002a143c8d08d0d007e02943be87670eee230c05787a31a2603c40128d19089e0c641f593ab1a3e14cc2948d171a3612746178c53029e4452227cd190a1e017c00a803f0ece1ddc35a927d089e178c68f85330a52345c68d84510a7a1312227c50f004e1324263844f09d211fc68a48c38a1e03c401285350a6e14c468b8d1f1a32178c9d5845123751e8e8d08d0d007e0404683805f020600540788025083a08143d1931911861df4a0f850f0a6a14dc29887671a2e347c68c87770bc64eac22883ed21061322a0fc8c30efa1e8c98c81011a0e10748d08d0d020a040c00f80250d221a1468b8d2128965154a0f8d0ea8ab081400a80f1004e091c1f68d25226e06cc28c87970bb6346489c84e70d6a0bf2a25c04d05720afc6889177185d507e9d486c78d8e1c429ffc5f909cd230e3d193190202341c10291a11a1a00fc02f81050206005405288c30a264ffa461c103020a1e8c0808d07040a017c00a91a11a1a00fc98c80a5003e0064026850f0186507c68f8d1b0e9e467c461541f8a3e4ffe3488d16a633006400f804d018a323c061852b1a351e8e00c801f009a348c3d180c5191e4c6406150838d6a4ea46874c3ba0d630ba3d1cd230202341c102841d2342343401f805f020a040c00a80f1004e009438886612752343c12383ed0f460bf435d8d19275e02943be81b30bb6420c61d53af8206040401385230a2e148468f8d1b1a2e429482a47a380be005407887a322721df43af81b30a4214742ed8d17214234629d4c4010631468602691a1029e0f44689843d087e34449098d08a697354c684531d8e9e03b46e053199a3614a461d4d49a32635228d0c105020646848eb8d16a3430414081802523420aa28ddc4c907d646ea8d0c6290a8a46846174545890a127c2a28dc0a3431c44344934a8863039c24d8d1a813b01348e4814b1a3e163c31b4015803e0d1c00c804d013a468469180150dc2030c3468d210862345c24d92199a36039cbbb51a1813a1b5c8d09230a3b70b5c16c934b185d46861ad8d13068e013421a809d06aa343c365834f1a221b5c2188d17073a1c442b386992342483461751a1892e345431993d08863005434b8d2306b6344c00f8347003201342188d190a5a030c59084311a3214b404e83551a1e1b2c013839d2f11467600c801f01ce4682218c4bf013a005434b9230813b00541a38025009a0274691834f1a2210c415482d905ae34846179779230f12d468d4431802a027469183551a1e520c1ad8d1307f6341c013801f0032591c1f580f1009a0ee41e88d050216159c8c38d170862428468f8d1927561dec88f91171a6205cca0e5187804e007c00c8015013a348c1aa8d0f2906591c1ad8d1307f60f440858567069e34441a391871a32139c0578525070a515468d5187804e007c00c8015013a348c1aa8d0f2906591c1ad8d1307f60f440858025206234141dc834f1a220d1c078804d097e425468f919f0a12346c24890ab1a29027604e852b0a6a452e68d8d1719db12748a5409d802a0d1c00f8025009a027418c8d0f069234448bb93af185d1f0ebc58d20813b007c00c8015004e591c04e86298d261c4204ec02707d60054078804d020a159c08485631a0a139c6838d190d2e345c67686391a3d00561a38d0d06b2348c00a86e51a1a0d4468783571a2602741fd8027003e006400a83591a46009402686c70c52347ca6093190ace18e2314cd0d06a2343c1ac8d230d92346435a83571a2602741fd8d0707d60d2c688801f002a006498e8d09227e346c051809f01e2009c32285e327561e043bb87c3099218a4228858f2c62345a04ecd0d009a0d5c689835124ca343a00acd0d06ae344c1a3804d08660d6469185311a3214d468b84510a6e347c00c913f1a360d44687834b1a220d5c68980a3013a02640788027003e0facb2383fb1a0e178c9d5877b0f021ddc26486b519fa342c12180150062452e62f8c2ea27f0d64691804d0a563c8287ec3590b2e4ea287bcd0903fa48940a18d1307722c826e5c209007a323c3a580090f9a0d5c1a68d0d1a2241c46e58c2ea1e70b64811c4b51a41397e21f80e91a11372e34b8dbd893a345a6a6c49d096a5e026a3c209007a323c00080030286447c24e8d170d2e348c681c51706b644c265bc03f048e018464782bb077e43f487b8d070f324c8c1a98d1f03fe08246848d050202397c62bc4b31a391dbe29a804d06c645dc037876f1a41003668682431a2e4ee43cd879f0f321d1484987d7001a315c68f85910b2e372a62bcd0d1a2e090c9dc879b21261e64290835902c600fc24f8d090962346c64780111a3a064c6ee8d0522620f0c6a640118932345a006c52106b200fc24f8d09090e00340088c571a3e12c468d8c8f09321d946ee8d1c98af058c24f8d090402507c8988d05018a03540c980571a2234741718dbc8ee70d8c8a545ab832244fa2a2c2e305ae1a7a17dc35505f512c629480e70a950ace85d971880ab0154690876f2669015602a84531a2a0acc2538d1a8567) (q (ReplayFast.packedGroup 6 0x1d1406081471a2e027468680d51a0a080c078804d06ba0d846878d13048e527c1f683c921fa163c42f8d1f0f2e1de4a1281b28e8b027468680d51a0a1d141e180a48e8b0354682809d1a1a0f0c2a2c1471a2e148406a8d050406005402f803d0eca1d1404e8d0d01e24464812829919ba090c6888d0b009e30ea052c1471a2e035468280f10032007c02680c5191e030c68d85290a4a347c84a8d18813b06a40a38d1701aa006400f8025009a02741b5907d014a34442a282a907720e7408585670ac634c4287851f0186263c68f4d3181aa3414101805f002a03c488c873d02de50722a2c0a51a2206a404e836b20fa0354682820300be051c68b803d002a34c469187a30a8a148416a8c2f0f9a342c3a581732e1934c66988d1b013a0dac0a38d170032007c026868d0a56348490c80c29a63051c6a48d16814b00948418d1b014a456416b90f3185d029602f80d51a0a080c00a81a9013a0dac83e803d028e345c8418d1b0a26029484980f1009a0ee46989119242e3422841c1a9013a0dac0a380d50032007c02680ed0ee61e8c16c9204a0fb051c68b80d51a0a03c400c801f004a01340628c8f2f2a4c640618d1b1a221e8c294852505b2456468f8d190772425204ec0d5004a0274690907d2f2a420a83ec09d1a420354012907d2107344416c9159073a0f5283ecd13013a34843468d230572051c68b8521084206be06a8d0500be080c07880152232058c01e875f0ef211040d78d09039e08ea7aac0d51a0a017c10180f1002a44640b1803d0ebe1de48fa81cf088208ec684409d9a2606a40a38d1701aa006400f804d0d461e8c1b6809d0a1e144c0618d1b0e9e03b468497831a21027606a814703521a8c3d1836d26323414101805f1a2e00f400a80f1014a424c15c91c91a3e14dc04e47a3986e1a64385810a828f051c3d182b91a251e8e3d18d0d0d1e348434b8d23009a310a670c0d507863412634c36106ce34446878c45af2a0adc69247a381aa34141e181468f3b0aec686477f9a264bfc687477181aa341400c801f009a47bc0768d1323120f2468642f9878634320a3c1470a66347c06a8d050a1e082c2938d1b191e03c400a852d1a32018c88c8163015e4454bbd414781aa341400a8027009a123c2c787711a36051c617849f233a039c6848057222a07f415582a102c64784686414785f23444013848f0ac6163c06a8d0501e2051c2d28d1f0416052c84981732f2a035468280152d4a34348eb8697020e348c683852318d1051e17c8d112f2a009c247856301aa005468e85b3260e051c84996a51a1a1a3c83e42f98ee2346c00c801f009a0be407688550ee632c23b8c027091e035468287711a3e169468e9481093e01540b88d088ef7347c2d28c568ee3323c013848f0ac6163c06a8d05002a03c410585152286017c9ed8d071a1a041c8eb414781aa3414078858f0b4a4c1c0a342f981aa3414078802705f20d7c1b0835d1a1a344c687848f0b1e4e6c362c77127390be606a8d05002a03c400c801f009a030c42a9177018a03a468d8c2f1a1205b40fe911900be341c0838109096a1b1215cc0d518890a4e299852d1a3e178c68c42078efe1e943bd8799048e0f2417c83730521035606a82071a460db468683691a1e091c1b18d112f2a0dbc68980c10202341c0828103002a1a443428d171a420ae4a2a879d0525081e06a87a31a220d841ae835f1a26343c68682070f2e0efc9ce42078202341c06a87a31a220d84689835d1a1e0fb41af8d0d048e081c060801501e2009c89c877905fa06cc35a86bb0bb6139c68c47a381aa1e8c686836b18f11e8e06a80ad29d6081c06a81011a0e017c00a87a31a3e148cbca8d251a1e0d9ca1b8d1299735e549fe8d0b1972338468d4c53896e34723d1c0270f46145c2908d1b18a6345a3d1c03f2f2a081c06a81011a0e017c00a87650e8a1e8c68982070202341c02f94368f470d9c68782472771081e06a80c1015a040468381050206006400f820703f6081468f8d091a26420424f8d23185e1e8c68b849d1b93152c68d47a3809a5df4362d0911a41035600f8019009a035406187a31a121d3c3628d2323521bac68847a38d8a348c9d787a298a716bc82a47a38202341c0fd91a11a1a00fc0808d0700be005400f8019009a035406180c5014a1df46298d191b921e8c6898105020603c401390251a4a0ee4687843707d606cc2ed84e71b8f1b2c3884c538d8a348c28e801f0032013406a80c3018a1e8c68991a11a1a00fc0808d0700be040c00a80f118a6345c6e38157214a10dc68f83eb040e443c9d54dc78d8a348c28e84bf1b92007c00c804d01aa030c06287a31a26468468681011a0e041400a80f11eaa480c68f46c5820604146e386c51a321a446298d168d8b1b143884dc781aa1b92629cdc9003e006402680d5018603143d18d13234234340808d07002a03c428c8f551a3e314c0fd8dc698a7017c81283b918a53d5601f805f040e409405283b90efa10dc1f593aa9b93007c06a91a11a1a0414081944b1a4237248488d169b93007c02680d52342343466e8d1122ee113a262c6c527fd035606a82ab234234340578057089f0aec61740d5a342343406a844f1a1e091c28781011a0e017c00a84c51a2e14cc68f82072131131626285ab99da346a262c0d5089e343c28791a11a1a) (ReplayFast.packedGroup 6 0x344c6478d1b011e05cc14a858f095e50ec68a40d581aa125c68b40d586be01343478d2120e201bc61780a590aa461a049d0eb1a0d00660768772802b30bc04980a10146006404e804d002a0d8c8cf409d80d601bc68c8d210a321a2c68b4019808e4c2200acd091a225e0c6848c2f013a343400a94331a321464bc64015809a143c31b858f002a05b4049801325fa341c00c83eb10a610dc84983cb0ea20b24703409d812602840518d7c80330284287863728a6163c2ed8dbb10a500561b6836f1a1a50346894013828e345c04e8d070026147c28c8d1f28663462009c0a51a3e052c0d78243013a341c0a38d1701aa341400a80f10032007c02681751a2246b468d801305560ae468481fd093a30bc8bb80e50a5e444468c816300c6447215cc14b014a347c00c809d1a0e05d468891ad1a36051c6a98d168027052c0528d1f0032027468381751a2246b468d81471a2e0ae468681af048603546828015002607f49a54175828e345c15c8d0d014a347c0a581af0486035468280150032007c66e801303fa0d94684414b84860ae468681471a2e0354682801506a6052c2558d232b32344c1b083671a22343c66e86eb226e346c3cf87d72652113468c86331a29052e0608243057234340528d1f01aa3414078808f191e5e5468d8d110ee20d740ba814a8957090c15c8d0d01aa341400a80f106de0da46898d0f04120f248cb435384860ae468680a51a3e027468380d51a0a005407885f31a32018c1a984ab1a460dbc6898209230512ae1a9809d1a0e029468f85f31a32176c12182b91a1a051c68b80d51a0a0054acc91911a261aec1b38d0e86a7030412180a51a3e035468280f1011e323cbca8d1b1a221dc41b1835d0296348c687876d0fc212aa121c2b91a1a029468f804d0b1e090c6479795035e346c68880c10ee20d8c1ae86311a46343c9ce93ef0955090e0a38d1701aa34142c780a51a3e006400f824303fa34241a98365a46e36fa1a9c0c124d1090e06a8d05057234341e1858f06a60ae468680a51a3e027468381471a2e0354682803d002a03c400c836522624464812879902c6337414c8d11048646b46858d1b093a428c6174365814a347c04e8d070032007c02680631a3214bc2f9898f01850d4e0528d1f013a341c02680c106a6018c68c85f30c710d4e1a98d110572343406a8d05007a00548988799028e345c00a8cdd052d0d4e15c8d0d01aa341401e801506ba343c03090f927390ae60528d1f05720d94687836d1a46018400a835f1a225e5406a8d05007a0dac68982090ece1ddc25580c101e201341a98d090a8a163c31c44ab813a341c0a38d170bb617cc4308d1886a70ae41b28d0f00c200541af8d112f2a0354682803d06d6344c10487670eee0db469180c1014a347c04e8d07028e345c255858f06a641ec68c85db10c112ae24f8c2f05720d7c688979501aa34141b58d1304120d946878061015a029468f809d1a0e051c68b801501e244740b19057093a06f482d8d1a85730ae42558c2f013a341c08481471a2e009c00c801f004a464c15493c50d124632255c1471a2e127415c43538a5e5d5215cc0a51a3e06bc04e8d07028e345c06a8d05007a005407880270032007c012804d1a3648dc2948d09018607f40738c2f02da0ae42c786310bb617cc68c806308a21d7c3b087e1006600c426192191a2a342c27492211a410ae60528d1f013a341c0a38d1701aa341400a80f1223a018c24b8d191a2a17cc31941af8032007c02680c5191e030c2948d1a814b051c68b8025099234340d7836b014a0ee415482b92f2a476c68842b9813a341c0d780a5077200942648d0d06d6453c687806105520354682820b028e345c2cb803d002a03c400c911d0ece35243eb8d1b008234640b791231a1102962648d0d035e0dac06a8d050416051c68b8597002a03c48e487750fae02947319142835f13246868d13057206bcbca8d1106be02920d7cd13028e345c07880d51a0a0ae48e4911f099234341058597007a00548a183531a1e0d940d784aa899333842648d11028e345c2d580d51a0a082c2cb801501e202949ed91428b57051c68b80d51a0a03c41ae83611a1e344c1e486c5239106be04e8d07004e009403080631a1e06bc68c454582de4472264d79501aa341410581471a2e165c00a820799ba004a0d7c5310d920c640e184e680271f540098486813b06bc2a28d23013a343406a8d050406005400f804d06c64c6410391771afa30ba103c5451a46051c68b852b0b5506be06a8d05013a34341e18d11040e027468681471a2e03546828019003e01340d78d130992143c2898cb301861d3c61788511a11132668897950a8a348c06a8d050406017c0a38d17002a03c402691430b1e165c68f83ed8a6e18da0d7c2072f2a1514691809d1a1a0354682820300be051c68b803d002a006400f8025009a0fb43af88631eaa06bc3bc87e10b1e165c68783eb1a3e230c18c80c30d6a1b2468c84510992176c4c743ed828e345c06a8d050032007c026850f0a26030c68d80e70e9e30bca068d08840f5e542a28d23013a343406a8d050406051c68b801501e201341b783691a26343c1e483ed040e3d540d9851f0bb6452468f4545813a343406a8d050406017c0a38d17002a14843a2885f1a225e5465c8545185e0f246348d1290bf)))) (q (q (ReplayFast.packedGroup 6 0x7e4682418f9a26149c0268209041a34148fd8d1e8297348c0a58d130282345c842809d00aa5e540208d0d0696163cacc8c411a09052e0a08d1708b6149c04e8049001a30bc02a80411a1a5e5402692ff1a1e415416b93c11a2a12b468e85a92e8234141058d1e813b052c04e8d1a8297090c68f8055008234341a59795001a30bc15b814b031e0d9468981411a2e012428b85111a4634640359080813b01340a08d1700920274691851d1a3232c4892409d8486347c02a80411a1a0d2cbca800d185e0adc0a5818f06ca344c0a08d1700920274840424380aa0104686834b2f2a003461782b70296063c1b28d130282345c024804d0a2a148c28d8d1b1a4634641b79124831f143c0c78d1f0a2a37220c7c18f1a46052c68281411a2e015400691cf1a2a081c68d8caf0029081e00684a9185d052e0a08d1700260134103814b02b5081e0a08d17002601341e68161029716bc68f85150a460b7468d4141802601340a080a10486081c2c7815b079a05820a0c00d185e004c02684a11a3a0ac40a083b9029634140b081590b4e06442558d1e8297050402082f882830ac46768d1b001a30bc02a80411a1a0d2c15b82b91a46125c68a8431028244bc68c852505ad05060b18013009a163c0a0814a886301046868ced1a3600346178055056e0d2c14b91130e961e7c3eb82b12f2a128468e8013009a01440038c51090e34242c782df1a0a082c68f852924d10b7e0c8815a8563010468680550696003461782b72f2a004c0268243040e163c0b0815b0772058c6784207840e146428f8d190562347a103c055008234341a59795040d0b7615c8d22856333b468d8529001a0b74617424380aa0104686800d0485052e0ad8d04808301041b58d13028f10f402a4041808e01340a38d1b224a34640a580411a2d052e0a38d1b008e013429380c300de5e3a020c1471a36213c0a38d1b00aa00346178013009a128415c8d1d1a460104226820104163424682819102b101061a784510a32018cbca800d185e00ec009804d22621f4402084871a0a052c6e24147801a353461740d987a231e202acd1100aa34840a380d90d1e343206cc00d185e0aec2188d1b1a22051c024800d185e013406c8d0b05be343c89b87972272113c1588d1900d6030c1b183611a46344c28b8cb68563036468582df1a1e344489b87972272113c15884311a36051c02480551a420034617804d097e144465b8d1306c2030c343868b0daa348c35d88de889f091c1588d11028e030429685351a32348c8b982fa85bf10c468d8d1100aa34840068c2f05b3511c7b640d98862346c688814700920034617804d01b10ac62188d1b1a22051c02480551a420034617804d05560b7c16c8d0b1a1a036606c874b22260ac49dd8d0f1a4614d48c740d9801a30bc6478013009a45d4259816302e6036468e44319a22417c0a342dd85ae125c68a42d789f6151a0a3d14b028e152a165c35d279d0aceb7d90ef068508be006844e828f345c02a814701820e120a3c0c1017602d4690800d185e013415582df05b2342c6868031045e348c9dd879f22261f5c3a594351a12127468d919f0a4a347c68c80412652051c682422f801a30bc15c93d081b3132468240cfa76e3422052c7930ea5015602a800d185e0124bc54055801a30bc16780551a4601bc351800d009a0294686869f01b2463c0618d0f019e0d8403091371a261e640068c2f095e12dc68a8d1d239e063c9918d1e814b003461780a52f1507e60b18158814b0034617835f00de013405240d980de0034617804d0182128c0528d1680ab01bc0068c2f009a00641b18d1b018614d46de403fa7be344a006c00d1a2e0acc6908431007d00461b18384801b0034691876f266900360088d1b001a4172008c01118be345a01fc00d00ad004600692f50566348400882cb00220acc690806f009a03948c481f91a1900461598d2100de01340088d0d2176344407291888023004468f8c4705663484037804d0dd234441b0917680230acc690849f1a12013400881ff1886344a008d3350566348403780d900860134072918f22ee343c1b08d13226e1e5c89c8247093e342421082fd0dbe34941178054801b42ec68880e50022323c68d905f2176344402682b31a4201bc24f8d09001a45dc1b09750801b345c15590bb1a220b7468582d71a1a01341598d2100de010c0088c8f1a36006469193bb0f3e1f5c00985250a52346468f93290082163c682800d02b5004685d8d1105ae34341598d210086004489f83591a36348c3b7803e80230acc690806f009a42ec68880430022348c00c876f1a3600fe24d8d1680230acc690806f009a42ec68884b122ee143c16b8d0d007e0b7468582ab093e34249dd87990a8a44c41008d1f0a5237742998d1b002234722a2c6d700c63464296869e896342ec68882d71a1a0aac24f8d09068e0d8c1b0835d1a46344c68781ff1a4a145c2918d1b0962347a264c5a902b512ae1008d08889b082c1069438886f0b3cbbf43659a0a082463a43538cb61a0215cc1af0bc214e414ac74f1b81090e6568c2e835f14ac0bac0ed0a95052e1e88c46828f004c026858f0b22056c0c88d1c819f30bcbc58c2f2f2a34441b18d2306c2344c0678d09028e052c0c88c528297004c0268c4102b5051e68297951a220d7c68682bf06c2) (q (ReplayFast.packedGroup 6 0xca41908f18801b133c918400589fe021a001c03f1a0a024cbc88093077201346868041007e34140068c2f002a34240b68003000a031400980a121de342c018941b00a2343c3a582550ed6015497e90f68143003400a800301420012049c00d002a000c002809301433444077834f05b9024e0268d0d00060014049941b1a1d024e0498d13009a3434020803f1a0a003461780151a1205b400280c50026095402a8d0722f200c468582d1066a42da049c00501da346c0268d0d008200fc682800d185e0054684816d0006028c04f80c506b6351c69180510e96372c9f04055a63e30e4977404d802a000c009835706a2344c687804d1a0e07dc98f404d807e34141e1800306a2343c00280a9227e346c1a58d110082003461780151a1205b40629179006600c468a8d0b288e408a020c00d185e1e74001800d185e0104689835b086e348a020c00d185e013402096f2802b00143a7800d185e03a46888dbd00060d3c691834b0d2e3432001c03f1a0a0014062800d185e000c050801500aa1d3a00acd090126344400a800508822c8468940938006028401f8d05000a03140068c2f01da346c02ac0552611005600180151a2e028401f8d05000a031405780ad014e003461783b90126343406785171a4603540748d0902da441ca258eb281ab000c1dc80931a1a033c29c8005015200347ed80ee819f00fc6828005001a30bc68d874f01da34244288d108127001402a931d1a35015600a8d170a2e5e1a00ac03f1a0a001400685130a42147c68d874f1a46005468f4041800a093405480a7001a30bc00983cb1cb20b2468a80d51a21000e00280a9014e00346178013008201546868003009a0f2c16482c51a22342c04e80d51a2901361558005001a30bc8788d0b05860b1c6888d2101da1a3c6de8d1a800700fc682800d185e05cc067804100aa3434026803f1a0a0014062800d185e00ec41c8003006600c488c8d151a160ee40a3404d807e341400280c5015a0034617804d00c2017c04b80010012343c683805107f61d2c3b591c3028501560068c2f007e34140b9822f0082015404980cf800a00fc68281fd1a121d3c1058d1f001a30bc2548d151aa612cc68b91cf1a39024e1178005018a0034617803b226220e43cc969e80ab00fc6828005018a0034617806100be025c6878d072842441a020c03f1a0a0014062800d185e00ec6898209008234440748d0902da015468683c927da0afc9048d210126342a02ac0411a220034617800501da353468d404180820034617805505860adc06c8d0b049a343202ac005018a00fc6828d13041201540678d0d07924092067c041007e34146898209001a30bc01d8005018a01543e6874b019e34540a080311a16051e1268005015a02a4053800d185e004c154802b08a60b543e14141807e34146898209001a30bc01d8005018a015489440cf801a30bc01980ce80ab0104689803f1a0a0014054800d185e004c0308063000200246878d1900aa342c12790e31a2a0364067874b0ed605cc91240d9800a02b40068c2f05560adc1548d0c819f0014062800d185e004c02684a900a21d3c06740559a260034617803f1a0a05cc0068c2f001200fc6828209000a03141e081408083344c02a8d0d0082036468a801300c2343c12a80631a324e8c002414182864414b8640d9800a003461780d91a2203b42548d1a81b30014103874f2db5010601f8d050412003461783b900821cf4688409d849a3962049c0932262562c88c4093800a03b468d800d185e018416c8d0e80ab00fc14783d8807f001402a80ed1a3600fc0068c2f096634742d48dbc80ab00fc02a8d170b5234740068c2f0966346c688800501d6312202ac00d185e001424e8294807f004c026816100aa344401f80d91a1900fe02a8d110696003461782b7007e345c009804d02c2056c1e68163077200140628497052e33c42518d15093a444c04b8d210e9e1d2c8b48d0880ab00fc68b93dd0009010672f8004807f004c0268005015e0034617804105be479401f916d01dd00fe009804d02b6058c0b08005018a02bc054800d185e03b43ca8d1120aa3c841a68663007e3432020c013009a056c002800d00821d3c0d340419a3a0034a404005801a30bc009804d0282345c0028d1b0082024c2998d1f0402082c6848d0500aa0b7c62b409380aa001468d81411a2e00347bc8c2e80ab01040028d1b0282345c0068c2f00aa3414105877a80ab001468d81411a2e003461785a918ad01060498d0f00d2001468d809d0282345c0248055008234341a5800d185e5e5401d804d028e44c40318d190a5a052a0a3c0931a1e01a40028d1b0282345c0248055009a051c0a5c0c306d2582a0a3c799001a30bc01d80552f2a02740208d0d0696050468b852d1a32018c3af8779056e03040498d0f009a051c689843524ca0ee41f583fb0522341c00782930365024e04e8055008234341a5800d188a30ba002c2b90296346469181411a2e149c0268049000a063c97f8d0f0d7601046868247013a01541a5800d185e0adc00991370f2e44e43f082fd07d6151c27484c70bb606b404940058296346403181411a2e149c04e804900aa0104686834b001a30bc15b9795009a34943bf809d00aa0104686834b001a30bc15b97950076004c0269099204a00141dc83c91072) (ReplayFast.packedGroup 6 0x129467246519fbe12cc66b428f851e3f822f5c12512210f360968242844f182c40e41c5879a10245a6948f0e4e2dcc3288b610a821e745b781bf038a2d5cb6f846b24e62da4987855f0c2a089cacf86da838b2dcc2a083cd291e599439381c5010217ac0f98b75044a509a3cec3cd2cca1c9c5b986190e4a59445ba85eb16ad19465b98541079a1e743288727038a2dcc325881910261d1c81a86f506f210ec55091512a5617445b4479d88122d34a478b730c2a1864a328b6e8ca30f34b3286a50d561f445ba43cd96e60f34305860916ae2d8432886a52c2a2dd2328c3cd16e618045b7860d14a218245b085590c162d5c80f89e90ca218543ef87c28ca30f345b9860116de1834528860916c215643058b57203e27a41188541038a194440c88130e8e40d437a92d306f22d0c55087df2a56089c2e8871916d117ae5b9854112462494356865928160154b04846708f611dc550802b16c249cc5b48563278a1e721e6cb73079a2da42f58b750e2615043528981255e27a41bc960d154117ae5b98541079a2da4356940b0bd62d8438a87a10e4117ae0e2847b0ba217aa1e6c1c516e61c6430d82270fb6502c2a083cd0c962d8440a847b103a150c61347db96e6186c0e288510fb5217e30d96968e6f1c4c95745eb96e62d5c29f860b0a863094a4d89550bd62942134d2d72099071642f89e916e607145b7860104d22da42dd87210d461ab45ba87132c1a2a842e4854106f22d8439b92ae90bf173c5b94853a55a20620e2c26916d2157c2dd8b731246173c2e489e916c2407c96092c302421c844299557266218b40e2485396861ac4ab547df96e6248c49286090c1a2d84528855924ba2fdc268891127891f6e40a95ea8dbb186c213913c8db71c6c5a1464f849e21922d2c6192d2d089e113858f0c5e09a45b985410b4a27a43278b610ab2175c80f8a51291e183411696a914022dd2327cb730a821824392927316ea18ce233940a8b4b163c5b9823107be0f9c3288b431542204c81a91512c1e18ca294d06f0a5202ac31b42698b862dca044c0891805091e30494c4844f2da41138b750d5a091c2d28720848f196435693c70d320db46e742278d4a2da45b98921048e0aac4298b610a8242bc36d86dd0c9e182c3068b5714a2431c4f480590b9e013cb1a822708ce1f7a113c5d12c6a33d423391bd20de14049b68675190e031461f8269044e4272327cb730a82155c38985d10c9e207439b89e90b9e013c32588170fb649bc25e4737a18e523a327cb730a82205441e88690c9e1bd4220873690ab0a9412f485396e61c963048724848f2da45b98aa10a8242bc36b82472a5616ec2e8864b16c24e0c40a424796e615045508923124a1824300860d16c22dbc52890c713d2173c35882468f4708c432842478aae431c16a87a30b4a4064920824720b2421c87482e88f4721ac34f924100560a8c2d581bd024a1e8a428d69116e9213e38a926690975c2c3c785868fc34214281454d8e6a153437947d5857e11fa3e8c05515411f0e1ef8b428f4316ec2ea9301046227a23cfc27505f11e761ee8b42851f0a3c7fe47998ab2472a3cbc11712650716387839907360714b16479589a211dc285479380ba00ec06393ea8f0348948b891f48eff198433283188efb1b64573938a8ef7170437747799412501450685c717b915162c185448eef01843d042558c0a09523b9c5b501f22caa3b8c30f04bd1dbe2c190ab02691d9e10c843483bb202c402885d102a07743264761872252823afc60d14751d6e1c7884a8ea717242e18b170b9e2734356960d150a0f7457c83e315d20b443a7d1a7240d1d262de94b08e8b1824a7f46df8caa1bf49a086ce8d8b036438592868d7f4a7c34d467f8db24e1a0d6c5bd035918ce5b48b4d0c5310848a845e9a36e1b4a2f2c2a30c5243a41d145ab8b4e5c1a2c8c413081228e22a3c04926ed145638a92ba8a1f143c28a8ac28a8b542c240451ba42a123a28cc025005249ac240451588d64cca288c1231221143e237933289db5a84264d13b2715131e05380b10479130e07f950289831afc9a983ee896f0e44ad1946c896303ec0e344ab8ace1594828449f8c9a52f42f2444f8a822d92226c6d3068614c49d84437883e40b43a48448886300a4188831706d250c21e6c5c30e2a55c21b2c66901b10d460cc905885fb009414342f9a4c619fa16fc30706850b7656d865715b10b6697183b485af158424585b485ab198c245869885a30e4487342c7882a102453042bf804e04c215cc06b0a5e4c5a009c0131b12359c18e8d7885630ac46dc817d18c10ac60b4817318990a5610d96ac85270e64af042918522383c0b98c888523060c0b78c64851f30cc2548ce684ab130497485e8813b011c04e424781da41ba0c2c18511ed090e2e9928c845f0e640c7420788ce12fcac4420188ce59fa0fcd74b067e1b5c9b941b384c24c320d8c40d169106b62a884730c1e15ca0c7d26d164a35d4b36416d88265a420a5c1232d15051e18386d2828300ac334830f01b3135436940d58152558407590e30a11033e281850b0143038489940938e2a286a02ac27f2da901466278177030e5142026c36f2635010607d96b8807f108c4f540078a2a033427685e303621e043be87770eb6130c0038076802b178c8cd401380263dac1928f288027))) (q (ReplayFast.packedGroup 6 0x29c126804300b2344c3248d4c8eaf0d3c1ad92391d7e3e4491981991bc900d6169805920d637bc1ad834f006a1d5c8f181931f211d5e169805700860164053824d1a2635348358e2d0c93066471040359bde0d3c16980570636039c8358035093238aa01ac34f06b6027c169805902c6015c073906b1b6a1d748f1818b24723e3c75f8de50c9200d40ed87569bdf0b4c8358db51bde38bc76691e3087e3e5a6f7c2d300b236d41a68e131bde478c2238edc9bdf37bc169805701ce12647294e138326111c7094def9caa478c7eb4de186360b4c02c824d1a260ee48358db50eba5d2c2288de11c1e388c0c98de39df6111c7d94de19bc60d541a78eb91ada3da491981991bc1378e6c583491f1235ec75e81992466378a6c5cfb31b163b340cc92331bdd388e8358e0f1c45114616980570d120934689805902c6039c05780a720d6010c2288e0f1c4a388e71183491c5d3896169824d1a2601640c58e218d5a5aaa707d06b06b60d541a78e2123c63d82228c0a3013e0ee42ca81490eea1f5c243844b08a212646548db909ce404c1aa8f809c0f381c7d183551ec9381e1a4834f1efd38066f4973e9bff07f41048ed49a7b01740318d3c8e87017c3a14ded80d61c442308d0e8bdf17bc29794d489e33f942788da085270a4c1ff90ea9b771b346dd4de980ce40f46dc84b08197032c7ef46bd8162465421944eb8db21af200acfa11f3a3ebc7d28fa71d0e13ac00a40cb807a3e7c6cf8ff71dd60d3c28e81fd019537762da93f10e1e372a6ebc37906ee28926e8d0310b15372e806964e9b93361c76392331bd9147e02f851e9b8b0db41544dc187220f526dfc43f088e38926dec06b1ace5b9a6ddd483068136e63888d7d8ace15940154d7985121964b7f4d6788c2568a6b1c6610e21354e9198de881933e847618e831b0219240644d4d849a4fdc34c82890cc65b9a698c4991f453496692859508823e7a692ce370b2a3f0a691c18b01f2455c0ad4ce7858a50d263ad205018205d244eca43146e0c1c63a88bb073e0e843308147113a34c45278ce721c6579263aca43146e198492a86e31a4a29046a38147060e228444e843501860ffc20183a1038e348c63a4d47828e14c492a4d25948628dc3308d249a6328dc521830712361b5c6988399148253f443687471a8e352635281f89a8f290c51b891b0dae34c41cc8a4129fa21b43a383a10cc201ac44e96c50d4e289c6a38c4c9a63290c51b86611a61339e51b8a43060e196c67386d71a9209fc51383790de220ec81a94fd14820e64aa392812d0655748194d4789ba351a6a4d42d05be0d4c06f94089a8f28dc5218d310e1e10542088d251482495436b8147060e351c201947906de10542088a4b148212fca1794fd10d2201452694c72052525452485d10b65351e20a8411149612fc0d494fd10d220144338a4c9a63349492a830707fe22ec8a24d25828e0c1cacf83992a8e55748199280948b104420a8a449a470df4a1680a9014e1374626964703864a02101c669060a1b3a0fdc1fb040607f41048e6083f7348c0fd82051c09348e7008dfe9a4305cc0b48c4a9a3f36dc0be8c589a3b0c1c1a04d1b84fa0eda0ebc43f083a10f40eb8dd09a3301a4a354d179e26358c1908f229a2b18845b24d1380ae02b41544d11878638f2687c0432e7534362af85b29a17434486f842e9a1310bcb2392c4969b22645a680b714c24b8a683c711076603fc72c4d058722437c388858123cd33ee1268289008e01a4b7d839121be396409391e699e31d4c58d4ced80c201746b84ce7860e2fe2670c70f0ab615748e2925a99bb17c4a20858699b71c3434d4cb9a266142265bc0812a5132ce26a92309963146c35047df8c321f7a657ccaf0b9e17345ae4caf93ca17244ef4cad8e265b22647c7bb100a0fc4383903898f342fc4334c7587ba289a4f4c53f0de91e462ab82430ba627a4a9384530b0909b63c8826c98d3150445f4c658a62137a62fc4332c85315e36c935498a71b8c9184c51ac7a0daca2d4c4f88424662626c271005531268558136988f031c7494b358846108459a47018842215c89e91410e021f42622cdd7102a1c54235853b0b92145432981db26f5310e3048a4c9883108452f4c3b98763b143748ef898771bb43738ecc986708b4b764c2f8e2a1c5c54b4c0396e208b4527426984d24b4a5e7c65b0d665cc25bac55f16d24b3a3fdc7fb07592dce5b98a9f07ca27025b9c3e707c6279a5b7c5a724564b3a5b4d22b0b652d86387825896af1c34387932d2906219434d4b4d820e072a2ccc5550c4216625a1c42721ad23a62a0853d179d03260fd80c8848f16fc123417182e223a2573c6092b192a8638c956e9063126c4184a6189a25dc2528c215047d28ee012942a90a31c2c42847db8c221f6a51cc3392889286e032918a8617199418549eb83165be24f4c5d32e4d25562988cfa92670174b8241cd842e0732492c6b325d9248e070974e9243008c79f48f780861f1246fc71522350cc620983308a3f147ca3748c38abe586a431c39d2671218622d94c890a31594b4a47df8c1259423edc41924ad1f46204957e8f87182c7a247a18c064d1a3cec39b2b9d0bde842943b0a110a562f982948193032417b46db88aa13fc23f465184324bfa147c28f1866128424c849319b50a3e1478651095a) (q (ReplayFast.packedGroup 6 0x32e13197528147028c4a540c994ee188453a40a3919e076c0e88d2e80f342cc68a8b6a806b1ec4acb40158e623f32007c52d2e524212003c043049a0b4c02b8d1300b2029c05780070d1e1a5400784531952372c247400f814e010c6bc8391242a5b9a003c24d05a6344c02b805901ce02ac053906b1b6a1d74021800f0d1a1a4c03c8007072243846dc8dcb0e2240cc01a898f014643446838dbd0332141c00a803d088e427a062c4950fc9028e02b8dc10156468a01ecff3200e124480c4015802a38b201ac24d05a6344c003803500b1001e03c906b05a6015c07380af001e02b4349868d049a344c1dc80ab014e36d402c875d00860a146bc831b007a1c8437281990baa30e41a08307278618dc0e49265000d027e3cb81170ff5001e051809f1c063b240038dbf088e3e540e9849b1f1d001e7308dd31daa3b4c6a780f5000d028e21f843d1d963b0c24d8ec4813f075c6e14079801e1a34a4e403d879e05546dc947a806b062c86f400f849a0b4c689805700b2039c0538db50086353434480350412032c712800f093200f42498ee0807b058c1dc80c5007a16540b887750fae01e42908e63224101e62498ff0807b124c721400f808609341698d1300ae029c06585bb00b235347128ddd01ce02bc0558db5001e3bac01e86430c6e3ffa01ec2d300ae039c00790031b6a3bac8358f9f008601640538d4d019616ec344803d0a3a3fdc05184411f8500f602182d300ae0164053824d1a2635340658e2501ce003c7238db51dd607f43ae8d9f00ba00f401a868902c60ee4062906b22421f3488c87430f1a03cc74e82331bea073c69283cb1c01003e02182d300ae0164053824d1a263534065875d0d12082400784a51b31003e02182d300ae0164053824d1a2635340658e250d12082400784a51c81003e06582d3049a344c02c80570086029c6a68689041236d400784a51dbd003e065906b001e111c698400f85a61d7402b80c5049a344c1dc805902c600d402180a71a9a1a241048149019607f409d803d00ba145c88c87430f9a1d94078800f0eaa1e343d291d3039e01e42528df280f30b4c1268d1300b241ac02b8043014e353434482090192027c18d8079088e3e62064c0cb0b760b4c1268d1300b2015c02180a71a9a1a2410480c92dae04da064c2d300b2032c2dd80570086029c1268d131a9a1a240b1906b1b6a1d741c88dc11c02028c73a80c91d360c8417d40cb85a601648358db50196082c0cc8fa1088e3bb2105c2d3049a344c02c80570086029c7108d4c829307f402e80f3246a446428b84f081970b4c02b804300b2029c1268d131a9a1d746da906b01ce1a241048149019636142238d5681970b4c02b804300b2029c1268d131a9a36d483580c501ce0ee434480350412032c0a4834902c601741a78dd91df203cc2909119041637fc77a83cb1b72372c4c7434f80ba0b4c02c8163049a344c1dc805701ce031483581fd088e3eb46f5852111c50d260cc8fa7088e3bca104c24d0cf2341414441498922082412682d30eba344c02c8db520d6015c0628035019605242238d5084130934169875d1a2601646da906b00ae031401a80cb0292144c02180a71a9a1a240b183b900ba12441a48199088e375407991190412082c7678ee507965cfc2cf8db9131d0d262238ee2829305240cc84911f3905260b183b9029212446bf41498a2601742488ec11bce07f447140cb80860b4c02b8059014e09346898d4d01ce41ac0a480cb069238ac71681992d5619e42488e268693192406582d31b6a111c7064149a0d60b4c02c81491c52064c7d0414985a636d406584471c11032e169805920d636d48f18193217900d6169805700860164053824d1a26353434483b920d636d43ae80351c0e027c18d80cb069205248f181931f8a0d347d0434983a60d3c6d090091de248cc0cc8df683a73e847618d810332354a065d06b006a381c169805700860164053824d1a263534344809f01ce36d43ae81d30d5a0934703831b051233ec6de80cb200612947f240cb869e032c2528f9883a700d402182d300ae0164053824d1a26353483586ad2d56062c0a4ce4d069e38a2051c24d05a6344c6da805923c60f2c6f681a0806b0b4c02b804300b2029c6a68689006a31ac0a4809f17f21144051409f808609341698d1300ae029c8b283911b72016487080ab2092027c38890330801028e83582d300b2383c711819301450526021824d05a6015c0568059014e344c6a68689006a45941c88db921c231ac33c816301ce02ac8358db50eba04ec6e0973f2066027c5fc845102920d541a78e711ada3d9c75c8f6303a61d6401c41498146066486f40a39f660d247c4409f85a609346899165072231ac85b90b51bda49f201ac04305a6015c02c80a7049a344c6a683b901ce41ac6da875d063600d431c8757013e028c2238efb03325aac33c84911dd1028e80d8ef91b5a06649198dfa813f028c04f8163077216540a487750fae124c24384991fe2112c33c96e705111d5e7d684991b1518e602182d300ae01640538d4d1bc2039c835834f0c7212642498f9b0cf233ea31cc34f006a010c169805700b2029c1268d131a9a378418d86890772039c05780ab20d636d43ae875707965cfc6dc8dcb0c9237246878ded08ae36ec28383fb0c720052324c2d300ae) (ReplayFast.packedGroup 6 0x15cca1482c7013d3e56092858a94e7104454e442b82a210ac1ec409f8aa615445b187070aa6154404f8a729f1315f43884f818432468a7bfc02b1b325562682cb0f0cba1d82341c68308ee34127bccfaf087a3f527bbc1a31b6a06827b6c0af017e08f27b5c8ff013a4f1a4eac9ab140a01cc4ea4b4b881210445a54f698832045c4274f6788aa37527b1c5570b713d56ad78bfa9e97183c5f44f458abe4f9a79fd4110da13ca682e81a49e431564b9b4f198c12183c5604f0b905a2a6a195c0ab06553bd62ac87109de308b45164eed931e367a774c19107ad3b962048b449dc310a421580c29d9b1c3c1e785b89d8f0f5c1c8815b01f20eca761c70b0cc617b42c34ec18cca198c6a84ebd931e161c2c284751ba93a763328e9c9d7318dc10d85fc9d671c2c2f585869d3b1c2c3318dd50b0d3a6e6be85f69d330a2419f4e93a3ce140a2c8c4150b212ee6301860917713a1e38585ad0d393a0e34d869f0cc64772619c415186539d625f925c988718446214e6381f6072a2f6c127005515561518e5f096d04ee310855507a60f5c20e813b0bd91afe1b083630d7d397e1ce964a9cb3182c3048bc29caf24446dc4e539afa12da726d65d122139260a7802a9c87218ca544e418c360c9a71fd7690c2229f262ac39121be31541d84e37a476561c9934e338ac2255a717c3930762429c8688e2b81f604ca714c4dd028d046e0b2811a92970e4c94081bb1295010e0df839300861d0c11092c4991f103c213966f0c3206ac64788689c4f13743664e23810207ca09fc619027d37ee0d586071c451c766fd80810e39389636c88ce9c47215c8a0914c9c431b8437180c28a5b1b849d9852d2461387e84382889c274cb418b4e118e264d42707c2f101b13836410880f2da13826093855712ad381e09690de8a4314841ec4e0386f60df40614e01815a41b26ffc21102bd1c7695085870aba1c740fa433d870a0cf26fdc58d271e161a6fbd70108fd37d6ad3925c9be70cfc1a18def81be0e126f6c2eb23d20b9a6f5d53322f537a6a7c917a9bcf5dd428d4de585ce45dc1754cb18e161c3c6584dd18432596a00ec01d1ba1346600e8d189bbb00746ee4de1803a37a26dcc01d1b7135f600e8d7c9b9700746e54dbd803a36f23c8c01d0f211f1600e87c499c300746704c4d803a31326eac01d2a4d342600e8d088bd700742f54651803a194217cc01d05f10b6600e82d88957007425542b9803a0ae228cc01d0a31130e00e84c2922300744884957803a255a288c01d0a21372600e93a6896f007425b4dbb803a396200cc01d0031013600e804c9b670074bb54da1803a5d926cfc01d2789366600e92629137007444d4d8b803a53026c2c01d2e3535fe00e96689af30074b404d6d803a448a6abc01d2725354e00e96c09aa30074b734d4f803a577a616c01d1859230e00e88c29a9b00749e44d31803a438a697c01d2af1349600e930a8ec300743b04d15803a4902689c01d25c532a600e8ca89a2300748e24d0f803a591a683c01d2bdd341600e926a99f70074a9c4ceb803a50fa648c01d271131ee00e918e924300744904c6b803a48da62dc01d2101315600e9064961f00748284a77803a414a061c01d018500ae00e802a931f0074818494b8f1a4952496c01d01024b9c9939589224607d2489c65527a923e62a785f686474c0422392ae83bb0e4428d41d9810256240fa84bf2c45075630b81d927f643643f881d5064507660ec81dd2d1900d601a8e9491df1eb440888330ce20bc432a86ce91bb02041a148cf8e8e5abc3784035806a20aa440cff51fd2178c74c414188ea05022f4c01d250e070c26a83fb0bd1213618395ad028d20c600e81bf1b661374b2a47fbaa8a1fce06f83828fcb14dc8d947d784c2043494b42d3803a06fc169926c8f9b043486847a5803a35f4b67802a8283007423f9287038605023cfc78d0e211e5e1f281c48f1b00748db4775823e1d9600e8b0e8eb301ec68e4757803a1e7a3a4c30301021d2422b84610a151d2600e95df00560fecb034743803a51c493683031af91c76b0081f68473083c0f382388dbb00740328137005640c4349c4750b0919f600e92ea8c93007468e8307028e1b4438688bb003118e601283032c01167e074835d0709165607c815a8a434cdc0ad451d892e3d42289cc6703063842243c17302de322a05dc551109d02e616282bb1e1502de38d8427064d02a624b8eea80931824a76404788461d22022c4092299010e1c987f2803b4f5c05c80b7086a007421180450e36489c35183dd090e1ac424e80430dae1dea022c049008e011427840438092011c02286a10cc2237436c8e3e803b395c2898521017602a40248043003a1474240854b051d14862ea884d1259147602280430bae4f8c0d1812d1225144e44080bb016e02a42a58e49047e4f2a278cc7b1c65121e02380450086327c1e18c5888a30ad4648444b91de316c1aac16f19010d3e1e083bf1c3d0d266888f4a85f74f54385927885870b0c65342d38e1e35f4187840484c70c1c94084030e1a0e64110914524a908ce38883fd2e29082e38e86dc8413075c67c8c55200107f6386870f0d3a23e461b41db8d9a1b4c1b4971483af50044188cea83a711eca0a41c9a10a49f20b8c419013d05262ea960281eb3f747e586bb1eed03c632f824d0cf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8491884d9018532866508ca5095a3d42650c4b3094a32828f7d4451e1102960529320a3d30da41884f098d9e1b44035878c85870b0c9f28c99056e3c92161cf3b05863c228f1d72d1f4d147628e82b50576330a28ecca705923cea289c51307860efc71c4513a5c23d1a243c4870a2500b6016851ca3c319cc2404f5b8a4e05d27abd1031ac93b1e1c88ec684f734c422a827b09013d3e7ab849d1eb53c0e16482c505763c0a28ecca519421244651402f857600b601684a9093a3d3a016c51d1ea5000e017802d0005261665e8491197d08264c28208965b05cc8f08b2c86ab0d5459651e18952125c72351db8a8246b28e9c53323c9472636c877aa38b160c8c4c4752311470e23d8542a377150c1474ff18e1a198c7f8403584ca00d28dbc46f2aa24e328d6d5c30de92cce3898b32848309041d951a98d2a0f5a2bbd1a90b9215da8d4d48717d513e629e846b09f146862379677295d3d3695385831e9944c638a8849102211bc337870325493d2e2a09130969f3664654939082cf059c23d8f4a963328bc3018a2a905f208c417938b169e2c628cfca310c0e2b5a8ced2f91222367a8cdd2bd11ba0d7412c5199837a00aa759ceb32b6d465e1bb948ca16f10f43784fe58e8e40ba58acb151fc92bfe52b8b79172206ac3e84af995f2182457f4bd794b6181c5d04a7fa16e18243088a7e978b2f14307860917ad464e41187b90af319bc381857883b34feca14810d03b140a69119028a13b08dc61c4bfba13a5b0c3018bfaa2b3353c8ac802a94fb2fec3038a7ca3232ba43048aeea31f1d749068344968b2d143048b48a1ff195c87f4f4d9e9a4a64aca8d12a31b0e7c18184b1880a22ec258518baab62c3c34151899a260eca8c3c411082627128c1c415082626628bdc413147945e63068611141945de20a8411133545d620a8411149945ce85183b2a28b45b48a242018402490a8b8c679264d167e95e859f11b945b6a5f83a908f234928b4c3432a2e0d125e1cbc30a7e2fa28b2c21102b145660dd8dd11a11453e87896fb2495452e9938d3124754516921812f2435450e20a841114812b8e208841315c52f165e2860b17d544fe2a08bd4a27701ec0614407a752101a529c4150812294a88ed477223944e60ae815f020651d26a9c0c11aa542068408a368eeb0e4c3ba46bf86be1afa4a5d1951295223638b888c85a74da41694743a6d21d0a2ccc7190b3114660108518898b1c2c2624ce78062339a670c3a919c129460758a509477009c51d4d3d80be34f2395c55b0e55113622686cea26f1c4c3a04839807620e206ac07d01a944c630696cc893f180424f4db380ca36ca897c2cf2e55354e05a8d5291bf11ac46f478181ee1e0221bc409086d44a61ab9598898b118c2625125aca65b2a6d0d6531b4135feb298d7e9a4b349480451238d5e400a591c8dd16465622890d53b135608c453e511da90a293288dcd11240d2c26209840916112fc6235968728522fc2887d17f0fc1441603f9746a1fb11b45e250f99f92334c24b8fbea1b31c3486c8d12a1ef0d141a1837b063143ce1bd82e690cb219434f50e388de11b44ff4ff18cca3fc2100c201297d1af605986bca1b3122c35050bfa68642ee2af89569a230e4415183d702ae0fdc68850b797d6183453850a78a8e255a852d1951a0d29e6300860d14f1428e387872b1a25427e5ca8609174d4266ac79098a03317b468883b69773009c245901897632ca45d8958f05e62ee25d8d09905e62ec43008bb2931356743048988a13b5b0c5f45099abf22faa3b2cd130ec924de265900e914b22943068936a12b1044b3050838822104c574508180362b9283ec41116cd1eae20887aa84bf0a7412f41d988ce076283dc41116e1373eb318dcf2bc541b636c8aa0a0cb287c30689aa9c33121470c4abd9e322b243058abc8ecb35440128764a0bf198caee505b92223bd23bac77521a14166a5d821d0349415e1bb8a8484bf0c0c12f4dfb881e37ea829c1a701f20692828c52b0dc940f610c91449f2b10bc11d82229eab54847aa41c183822fb42fd870f1ae92fb60e085fc976b35d49624b1d976a2e545f6940716393d2e3858f951b31396672c8f4b17a940e620a8413144940c6514841b150540a696683b2a04b5a8c5ae860f16a5408e8118b890c1e2e4a5d4d00904e63f7a5cbcba90c122e5a811c60b0c122e0a80cc5611655404e38783971655402668983b08443088410e85b69fbf344c33e83b295cb10442098ae49fb73f6c5c9860d14ad1d9e1c9908f1fbe1d9c8534fdf8726423c92383fe9c7f5da471f8be891673f7c4598ac8a00f009c6a8410b8376353c0fa840503e2042c03d93b519213b0e3328ec2a0071964b1c4ce588f20e542f64985930a4fd466b84a719c93ffe07d92c49ffb174c2ab86931fef37541214ff59d7217da7f9cd131fe317b41d94fe98aae17dc2fe8ef50c5a22624b8c97110d13da63088f689fcb2e443028b829fbf18443048a309fbb2a8c39a4fdb8c2255b27ebc40d05e64a9438192609fab0d148dc82ee9f9702b4150951c9f13244434d4f178cee3e22594cf172b36180c5944fb3a08204ca7d2cc2d03ed3e8e32c93c708a658ca7d0cc43148e18345ae457388f215ca7cfc275005509be052826e8ec302b48fb45e18ec2481a2b9c6591dd90b1e97b85e0813f) (q (ReplayFast.packedGroup 6 0x72c0098e2f2a56004c0e585d9038e0edc1d98d1305f2445417092f705a90be668983970e1a1c3c13985d905f22d3491984cb22664bdc18844cb84761624265887c8b1310bc11d803f1392370c4d189a9135a267c9ab899c899717640ac966306231ac416a42f9924a176421784830116132c4ea41c7802624942c881c7222a46e41a880e5027209841d782e11f66479c32a850d14ca0a04217823b2242240491c8eda85031a948d441c78026176449281cb0476071c099802709020a04ae5913301c21a540174281924a0a040998027090216ec2c8842f04761ac406795292e3a1854ba08fd5007e43e417c86a51c7d0be611d86a52242287c6089360850304cc01384810476150c0178fb30d0e47d20e3c241235e0ebc7b18fb48027072c0098393211e43443b38273024e17b405e80c1038e0a046dd92c285034e9492e85d10c6d004e1409115002609cc7f981cb000e0b8497b80271f110a0600982731fe6009c4c7828104760be4188872b0b124a8404589a108a621f4595815c8623009c139898f04760ebc4be8185062125f6013815d242a1dca17cc01304e63fcc013898f050208ec17c897d0e5621f404589a1253634c4bb6497d80260ebc139898f1fe21c4217ccff3004e17440ae4013885e072c11d83b707624de438783952032384c009831105f244548dc80e701ca02ac97b81590b0a114c5958dbf15ea35942e38b7a85f30be40c24311807e10bc2c28d3108ea114c790854306aa2cac317897c85f338f4b7840138762072c1ca937920320edc2c18311222a02ac0ac80130d660be2009c70f1c264bdc00942db9aba3dd2009d1b90156488c217823b01ca039c38782db06563f7c358850d002636fc8ff497d9ebe3f3a16dd0d905b60b52188c3b70b060ec41ca937920321c34340831089972dbc2d4897d08c90c4618895cb1f690c461db83b11f6a1c3c18885830e1a3d8c911920902eb150c7ad84cb02e948267b18583085e08ec017845b0912122c790850b23661ac47ea803f23ff3d7c91343118ba25bc20e5c31104fa346c0e58138a3eb150c2178fd5007e0d547dc8fd1095e33327eac42f090e3f5483bd077030605bc62c50779c0a05cc63f4fd58d4a24020e5c1cb2a553e5688a91b901ca0d1271ec48b0ee5072e188968f072e0e4c38783951fe647fc0e5827d0ba21c7c0ae862f1f2a3f541be8f5086230c4483b91011c7a09cca958e330bb144061c98d130862440283bd52b062238f413985d920ee344c71951a98e26550a017c42f241200bc01f50778a860a0413991f520ed27562a1823b10fa00fc1aa8fb91b2246a44ea50778d62122cb72800704113fa638988569c7b0c441398ff30cce263c71e8fe920ed48d62e189f4a0ef199c140907705c2001c34e908503b5489e1aa8fcea0ef47fc013815d047641dc395887d011626828ffc027244d41de33390769c7b0c441398ff30cce263c1408e3d1fd30e4c3884f63817a02ac1c141c7838e4b12797d4f9237e100271ecff3004e08ec71e872b01163cbc7f489a110fa445405580af0c6a3d8a7f4c66709ba3fa24d0c03f0b2210bc11d81cb1392370c4d489ab13420d5430583770d4a1cda797cff30766009c4c791ff2baa151c2d485889c7b3fcc333898f20ed0c461db83110271339666784971f890c461d883b7062233941a9431187620edc07e908f072a17b491a842f0e1e48dc05680ab015e0c440ac86352202022c7b18e3d1ebe272401f8d951eea0c947974e3daa56423c18885ed0b0638f26dfd07102de36fa838cebf1dba1bac76a4e3d8116150c847823b0d6237b48fd9085005e41c42a1842f0476004c71e92390d4a448291ccebf0dda3b5271ece3d02de3b6a009c90115ea1a940094f6389163d8a91bc3b707620e542f6923707620edc07e908f072a17b491a81cb2de218bc7ca8f519c421ac47a88cdaa46f0ec4386870f211e48dc22d81daa46f0ec42e89012a46b137479051018e1a489468950b5a20242d4176523394c21774015522789ba5db2912c4d30da53f7ea3f85f89803136c91744cb899611924e8d3c308c927264e389991392274c64789d097b348542da4bafa01209dc7ef4b8badb22842589cbaf17162f649ab8b1297772e9c5dd8c0126ba2cba910cbe908d62f528d4cb2d08da11bc2a082b113fd2cb6236846f178100be596802e9913134c8da40b9817232225bad1eb1c651a565ba83af04e6216c343869505d92dd6177868f05c918b63168b7499730b1c97b8cb89e0f0e447d982412351325e64b82c505763c1a64bcc97055e32928f1c9110d413306884968502b1328665e82b5194132f68f18cbd095a12cc7cd4cbd9982129465e51e3a3c6330a4bec97d004e1392679c5e319e548269109209092e12a47e152219f72332424e8fb69c8b39146334e338cc2216e42d8e3300553e66254849d1f31486e38d91c8a38b150429e8ac087530ea48e294bea3130ea40979188a433330cb388fa6a42f150c84285270a16483603e854a9c8b39442548e44a413332c2488ccc900f14f44035203a6221b4a8fdc66108ca475c34b83932e2a1b52474c68d05c90d562a0853d140500bea09835502de503c62e402d805a0ad40178cbf287a124465e480791d2150440351f780d6134c3b251f58906120422a9431004e199c3698369062204cc8684f519c42) (ReplayFast.packedGroup 6 0x5ee0bd8c4b0306374a0bdc17d02f631fa136c26d0e9912667b18de482df12640bd816f1b6d12666e981691c091196aa2838288bf119422f8ce488cb3edc66484a11f75117e2568493199511663308c53240510b6211842116ed0f067b694e2875354f428543a782c20672171d3691afa17e2170ce0507863ad2140cd211a3d09ce0df856509ba17f2062c0c12a49004e00980c5232a2ea41c9968f0036199c847827325a23ea4a95885b0bb1031600980c505c109f62a08b1a818b031435882d50502004c331813904fa114c90b850285030a043588013018a12242458453297e117c011952b0d36176415094b90252471c616968b000e4bcc0ce4281818a198c09cc6b10d31031600980c504fa04e41668ba908a60a0422982c70a0504e6009813905c32ea4166c3a7267d04e60628697002614d4166947d0dca1a2ca9583631f960bb4bad812902710b3622994bf08ba117c13e848b2a561764a5c81da84fb01ac22d8ba8830f212428a92a5102215ba062c187018a004c492827d0d6254ac1d482cd0902004c062818704fa1ac4166886b2a560ea4492842f004e115c22c900f0d3a0b1c0608537229617dc17091c72c1a09840038589120205dc5bd855105c62b9c45b42e38e261fdc3fc881129322c2484c885c85c3373c2ec42cdacbe140c5d4852b0cc6403a13ec925050246242408029004e11640e3827d229606bc95e4281acbe56245d4826f8cce10c49124187818a004c0358ba909a613443588186818b2494062801304de4b44094870f0e1a407c2418465267a355a137c925018a004c140848308fe5c0c0978ce121a6116468d968b04de07dc04381db25ed0a0699f8ba92a5652fc82f85d884df39b4b0092690bed04e6b17819b03ed0316a958013018a4b448e38129297201ac5d48531272e1754358968b25e2009c807945d09ba001cb00819c818b0314009806b1752150c13e8f9508aa1ac410440c5802601ac5d48455297e031407ac5d92a5503169cb801300d62ea4062845516190316009806b175203148098455297e10bc3bc8543051e00f43b180f4818b4e5c0628013286601ac5d485310d62403c26e8c232292426c1d78f63222a09ba062c01300d62ea422a94bf0bb2004c0358ba908c2009c2dc94f902720564055937e806f10b425a900519d1004e01b919500261dd4140959107264e948be80ce807b00f4ad882cd1fde12647f1403d807a03147f5849b1fc10b36252849320010a4607683828503004c01b934d218643448ca877507261ac4a9584830a8648540cc82088447084c82c4037924a00da07ac2e3217900de1708013006e0a0416687651a365a3c1ca827d0522398cb7780f5021a1c34387842f0d6254acb06818716ae16ec0cb8199031a1f8c19f834305d6088c1b88a1b091230dc23286d7058e119c1e0842f0b130c4426586a51ea9132e6698fd1093a3f221e0c90102ee15ec3fb8747164d0b86009803705020b343b28d1b2d1e0e5413e82911cc6441421782e0862333447e3849d1f9d0b86a958f51032e06343f18222850300dc13e968f072a0a04042c1cb063202b405e80c1010a298a140c013006e09f40e58d1b2d1e1c3c38696ef059a1d94358952b2c1a066424182eb13a2421434b86cc84df23a417741cb97fa0cfa0bbc42108462de201bc0372a5503d65358a610bba1d92038cf55225900de038801302ee00dc49286b1269203d41398d510522198c0c380cf22fe32e434c41878cc6428449b40f5876e0ec40cc870d05de0bacae5835f070602bc076900f0a8e143201bd52b085e05dc49285430b2201c4532803704c216ec0c380f505c21ac400985d504e6120c137806f1aa2009c0e5828085c31c545e18c2085031d0439487f50f822c745f88b1317a909be7df826f1fa103d62c8817700e2299401b82610b7603d20e5d76f0cc6552426b900e830f240407ac2810cae1a94845913121f900dea9583b7002606340cb81990baa16ec1d8854300e21c3c709808b071224940bb8a650b2210bc1d282ab0d620bbc1758f6306be40a47ef8383015e4bdc271818701ea00dc2a08bba81eb18bc53286a501ea3f648988be717d6185c5f041878906164448086a50e261ca43e091311c8a0f0457f4071802601c40e583b10e1e1c340c34071aa56004c170807104e647ac6a842f98a82595a038c3b70762047c386839500e200aa170c0130baa05dc17089250906150c33386b105f20824003869c85f3199c842845d03b50b8633380130baa24940bb8483076e0ec40cc870f0a861ac410482ef05d64214aa291fa852348cc530801f1aa109be2a09220839709cc8fb81c70cce4d246a841c78da647a436640379daa3cac6c88f71199a339c01b832504dd061e8fb81da82ef004c0bac12d07661c3c77e415d8c12268a09cc211198100be0178e3902e6333a017c177030e316200bcfcd199e12747e240138476004c05391950d7a445401780171cb602d4058823b0c6a04e483b8291084225144a34139910a22444438875191e222a017ce5b00ca019c43e803f1b8621d2009c01304fa346c09c952b0026346cb4783950bda09f41c98f95085e0e5c11d85830ba205740ba802f08b63c8431781c71ebe00fc7e78fbd095233420e3cf4d0ba25a3c1c9823b072e057438f8fd482eb5a3c13e870f1f2a1c340ba8fb48027))) (q (ReplayFast.packedGroup 6 0x2f0639385412706172440a8dce975b14ecb2b47dd8a86004c35886a51fde150429e841116a512ee79a801305465834a9586b1175a12ec130951e897716ec1518e5f0e260bac02589110d3a121442487dd0d4a12ea5d6c5430cd6120c389957b14ca4094428822f0d4a3fbc2a0853d17822f245d685510e3210841c690ff1f7e2f1486e932b27a62462850d29d107a110c37a509da2be0f640c6819103ed42662a096d8843749e49ea80d9250e0cac10d8d189e6b175ca95494f929e3cd27efc5591fbd417e82f82eaa0cf2424b14505f83260f6280cc99b0c22277a809c26b2d7940164ef860913c9179e13585e71755400665981c4814342c4050937c8ebf18243af45e78bce3c163898f049fe70f5c07c94a89fe30b443a7c0130e9d3f8e1cd82a521cd23be36b88ee94734df451c80d890ab467448888549fc3070400d43838db20712026cf090da614c4026429f85d60bbc14f838320ce5d327eccfc9086536f63c68dbd0da53ed62ab92b11f6a367a7ebc3051e41354e6a994e29c9332a41e983d5054a39227dbc2a32dca37b46548fb718993f56181967884830a7c87941118722007c05886bd022103fe1c88941048203fc1eb83d50d1a1a3c344973e9f9f359c9184fcb8246452a7e4c0ab02a258ea7e3c391048225041eb80ff0d121c427e2c02105113ef6ba586d30dc253527ddc3d707a61a840a891a29f6f055c1eb4fb582621caa1aac5430cd6120c87183551fd510ae05e842b02a225141ec4f4382564272772c4111dc924668f58e2116392456215815107b2483c0d2490981820dbca5648a191122454450891d12123d0c48c415da2f205744d4429b804a0e6c14d94a89f670204afa92e69f4b0c1446e4f9984e609ba7cac4d300550c26040859f11ba4af497381f306020c1490280fb070a0c242844f5b8332066c9734f5186f242520e0d2890e1607027a6c29d05153d2eabe96bf16b93cfeb2f958909a62eba790cbf70f4934563498d149e0b1d04ae991a8905f1b6496591c9105e21a2186c6610619133e06084cf1e7e133c29585029dc7548c8754edb8a4a538a58cd6630032538491d47e5a8621b3c187802a861b388436786cd061a2c620e0c4d527aa51cc0df81c10fc93b1e9ea8e2109aa06e42fd4e459c8a353a3d0c4d52e71078603681e0835706ac3d04eb584ca41126e9c30701be389c68f83a11899011602293d50f821b5c6e940df860e50b416f8d1f00ca343c6bf80c501bd3a6e7178a368eeb53f43ba92d29cc70c1c2c44e45861e35fa0a0c559028242c271ec5dd0bd138be36b891a8bd313540a3884d0e1617a25ebcbd70c1a38ba4e8d19f0c1a2742717c60114b1389e183891b0dc61622706c41522f52c4e8688b13072612c26f2c4150822293a6f0c39f0ee1374e43894fc9b9f11143294dbf8cc2367a6d9c2f120552c1638585f88fab161c3ea858483632c140d8425f84e2097a3b8c6690ee13536009805892c3004c4b04d218026453a262c5310989347e33392248d27156c3494d1b8e2a3f5a688c70f1bc131163078c448e03102438045e580261792672d33d1f49010e8ca804299c32cac8e0474980d21d223d2d3690f491d5e010875690bf1c6442f40df81be36ca668c2f123b22aca665c1471a8e137a664c30724aa22ec7104cc1890a16da65fc8890ab2367a65ccd311d353256995920a991f4daca118c4b8dae4c0a156cf05055a325209bc137034d2d3e23c8b4e98430c0c7764c1190b600ac387848b0b712d3e0928b4e8ba7155c2e981552bf92ff60aa81a097e3087ca21410b9a1e34544c7802b0b06042a4ccc30f1a9906c60d88aee8837106c20c84171331106e4e2841b13352fbe20d841915dd1136183844c97d7069c0d1821102c12f9e1bb8a88977712fc5dd4be180f62f0e710887c97771b5c93e4855854a21541eb90fb02a249925dac123072209dc33e8dbb1ace56225d4c065014e2fba5bbca8b0c122a125b7c3d7031a437a5abc68727e12d3679e83d692bf0194053895e867b01a403280a701660cf2595c01323950ab67828ca3055a32fa593c53f136d2c7633097569633133c0614b1380265d62586c11f00552c267068e9495ff556c692414b837a052a53ec013228929e68be9588881f28c42078ab894c728943068a8a93ab0ec413b8ff293a3180451749c99632181c3088ac6935b0bf48f749a194f229f22aac3dd13e5004e2aa91950726004c15183d721be481c07c8d1129520634a95455580260e44151855507a61af488d49858d4a44c22aac01307220a8c1eb83d3043a1af421980c106de26146588554930b0e441eb83d3043a3b1a054c985088e02a24cfc0ad0a952616a1e8f99130925f618384b092d34e9428549478b9e3d2a4a2d50f241e07ca49bc36f110d249629e913e91d317e410f8fde91231b3c368866709bd222e94081eb05bd221ea8796270bf121f678480690f1a389c015414f8722047c1da814f1cbe21d600381a2905f14e44174045808a1b1481648658a7e22fa420c9d30c1a2662362c2f103521b12054d41327f212a405447758c2a1b5c17d42d3837e2ed41694767a9f24b1410e84008ecb104c420474da906219212fc66504bd0e1e32b83868d2b198436790490d35119607684648b130ffc45d84348adf195c41f451581da482c4b48382894b3b8c77984a9190d) (q (ReplayFast.packedGroup 6 0xe044568eaf128e26063068dd6928f1c4ca6d475f916609943af431f84c2251c90380f50e2619ac18f80cb07ca08c41f38a81212a1a942a08981205e18044238f0b0f9659d420e93bd17e5251e13080f50e2619ac4a3908f063e032c51f85cf18d1251e07a82610cd6251c90380ca928f03d41309207128d0ea61d48542928f1c4c335831f147e0f941f389471525235e1358a96919f1b5c659418788de061a40cca6b14ca18343af86090e56150453883750142119cb5a45358a6a0994133913115d114d629a913104d62a123eec66b0196099416082c504ce2bb430c8cc48f2f1a2446b4759824a07da2cac9bf0e56270a29ad131152d132679382c91935114678e82c919250f561ea8f0308a232321eac2c1055e0b1464e431fa02626bc13389c484bf009401392b11dda176207ac0f5016602c412f831f028a10cc2d3431fa3d603d215fc399250214d4664837d0eb103d607a831f07aa0afc26494630546557c10e86b10732097c20a8fb72a5616ec35882a3002623a42ca8a490276292a3c6ce2510d916562ca8dea857f097c0098411038a542400988f3088a0afa395c6a52131169e151952b0d620f646f8929f2e261a6c2d4966302b514d60dd878c8993104407a431f81ea097c0098ae521020e64151952b0a42557c3308f3c857f1c9c35285cf0a82389440c865281f3004c07c813484fb0afc39540f587aa03d4264825f002654ac2dd85d10a6a261435287130f2e212436c88cf26aa0c7c13e45358a6a261450645358d4a1c4c2a0898518ae2842264c3d501ea097c009866b054654ac35885d10b4e132429a8c41177a3d142d487dc8b4f0a8c1cc94632abe10a42d4869f058e5c5ca70922f1d2655ea264c58b002640144d186030c1211bc50c8bb113fa13242af8bbd0db2169c9ca49a38d4a162c32b9179141a27ec4d186d90c1615041c6842113fe2e2c26082f11755162e5088609144103d61ea80f504be0a6c009866b054654ac35885bb0b16280c38983e5038a01e481090c916c9280e1f280132b9256f46f6828b01020bdc34f945d058e5a9c91d458b84be2cc47af86a50b16285450c8a2117621c64302882f1405162e3008541143a162c50940f597e203d2474c2a3177a54cc4748c958e161c3c7214c4187ca3e8207ac25f01e92fc612f8bf10d622ef25f8d53317e23f7a5dec2a3126f557c1eb83d928b624dc66d4bb1883a1084a3189fc9757098413588dd13992cc6352825f00261c4ca9585bb165227945109577109238944e94b29a91a111ca6d4b1f8c3615042c5c719178d0f561ea82a32a561ac4330869d2dca16846df453587ca3d2a1eac25f0a4105062ac821b24f24a1c386832b2a6641bc1ea814121b91486a9586b10546198434d86e31c860e64387869d0a6a479400985d92c6e42142c582bf03b647b46f694d1067244544a280ab0a412c5e3ce8d1489931b6439a86a5099129a6269958881f30e7407c903e904b45549aa425f84be02d4059806b004601a4151960d0d62123c8f6869e8af311bc389908b0e820eac41287f50af123de2a885bf2b2517062e094b291d7150442f480f8732493a39bc46f210514561bb85410e6d133e9be84cf241a42c225dc4bf11d50bae2a895810175097e12f846709763cd4009866b0546397cb06952b0d6209bc1758a690a2a1c2c33188d7253e23dc0a8915f18611456b198029051509be1738c4d12221a7484284890a2a0bda12fd60d04be3cd425d866b00260a8c3588e5f04de0b9c62689110d3a4214244845d23ca567cac48a4284df004c1758ae484bf3cd425d826f04bd1f863be8539257d177e30d958522a109be151960d0d62397c13782e7189a244434e908509120bdc8f2851580fe177a17bd08505ee142a173c2e712223e24b19869d035e114c3f0426f8d6254ac2dd960d0546004c389866b05d629a413081870c121a9413086751042203c137866b0a2a52945d8885119c114565988515038909be330826f2c6529a61738c9520bd10ae2e18b2c84bf12ec79a80130e260a8cb06952b0d6216ec12f8b5d17ba1c64352851516362c5c410881110464504424883d08560e64a31955f1dd204ec20e818d17c620bc9738e3d14fd10ae352960d17ba1c640098b5d0546397c2158bb3188229ac1c6902b105e29841788a7f189a07e228acb292219097e79a84bb0d62583415187130a2a097c3529089162d097e1518e5f2a56183453483992abe097c774818d25ce395c5354a698d620a8c72f960d085629a46208a6b0e321a94428882f2eda1354538442b8d6254ac15180811eb610ac84e8c30962f19ac33a866f04c21954173869b0d3a06bc88745158d6254ac2dd960d0546004c389866b05d6145458b8b2d16b12c5e3898b2d162e1a945d54515802614545a28b59232218a435285411fca21b228acb1f177a373c58b42eb8d6254ac151839928c6557c214819318620bac900851523ce14325decb1f104240d45de8dcf8d4a2ca25dec62916052ca6411883d10561ec413583772be252cc19985390dae01b428682f70d3d2c7e58f8bbd16512c7e42886a5221a4e2c3378b1f0caa2f2626a81da977b1a948864b2d8e32186c4b2954a8fbb1a7c8d1971289773cd42a184bb05465834358846f08da2cb43528bbd0a82186c38c901d215e1b5c74144bb9e6a12ec33584830fb9) (ReplayFast.packedGroup 6 0x604050908f0ce60bf424087c50e165114aae80ce814329ac532866b14be2984b638a7f0902028228ad0e11c0e0cc4459866b0a6a1a8c40c433191661d7c13281819636184451e414f80920c7c335851500920c7c198818101ea0e043358e0721c20e440a792070e9e437c33984810f8a0f4c1eb907f0e163f24a2494451212147431dc4332aba033c2a18ca08a2b0e4428a453587221c8428ac74f16dd060670390e1072203d43359039030216ec39086a3240e1d3cb3d969107a615dc434841d288a1b7c8d441818e6e14540c04331adc20c7e024831f06620eb607a866b051a0eb40aa85d50e4214d4377863b07c63d2c8128b5d06f2157c53397250dae1b6434393d5038918ee1c0866b051a180430483e316b618ec57446ef87022af45bb86ef15920ddc3018a6715ae1b5c36c8cb315bd1bbe3008609158e18ee1bb8d0d0a823c8c8de8f288a6b1a8c07a85350c76281c1f194cf16b918ee07a86a30a6a0e04335828d0e260de479285c92106523229ad0950a6a533c5644535a12a5a4441e83810cd60a3429a85c92c8a2a1229acf2506ee06021d6c3810cd60a3437787210c760eb429a83e323222d741b994c31e4914d61f19285144646421d6c3ad0a6a18242e18ac48c771a8c3a987710c761e461f192848ea71a8c38990950ee25a44b3d8535107a15dc424875311de52ca377c6ef0ee20eb435483e31e9640948c88fa116ba3f841b98b4914ce5b1c36b9000875b19ac1468a9d15922a2c56883ad11662af4352846f06ee154438c8fe10cea513c55c88210dae1b64446891315bd1dc639b86a907c62d948d08b5c8e6f2b2456886a523411bbe2dd85350d5218ec30483e31e9640945ac872b0a821c6430d86b7838a233c857463b8e260f8c31d84132d22205443487412352177c3fa870315ce2d6231dcaeb23422ba229ac3810cd60a3484a81810a2a182456283770a82186c79185291e4d145635285148663012428280490cd603d42678381063e0a343178331075a0f8c03c8aef06ee3c9a1d6c62f07022a2c5688ad706ee18847934331809219ac2eb80f5099e18bc1c0831f051a0cc430083ad0c763c9c29a8be6875b18bc1c08f251e6e0ddc3f34331809219ac2eb872101ea133c31783810d460c7c1468331075a0f8c03c8534875b19ac1468713212a46a4845967b0e821c1423387b30b0a1634387855d0ab604346ea83ad10aa0a943b881c48a6b132482e8db5129d0cc633580f51d3a0e04351828d0e263c942a08f3320ba150c64c8ebd0d260b241529055212a209218fc04901ea1c4c33580cb063e1adc37787210d4614d419887528a6b0e0439086a30d6e19ac29a8f5115ca1cdc1cc91e71f391bbe07a85bb0baa1a9435b866b019614d42089083088a10e496e92c68d6f19ac06586090d6e099446b46b796ee099c8c8431f809203d42eb87210d460e04267831f0a0b155c3ce8790899f175c74e855925864a84862879d2b3e3d9cb9b431f8cd6032c31784cf0c020c7a267cf0b105a0994576431f8e260c7c198c413232d0c7e3f3831f0582099c7d785c315d50c7e389909508562a1a0c3c391240e437c09191a7295106063898b77030e2a12024c31f0a0a01240c083e7141a274c354837908de299c33a882b0f6220cc17886d70db25d2c510418187ce1a9c1bc85412d6a1bd4871846f107a273441187a908265d0c33888332d22162c32a82f10c02036450540498a0a060418f80f50cd6012456489bf15161a942e6846f06ee104c8989583289e22cc78c8ad70db2481c7f08adf0ce6120426740498d6e173c11886a50a821bbcb22883d108e01243d487cb066224e4b3a46ef8a822ddca138a848d6f26e44d786090b921a9420991308a0b03d418f81810dde5b8c1c8866b0d6e38341f389a913a61aa4282860714321e642ac928b0f3a4be42f6450586f21c4c282904523521d9451082f10caa522a35bc0f50dde5b8c1c883e723061c4c35487b50d6e208cb4886710c02183432a8ef5134d1ed68c1884106f25232377d6e3115a40e411d83810e2619ac37789bf14622a2c35283772bda01643cc8c7d13a24abc254908a8ddf5b8c81c86ef115a08ec33585cf0f6a17442ab8ce11d611ed681c86ef0b9e19ac3da89d10f32251a3dac5cf13451bbe38989af132e1a942a083770c1a4aba0edc3e707c627120c0c0f5063e06040ed83e707c6461c4ef9005195e26120edc981212a076c35dccaf07ca17244dc41db8e261aec1f281db152d1aee38989b903b718240c3418181ea19ac4c0828d063e06043ea85d12c6a155c31e872108ce043409286a30cea33ac4888eb30f3a20ac411838915ca345467d87b5107a0eb42a1854103b61bbc7988e13038a1aec78947d581ea0e044c0866b051a1f541bc83e707c659347938541065641bc79147d581ea260484a87d513f725441f285c313751f5607a866b13021f54305860113f60f9454a8a9b0e5605040e249fb8cd616544db814113791f563899691102a1e5c118951a8f2f2cb44dd418181ea260418f866b030217442ab87210b0e1f540988fb502ae1e5a4c0c98107ce0f8c4f24981937e0f9454e41818cd60a341c086a5146e27ec4a883e3047622b475789810b763c142f38181135d27ee51b866b051a251c4d1860d134b0f9c1f1899a93475a4440a85410ca6269432549478476)))) (q (q (ReplayFast.packedGroup 6 0xf642bcc559162d156e25c853587c6156a0a0c04f0c1203d40a0822f87b206061f185348283013c300860b0ba208bc35483e303020d540a0855b87ce27720a0c66b02822c7c0e2435587ce278a117c0f5009e183405c86010c160124335842b0ab208bc3ce84b902820d5225cc9b707ca2a52215c9bd07ca2a6a1ecc5df152d0d56144919a817326944cb83e5144d013e02480f5009e02e41c890df21c231547039207023e00a41aa855b0e4241e490a866307ee394cad18d110d46481c13090df21c20e4439b837907b210ac25c8d2308de0a3c2bbc5392d690f661ec841d084210045d9455ba1be481c1308c550052047c70390e10b7617540c68dc1083a394c1ec842b8e6e1a9c4c291a1082a29d21ecc71317ba29b45f184152a5d0d5602780b91c0e012462a83d90e42437c870839101ea0fdc08f80291ca6568c1aa84b90b9210aa25cc6a3240e098486f90e1072237041eb8c511f921a342198fcf2aea15dc17886d9161110ae02780b91c0e0f641c8804918aa1c8433580f507ee437c08f80291ca642a487092070d4641e490a862f06aa198cad18d111a460624215845f07a21a847dd86d716261ce43c685768857481c1308c550052437c08f8391083a10e42108ec9080259ec5db83351b790f6602480b9009e315401490df023e394c2ea85bb1c0e438407a835588561c4c8548c3314561aa41bc91da84cf4b5421f93e883f316f435d40cf86aa2b2205cc0b9009e012406781f91fc6099a0fcc0f50baa1c8435183d906aa175439086a302aa0f8c0fc855b2a1107e623786a30e262ccc8458729109238440e282610f821d1c38284b903f236cc5a443d994e62b242bc8a9c84cf013c06785d50e421a8c0aa83d904cd156e21c95d109721a3c0e285b71c4a1b6430a886d0e71099e024804f0172033c2ea872104ce1a8c389854107c60de495786f51dca111442283992ba2206c34490752aa62d6a25cc6610971099e351826689735744346925484cf055407a87130cd6099c1ecc5c908de4e0c39285410fb2185466084b884cf2a5c2a0841126aa1ca495786d70db21f041b8843d159a3a6448d8cd0819f02e402480f5019e0f641aa86a90ee2099c1608b65298652bc47b93810fea071441e86f1226e1b5c48d950887b329cc5648ad1295e1fd489b40cf87b21aa42ad8791019d156e1ec84c30b861c4c2a084bc89870f8c5ac44bd8c36217c21c912c87b30f64215c5c90a290f6607a8713152e2b14208842a86ab0f8c5ae40b9809e141402785d70cd603d43908e9d099e1a8c024871302ae04ac1cd8ebd131e3bb4144959f0b0a0214521846708aa48c436b80b910ba212484587ef0e8e0d5416086f086ab323c56040b98092013c2eb866b01ea055c39084cf1d3a04ac1cd898f2b3e3af4144808503960c042c2918f1dda1154918868d122a24642a1862f06aa0f54074915f2c920f8c21f90b301710e6e014839b054a1e748c6945b20ce0f4a1aac04f0cd603d42eb8721099e01240ab812b0c5e3a7435187131d7a263c77682890a86567c2c281cb231e021418f84550602212491887470dae1a3448a926507b2062485b964882af175c74e84cf1dfa1634387855d0ab63ddc0a8898f054a47341e98909086630848f88f43070a4dd2027c4bd0092481c13b839106aa38cc86f84c3009e055c381872b021a1d4c39085bb07ce1aa43af435582ae12f402490df240e013c2ec87790e420d547e3475fa36e2882395c3e714191c0e02484bd240e09dc02781570e0609841c88e330ebe1c842dd872b0d4e033a395c6a90e551d7e903827721be130c3a9c0f50ea51cae2a083e717151c0e07a804921be481c2ec8a090e4203fc1aacbb507ce0d520abc0f50092013c25e8157240e09dc13090df021a0e444df8ac908de17342bd87f710224c3456f8b750e6d055e07a8049009e12f486f920704ee1c0c1c88dcb0cd6479c130872b0986353471984b70a2216540ab823b08de112a3a9c0ff0a225132395c72b16ea2b32381cd4d240e437c1c8866b0bb21c847e38bb523ce2ebc2a186efa42a0a3a35dcb2d08724b922efc3e5137112f602780f5130212f435485df07c632ba2efc3e3019e14d61f389de897b260435d84bd152e14562378bc10d4a053a25ec41107ca26144dc433188de4e0c050414fa54a1c0c70840cf88de4e0c2a080a18fb244bc25e404f809e5b8c024839113aa248486f407f80fe030a027c0f51302033c354804f0b761c8405085572c6a119c0a783310b9e23ca050c3e312a1013e07a8981019e1aa405085d10aae1c843ce858508ce01640a7804f06630e64adb954d1a0e4244b2e404f91e6290c2a0804f1a2a150c67a40a18d5203d4050898083030f9c4f040cf8d4a03d406785bb13f6155c2c28467029e0c7c20884151d66289a0a7c5570f3a1c4c42b8e11206a195437e93911dda122caea8ddd0c2a0f3c8aa8732819f03d40a78399019e17442ab95b70e42424472640cf8e26033c2088a990a8210e442f40cf90ba215c067881b206a177c54c414f81ea1c4c0a78181063f10242088a92830317442ab858508ce1e743898e110caa1bf4776848b2baa18544b296a8829f053c54c8a9308122cb20a7c411019f0f943cb40a187ce0f8c1bc964d23b501263358049063e3fc429a86a31c0e43841c880f5029e29ac53283310a2a) (q (ReplayFast.packedGroup 6 0x4ec01c824105461ac472f826f05ce09c46dd917f28b9090679a813b807204ec13f838b0d6653742d3829b2e625bac39082410cba1c2c3b785d91bd63664b159475021610ca09dc04902760eb4261860b0a7e01241d685350b86148442f413b80720e2c04082f700920eb429a85c305461ac4474945d02762f6a1c5c38b00aa00e22d3c6b329ba1c8423d85d8871701241d6853522420e2c2e180490a6a1c641d6861b064e148620e85210b4d198e42e87f92d0d18c626a87688bcf25c439a416782ce58e22cec55f0b39177ead58f7e8ba71dac42c459d8cb62f222c5c5c32b8d00de01b93048af3091c43786288a2312fc81341db89a2076a192cca91e2d0bae614935484970c947b240f98cb64f5201cc03901f2012412581150d5a191c1754471a67657da08ac11516e1092e12580f908e212e62ea8a0088e3092c01c82ea88d30de430d91ac85d71ab49f9940b29ca541c04e8fa2849700e407c80490496180430482eb099e0eaea4b8b5e85d747f4adf424b809200e43d5854101f2092c2ea87210d461414113966b294e2bc2125c04900721eac2a0810f0b86092c14fc2271659092e02480f90bae133c14f410f96ce0f8c569403988a200e2047c6d710f900e607c960d007101de2e4837719e100e602487ab01f2058c1dc8511044e12e45b8898713162cbc5fa8be9007215e45fd40398b7e15447b4871906ee5964952885d10921ca417580bb08e211a440087ad0f96043c1d588330666092c39f873b0eda1d5403b94170072023c2249271255e050c39884950b3912e602484b90af25b0a25cc579097115f6123886e8af31ac4a9582a310a224dc3ce8193132912e60248579044e150425c45798b925222288cf3501f10a7e14f84b98f5601c214fc62f0e2e01e461540f9809203e45b9829f0d5a196439093f328164ac4a838f6a885758d45a7863c853f03e40248b73053e1764500429f809203e45b986ad0cb21c8411f940a81f3114421580490f560eb4358952b0b7612e42e882270a2203e4a6d822503ee46e4618829f0d7e480225cd52b0b761ac402483ad0a4223a429a85a71eaa12e438c841d064e44f438b84c88a6b2d9c1f28a168a230eb4304904e899308c44f344c3940a0f945aa44b9875a1804b1095be885710ac35686590e424fcca05845129ca541c04e8b4d1c851146356940b27e6196415193c710c6114c7cf41818e2a0604617442b946e01245b9952b0b760eb41c591210856174411394da885701245b9952b0b761ac41d6838b224208ec474862f1eaa305c9b043ad96e20f9450f438b8c1a293c1f2906486eb1c5c54f435588ee32a211fc57d08f2367a113c7150e2e2d7a0edc56528c2477c2fb41418cce05020aec9210bd90506714897c827b0a9c1e8962481eb1c4c11340a3a64e48ec23384bf2b510126051804901ea19ac1c880b300d222a44af874f07a5028e0ae80490146051409e866b01ea3f1419e85dd0281051605a80b3016201ac03385d52366051462f415d827a19ac07a80491f8a028c05980a7070a0cf4b5b8f010759050605880b50c6219ac0118481014e015c7e295630fba1144264936508de259a09ec66b01ea01247e280a3016602c405387131112175c9b885d3028a58441c2813d028212e442e880b07c622820a0c8890cd63f1403788c72d6e27442f340a38092008407a866b0146481c4b08286822322241c880b5016204442e885570c6a1c8438886872ba9028e0a0866b01ea01247e280a7222202c4032801f00ce057409a823f1752269405182c5186905760a08049016a02c407a866b11120d5431a8fc50166029c035806500d20cf41c281db1e0239ac1ba8f110bc63c9a0a0c04901ea231c1f28878809f0a9464a404987160504024920704ee437c027815d21c2047c7298a6a82bb0e2c0a08049240e09dc13090df0722013c07a842b1b72130c28883e702b9130e4598abd175e134453c442b94d655ec7e5853907b20f9c35383790dea5ad441e846710463cfc74a858a87b30f64564860315ad0f663008609158d0e2e0a08049240e09dc86f81271ca603d402781410092437c903827707b2049c1c8898f0f3e5b8c1308a7b0db20e2a1ecc1272dc6394c4e841418282013c02480f507b210ac29a80cf098615e41f190248af3020435380cf0cd61cac1f181c5257e11bc29c877c89870f8c621442b81ea22cc5648abd0c062b5c0408ac90cd61cac352846f0fc22b7a1ecc3d9009e012407a866b0856133c1ec804f009203d433586f109730f8cade442b899e1bc44e843d9828203d44c0435586aa10aa0a0c04f009203d40a084c30e421a8c33183d9097214d42a085df0cd61cac2bc86570db2081e3be820729b11cae04083092bae4df21ecc721009e182430080f5158e0f640aa855f0b6a1a1c2458d9e8e07237495e846706ba4814993466381ea012402781410cd6198c378804f07c6133cade46638c1a180433186f1a18e1aee09581568cc7133c51745df87c65a8a261c04f01ea05042eb85d507b218242a084c30d4e186c38c8bc7215e1b5c2bc974b24621c7c84293c28af30f8c0e2453587c63d2a25cc6090c1a0f8c52343d98c12180455e8ac5158e1a942a0861b0e322f1c85788cf1599050602786090c1a180430580f5028202e41ec83550a6a15e40c0435587c60d521ecc42b0972) (ReplayFast.packedGroup 6 0x46d4629931084131c5c20c884883bb1aacb9741879bce123a0c0d041026a2c3c1d7900c82e30fe497d415d817a35020abc2392b7105561bc8377150d054665a8f7d092e3dea0a2c0132df616241b5924a82833b7c2518c80822303048c040ff8b120d8492540c983ee0e2c0fa40a9a42602f401c4085ab66100203fd3a509bd01be4cb8611137101263898715159500e60748384806f39b4a71402d8a6e469200fc02d003e00dc01c86bd250500e6016801f006e43842638391002602d405980a71c0e0e142a5805703ba00e4baf88d08073479c0544037803e00dc0a2802c806f007c01680b50166008c024803700725d7c24788d08073247c1f188da806f00b40118f35054600dc016806f0092247c4ba898d12d6089c20886090b7a2ca201bc6590d5e58ca00fc037005a007c088933f128100de01680372ebe02d4059806900421b94b7e895b12be0a1201bc02d0092224c1f283e7123e004c46d402d805a00dc01c86590bc100e6016803707220fdc01c82d118aa1d3a01cc02d006e0e441fb80130092021401c8e092d261c5403f8277175e00ac42d8f072cba16ec0aa83e7135631a450f407f809200dc009802d072200e470496930e2a021417e83811656469c488855f07ae2fec79e8e870b5a1a8c8f180590dae01fc28e85c90b9a287a03fc765151901c6932915f068100b601b802d007201c408f812d07225a0c356918b251d01c601b802d072200e47f982a50cb20e44500825f1b76502a016c03701fe00e408f815118aa00a47299207122204b408690e10722004c024807100fe0f5c1e98d2329d21c4422b845d1f761a840a0842919fa4144016407f81fe00dc01c811f02a231540148e53240e244409690e107220a9c00380c9242a41e46b386990412150cbcb852b00fe142a064d207000e0a9c870812d00520e44346868f1f9e055cacf957520f234449d483d10e3e06947b680c882af1a3c9038007054e0e4400981570e22115c7ec815d240a0a3a0aec62f009237049cf8f551d91055e3478007054e04b48708013031a065c6e0932b08660e14bcb90790151054601b8013070203fc01c811f122204b408690e107220124038815707ae0f4c0a8818d1a461c441ea851d0ce651148f089090c7641fa0abc74f006d055656e8a3315961c54634413b86f20ddc54640ff806e03fc903839121be3fcc00381230026061cb7185d90e421a3c04e8bb50bb246ea07fc037002600e409d80ff141d04f661d8ef71dfe1bac765413b806e0e447f982a502b904561419206821f1c5440e4085a40e00da038cad315ba099c5654039a1be00de01b8039010a01c409d842b021e582439085bb0baa01644c081810a821964a05825f1b9604d41aa83991952156c2a1848b2dca3b341e78615056223cc9b1410f8d5a021204fc52f0c6900de0428659013e00e4038813b2dfa502c3568a0104f23e8c2eb82a7000e0454954921108fa42ac9478399079e0f2c22994df02aa00dc1c2833b274100de3f185430772043c01b8807027a1aac56b862115a104f601b84cb041a04f20aaccb9208e0fb2087c7e30732150c0b18541021e0ce460e9601073504f680e8e5119f240447d58fd11ff2018c1a6873c821f15042a181cf17ca598c149810f006e1aac56741158cb20204aad8c1d053e04246cf410f9ca23e1475487811fa1033e2238cbc8193538c14740b98b7e2b4204fc0850cb2502c500823f0bb1021604f80710276012408a8b730a82175439090c7075618242e4822702aa02140ab855f1a1a5c9430a912d0d0e567c5a5409f80e204ec01c8049022a2dcc08786bb075602e404f846b175902e62a881150c1215042e18b730102186cb2b864b08ce205499387b9075215d411b810d1871027e56183e316a901c604f803900e21ab4b04409f80e2280404f85d50171027e0388a01045e01c432c80b9007204ec2dd940b0d5a5bf42338fa304c2001c09e8543251e312485592110fa611f4acf8389079e5db4229819d044a027c31780cf006e03240b88078813f18bc53285430a82194c40a87b9013e532c01b413dadfa502c3568fa3000e0a9c32c847706aa367c14f8e491b7241fc0848105027a4a04202819d06723db417b88d0845f01c411780b887370e6c223843f1f1d0e6e762843d1da908be4c785d71dfa161423c8dd4817304ec038940b0d5a15cc11787210cb2260405c85d910b60e641aa8a43188a156a14fd609005501c609d804900e2379408a8b730a0a089c1d585c91c7e01245b985d50e421a8c5948114810b17540aa8085021a3dda042c619219e4fea038c0490276045408785c316e6379403884cf1c7e0a7a038c049027604542a0810f0b8637944d08085044e01c20abcad907c62db2042c04902762dcc08a80390bae055c39081211d3a0e6c75e8dd50512263c2a189252a9a4be40e580850b0a0e24178918f1a6248c436b868d192e2aec5678cc685370a6c951413b8276583409d80390d623eda1c5c20f24250b9e2dd952a853743349fd426f8ba254aa09dc03900aa04ea120c6d924c104ee024813b04823964113826f17ea2f7c5e5907d124a172403888df225a596425f861511f109be024813b04823964113826f20f62f543318be884df090409d86b12a5616ec38c80491cb2186c492885f0c96107440b94632e261ffc70c89288277))) (q (ReplayFast.packedGroup 6 0x836106925086ab1ab41aa414b810a142c55e957b063611dc2ad902502960b3402783dd2045013e870804e8ab7007c1ed9022841b135410644cf85e60e1a1e8cb3f0c122ce21c3c6d90e4e0f421b2cadf0c122b3215ccab90c122aca138cb790c122dfa047c08126fa023c9ea82030e1a36ea131c2b918d648ea128c1bf060e098a042c01f04a2021400984cf232109460428b77003e0f7457c404f8722467472990bf009d023e0de8567250d02161ec847704e20e1c07e85dd011e09440df80851c460e642cf840523aa517c3a487c484a30f640478477070e177407e82710ab64754a2f802b04e2023c23b838701fa17742ad945f23aa093c129824d04a24dd41b281110a0a42fca56455b810203f418488dd257a45a4088835d02ba31ec01492050a6b1204872408581fa06fc711859f010a475468741b387b62a5a047c477070e03f41388535011e06cc30483dd159506ce07e83dd15b9023e29a8477070e17742ad804304e21c8c3938577154616943048ab9071e1c6c0478adf0cae1b6496583d110d20bc4411875b11ba15b40d945a588ee0e1c2ee855b008609c42bb8aa30a6a0204aaa872715661c6c047838f0a0a2b3436c882f07a21a8c17888dd26ea43bc7c4457787ba14d2047c0812aaa0c242658277011d14d623b83870bba156c07e82710ae614d484f4573954e1824556453588ee0e1c2ee855b04e20de435385730a6a2e5a2b9c081061213549be82612476119c2bb455b81025554903839104ee36ec5d784d12b1114d623b838704e2195c29a8823107a2c0229ac6710cde09843814387870e007c811438784e20f7455e42718bba11dc285808104e20e1cbcb91df17ee14d41d481db189a441229ac0fd09f617dc38791e6870f03f471b427188ee03f42ee8271003e3d142af93991c064dd41c3932d04b202b42a593272356452a285c01f0026142a1c3c4770e860bc423b86150a6a2f1472c8387204514d617f8303037e1774711808518d60e848a54271803e004c23b8bcf0bba1ac4330852d0a6a18542b980d90d9e1b4c72c90230dae1b8ca3c94330bde1c6c39984030e2221b42ad874704e235222b9c01306020c1c1828db90ab70e8c08393bf208230b461145358cc2177400984770a6a14841be8ec70a1514d61388f208a433f5c19f450ba0460f6c81243d987b2007c1ed89888a0b14141b18b188a0b4af4327937487b33d2c00983d9003e0f744c444cf87b62be2265c71b0e4e109c39a88690f765c84362914c88ef007c7ed847707b63e8223bc01f1fb6004c1ee88b286ab502c32c83550e2236e4078885085fb054ca73423799520f4a07ec0fd25ce388c07d823711ba4dd413c827f18ea452a11bc0fd25ce388c07d84cf00ce020411b82fd08ee1e54ac493a507fa544c97d423781fa4b9c71180fb099e019c2658d990d0211dc0158303046d132e95e835d01fa388c03392e701f61a0c26781bf04b217d491d86b3240908de87580ab017e544c26540fd81fa08dc267865b2081133e267975f05fa3e9401544cf88ee29a211bc521010207d407e975f0cb6141411ac109218103f604080fd046a08dc28593270a124dbc23b853503ea156c13c827f05fa06ec0de84cf2a2a030401c93748ab702040fa850911ba4af463d859f099a18e487b81bb229514d607e850b264e11dc9b7811d0a09142e07e93490a16156c2b985350b3d15ce28593492c120a7c07e850b010204740fa81bb021206f40839169196e19dc388455b810209fc35993712c120a7c8b4811d2a6914d6040867905fa57cc65b450baab611dcac485250a1514860408029004e11dc8a59561075103f673685210a16556c07e4521a47603ac26540fda692141473680fd09cd142e35994e322e2167a282c29f05fa1acc2cf40fd810206f42b38bf703ea294410a80fd264e484c38886772579133e77187952331132e2a5923a875b2f4c1d6426384c651c21c2c3790e26104c75a422b84560e12263c6010b49130e0e1918a89831864a638c4b2d39127e731924f06de252a23ec9c1003e0f7c557445d9a160a02123cadd15a61174437881b15a62b7423e8247146511f6437881b08f3186c2e1904c848f2b74569861b048e2b0c2e19162848f2b74569861b0b86091c565854108ba21bc40d87a32ae62704112976688bb41b455091510c5211e4570424788ba091c570886f20d9117630d845d0fe240d455091510c5211e636b841d279a2aea22ec0810aa216f430492df1e72043423392e726fa56241128ad9097e127a226c01f13e20f744dd442ba3d6388207fc39301fd10a630d952d1541089e389822688330ddc577434f845618343294349869e0d221f6c5db0c5d0f461f787c110e21f2426043cf97f249f4831977287971c4c1bb841302da44f495787c70c8a11220fcc71503f10ebeb7d8bf8875b17a41838c891a1e4a0445d8e27206636fa1d5c12f22e50e6e2ea8bfc8717196c5e9830706a6113406c975c870b172c14d434d803e10ba19dd74b2df62c720e4c1c929bd0c564ec83dd13610bf613c802a82b7056c697815885a32a641ed8aa885631c4484381071a610a9e0b18058854716d42db855f2135057e8ab815e8527006c18a425f803e4b120a0c141092a12bc641423f8e2632b4b3d884908ce09844138b2284734a043868146845f1c146d986de841b) (q (ReplayFast.packedGroup 6 0x32bc01d89dd13ca5c7c4ef803529b6261488e89e7009603f401f89c500a6278a01dd71f13ca00d440e881513be32bc01d4053806a277c4f284132e3e447439487b106ee0294199806d00a502964f284130e821fd42a9826115ce5bf44f340538aa608940fb81f3021a06a44278643012500fe204911d0462217440d803b13ba150489686150d462124408855f007e49e426494910389012e204885d103600ec4ee881d107a44c44f380fd2c8a271201fc0fd138a21fc204855f24f22fdc0e285df0d060bcc4d8826106e6411201dc46b2cb2237c8b195830a9e12fc30a85f713c500c62a981d8802303a411e400f8062003c00b801115463d1c0528ccf00764424025802f1f2200fc029403b80620044551800f014a333c00b8ed70306014c09489b3217a00ec28940a58022003c00b89eb0a260a9c4d9812900a7003c00b803100222a8c0298ccf032a27ac76b8513010728a41168aac80a7003c00b803100222a8c7a380531f22012c85e405380620044551810d001e005c1b88053044a442490e85131c723a445298a291366445c224812d21261f1c55387510f0a184462381e480a7003c00b803100222a8c7a383a51dae014c6c9815d07024b3418d934500e9014e04195cb1e5a0c6c0528ce6809703441a59109243a38e48858e90807f04a4054403b82ba46ba008c00f002e012c8ad83e70062003c00b8053087e00fc08f80c7221204a421f80c72d7600447009204802310fc06380e900760abc15d8c9918e6020c00880cd187d00ee21f80c701d20f741f38f59194e39bc70e80d30076017c1029117223e00446818f5c819b081402f83dd07ce0d5c15d8cff18c633d428b80f7019a4462063ceb70576321a029cf470576333a018c00f2496423c0188335070100c6868800f28b20e4c00b80311f223cec1df835700a642f42128195221256ec1078cc31c5a05cc88380c7226a361a029c00f002e4344025c51d032a42f2018c00f002e00c4868843d217a3d1c0ca910901ba0ad41a58ccf0a2600bc6c98c470e96444c14b4031801e51648688393217a56ec90f400f885e00c41c986bd21a2003c08f8b210096014c0c4821d28ae4b4485d82fc809710bc01883930096162400792d11642014602b8e010349012e0078b21018a3244aec400f964210bc018908f009643441308393002e44440ab91bf030a14740078a0113825d242ca400f806210bc84790d1164244448df839302ae061400b804b0a3a26cc35e858906de01448688393080a03ec84786d91386280448d86610fca2cac350800f0da901467ae83c31ca9012e16580fe806300c45908056806300c41b0805106ce012c19f8a0105110146217803106ce0d8400b851d0096014406780b306de2c84142826d1aca44cc04391592862006a067c0cf050a3d5c13640cf868207b47004051802e00c41b0851d2086012c1b380bd16420314a5d864700a20cfc74c86790a96033c25240518062005c1b0851d20860d9c1b790531e12012c2178b21050a006c13691331ac9012e01880bd004a012c0b1815900a2061411181308097009400b803106c214741b7836704260f6cb6982211e12012c5584221844200c2109c01700620d8428e836f06ce26c41108212844700a401081e71a110886014802500420d841b78367017a10bc7008f091a12006c96c83408427009478481c500971b646f14031886a50bc10981a50719005e00b8b2106d65d1421a87210d1e088402b8222802f0acc02596fb002e09141d2924b15463cb49ac833f15060f7c85e89af0062471c6678a250582451c0ca82a9076a356405e9222848b005c159804b2df609149ac833f04d9091600b82b300965bec55182c5048a1d7419f8d6504d90b16b7d967884db2a041ed8a82848b0acc15480ad01821c84347854b087a486200bc04b28d2093400380ad01821c84500868f0a96005c5518d21051100c60188f73048a3e449ac826d2f250b06b5b80292011012e15982c100960b2416282cf1f623c94a3480ad01821a3c2a5921885670d7c6f782b307010b0616080571b6a2c8485e42c199860b0464c90f1087a333a111c21d0426088c1c6c185062b5b4c18a4223803e088a1b2c01f17260f6c1ee8b5d00262b2215ccd9f2759060633b818084e30feca6b426b9d7218ba106c6c92095081e2ed84e681e303c46e2414b8e361cd496586d70d9a270a042c65701024afc29c8206806b11dc042831b0296006c01a826b07b62d1410681c484d7004c23b80850636052c00d803507ba0ae41b2820d871e107c267414b8296021418d8477041a3f841ec420d87b200d40a5820d09aa1c9c21384cb0dae0bec368861505e2435c8ae9720841b00d4106801307b62d12106c03507ba0ae201ac14b010a0c6c23b801f13123f841388377041a0f440098573070209ac84f86a704ca00d45cb84d508b210bc2108f1a84d711dc00f820d07a20b340a58085063626241358f991a4909ae00f84770296021418d89891fc209c4210842f041a0f44009838106ee2e5c17986d91ec2412c7cb420d803e11dc0a58085063626247f08271071a0f8c2b9826b213e1acc1068b970842133a135c01f07c615cc23b814b010a0c6c4c48fe104e20e341bb826b0d62177421784210932133c5cb449989aa1984296845918a6036478d90490931142e210838d070d) (ReplayFast.packedGroup 6 0xa1679a803484fb108c2e04279806a26141b24249923a09242288b3e849309245b28719038a1b6420c86b315de59cc21180cf10d217042a68f350f7200d41b284a721590926359960d019d03de21380f683632fbc0d8801b149909160788fa28457088c00f8aad07b62a72111c01f07ba0f8c59f422188121ca43e087010fa249ec3118707049225e43bb421d8e2e105c42e4213a45253ea029c0530715036632d80d9049e084c318970f22ce4df2109c4d508b232cc88084ab0d0a130c2fe4205aab60a7a0ffc37903b906ae00f81aa83c34cb41a141d980262ae400f80a0835706ac0508ab88357004c5a483db16fd065636b81c881430f745bf404b9dde3b9c24b8c8a807f1b64214403b807607fc01f854113c900fe111803f0096071201fc03f13621a9c4f0871900761b6432b8bc729b2185473a90f48097012c01f89b10d4e278438c89e52c9a254485786d7196648c425d89e28097078401d403f807627942a086b1007e2784b2682050e32279c35281e1032a42bc0e286d70cc214b409c9431091d00fe0ff803b8076279c4ef803f13ba11cc29e86a513ca32bc1099383014226c201dccaf13be00fc4ee860f2e3e012c01d81d9138a461c487403b809626c411089e513be00fc4ee860f2e3e00ec4328379133608748ed404b83561aac02589b0835700fc4ee971f138a06ac10289e50076104c10e9362835727144ef803f13ba183cb8f899b083621243f6860f09f100fe1108caf13be00fc4f389e52d661c9436b86d90c2a18640e282fb13c500fe4ef887f045606ac1d6803f13c6461c12241ab8456277c4ed827901fa266c80c89e50a8206ac01f89e2835706ac30c950c84f3276c4ef89c50b3a10344f182458c66560a115c1c5045603f44e2801b13b600d436c89df0c66346a115d71f133631a44f242218442088e10289e6844359344ef872513c9087630a8619261e278a109c66b13be2794274853f08e61ac424185430d4a3fba0f0c9e513ba182c389853b0d4a07fc4f0964d12a20784ae0843b23b5081610289dd13ca14ec4a8860b13c210a436b86d903920712102c6590d5a2784b1c867b13be119c17c89e483ff1744a9580c683c327844a8885e83b30764025c6a50095076629e84e90d6201544f3871308da1df40e2866113ca150c7f791cd2e0607644798d31028d076630582eb1896210a0e9c559251d05ce1f39042819728fc11680ca82d33ff413e40858db202120abd6f12b8a44e2067c01f2c32033c03983df13c9033e0398013019e0f744df40cf87be01ce00f815700e6586459f83e700262ab2039c15700e6033c0ec801307ce11f2067c0cf02ae1c4c11887210b76150435294db0ca6110c4294167803e0f9c55341139c42246a044c7150e2e2ce2039c01f00e6055c04480fd2ab6044c5718167019e08c41f281d31671044e1668d248113055c0b981690e2e1c54039801f04620f9c0898b391396078430d853b011239b48939269184d044e00f811282e7007c1f283e7166e004c552416982ae08c4039815702e60f941f381e10e4216ec0b441e59676004c5544169819e4b2429d88150f7205a20f0c01f139645b459d416982ae007c2a181691672004c5534169803e11ac2bd810d02fa05a46f48e4f18c241cc7054173819e055c2e2861b0e320c9c21c954a8227004c8b68aa680e7055c00f823b02e6044c4e5823107ca01cc8a18b371676254430d853b06fe022660a8c170a92477a039c15707ce08c408989cb02e608ec067801f00265ccc5148aa520622a0c55480730b1614ec0448c14822705cc0678157003e0f9c0f080132e662a9c5148aa520622a0c38a811300e649da0f0c15707ca007c59c8a41166e1c542e5886482e7033c0ab801f200608c41f281731672450c0e9c7150b96536a0b9c15707ce007c0098aa7119628a4089918b045600941cb8aab1afa5a0a067c157003e182c3068035019e05cc52a88a52ab6074cb1c83e50cbe17b4520417387ca05ca067c1e50c1a055c00f81e107ce033a0f2c03502ae182c4e5801f03c20b34009812f21a201641d98deb085e428c216828083c300d40ab860b0c02272c00f81d903c22cf459b8b3b230a186c2a086a5032a1ada0f0c3e502ad076600f83e5168105ce00f916d02ce2cda0abc157003e27d44e589f10c361c640b989f703b227e42a086a5215e1b5c3308699210a48c20ecc01f02e627dc0ab89cb13e21c644fa861b032b15043528bc682e7007c0ab8173200627b20b9c01f02ae1c842dd89f5139627c430d860b0a76458c21488150dae1fac36c89f923f249f423384bf09e5035e38c861b0aa216f438a954b0176570442e969d227a07fc06b88010a2e0d6c471859a82af007c0ab89f713de27d42e48715006a15040b98849117e536c594912d0e8e267422386ab0c2a186437989b313e61b64ad58f2113f105ce00f841108262764b9989c682af007c4f789f50b9200d428a40ff8e26422c42e8e1104c21fe49ad40f785e60e1c99740d385da3d3417740cf802628a2066c44d00262782063c01f062902a68dc95fa814b15f4aed40538cb6051c13c976109ba00aa01dc9db11e600ea025c05513cd00fe2af92790c2a4a1c0d480352e3e279426a870113b6070488e899b22ee432c42e85390f120784284403b806a5c7c42b90350076279431489e08077))))) (q (q (q (ReplayFast.packedGroup 6 0xe46306860b115506c63f781b0871b018c02e80610f8649d493f4387803e228a1bfc307109a08e481e86d0828b0e4c0a243758726127a0c7c55904e6343c0c7435b85160bba0b9c3df02e50d5e3588aa682e70f940b9801f1522058c358807282e70aac00f816302e504c604083a9264d0496b1a90c70c7a007c2ab85d10ee6114c09290d306ae4cfc09883330f8a4cb446e96fd1bed0d5e863801f0aae019ca7c863d024a07ac2e896350b6a114c01587c503c10d3e07683a881b741cc88a80db03ed0d2e70f833e85cb45ac1a240f585ca03d219dc029066b19a418282fc866700ac6879734865b155c22985a90b090c560358f9485fb1b3c63286d2826300ac99f813085f73f5400d42f9815a45ba179c5c724690bae2e78541069d0b9e01a8fe885ab0cfc89942cf8cf2479a166c5c311d5045e5a0811714b90b2e3898374859302d4488802c858b28d41168ade83cf22b409e413381f6079c09942c18aae1dca15dc37715150ad600f833a8567183430d8719084208b42e18326853f0f6c039423f9f4e14a47d741ad86f227a20cac03b0297004c03740f5830a0f54037c297008701bc0a59207136606b40ca80f5030227040218713053e270c32b823f0e5226bc00d87c1280e26d214fc06f0296481c4d981ad032a26fc07a818113820c244d7871b08460f2a0a5c1ad032a26fc07a8181138201bc021871304c259ecb4889c310d221748d4908b1016195437e8467147226f430c84c125a6052a0d6c06f01ea21e41d58034829726ccb7189b881eb26fc0218181138226dc305806f01ea26ec86981ac81eb010c0c089c1136e052c4e180f510d241b20a5c9b700de010c0c089c1137e182c0a58a7d035b0abc4dc414b808606044e0871303621fe407a886900de21e45d78667035a26cc96984230296186426e89bc835b01bc0c089c12dc60e4480689b9035a26ea037c29f00de26e40218181138226fc157c5c913090a7e00f8997136606044e086a500861c4c211871b137e18342a08c69027e3fa489e91c90b7626f481a861513861dd46fa4043808606560c086a51381010e0c089c1032a10244da8415132e3ea44dc846f0726104c4d78727053e21a402182610cea20a43fc82af21be26cc24f94fd0db2270a157c181138211bc086857b0b9226fa021c1811382065420489b5082a265c7d489b908de0e4c20989af0e4e4a5c903888b021a010c4e194f10aa626f214fc82323261f5c33a4195882200ea0c0c1810e3e28020c0ca010b7606544dc8879055e0acc07e89af056a270c92891f90bb2119c0c084132b0626f414f859c856b0abc15980fd135e28042dd8195137200d435a801b136a502c23386d91a350ace4cb8a010b7606544dc871518d226fa157c2af132e26fc5938a010b7606544dc8715117d0abe4db8195137226fc43c928f0fbe26f4157861517ee17dc6cc92a8855f26fc0ca89b9136e1f7c4de928f140216ec38a93630cb24aa45928409136906560ca8141137506564df82af132e18342c795e7137e150401f8429032a270a157c9bf0c36579c8b6803b0e2e150432c86ad2c7226dc305936310be00fc2148417081610744e186d7135e4f344da41418ba22802025c14100950a7e94a8fe080a75d7c0294297803e410a078c68d01e10a260c9805884f3104c92c4249803e586210cc0250ead05c610c8170801b1b8400641d58c060752034c069133108be2b08bd88363182c42e40dfac0a2fe204ec421045d01160228b53013a071436c82490ade2dc204ec0df22ea027400f8b3f07be08aca9589e500aa16ec2eb827916e1037e06f83650e2a00d4330809d008a2d4c29e854308d609245b884830d4a3fbc3588a9d06f25ad47cd94ab04c255146f782df2a11037e04e80df013a01145a9853d0a861a9423681b105121bd4b5a883d1076098441187bb206a0b7c33781ab23e608ba144c09d06e20de468e8341153a47cc18086b1128a3f420d8c09d00f601b40228b5308da1a9429e87130cd6198448e81b1051257249bd95091a8e3b8440742898cc2156477a8cbf0f3a0e7426e904717c106c6022854316a614f404e8b3f0e36108c3bd86d7123648c421795a51f71011604e804503622a7402a86a516e109f6b3994fd1c5e0712018c7b9100a00c20d8c6ab008b027402280df83622dc2022c01f167e108c38d8045105e0712022c71301be007c59f84230e36027448e827d149a01140d5891b0bd21b5cade934e808b19843898dfb008a2daa13ec6610e26037c00f8b3f013a247413e82f1060a0c1c0d59721008a1f044388729168600d403c85d11a2909f6ba593750dae0dc487694fc81bf007c04e891d22ea542407e8b71010a0714713830701be1c3c1d08d1f0f89092604e81b180aa08aa04ec09d16e2281c11581b105ce09e20d8c22b0d623cd4067409d83621ab4928826123f2119c503866115de24741bb809d0d562a74ad584512a562cfc2dd871b0846092436b94fd0a9a21a4067853d0f521ee479a8b53065a383cae642498cc21ab4124409d95de0ddc0d886610d5a281c48e809d153a56ac2288b3f0e3609f436b824983922fe434d82d51b16412204ec52d0cc249448fc82ab07021da4a729507183e1e7c04e869b10a2535436b847b006a11c20d8c22b038a06c41248b710e26007c59f86b10db21c6c21180cf269e) (q (ReplayFast.packedGroup 6 0x49a2088cc2d09ae423204ac1bf2dbe4b3c2af87112d3218ac1c98c2d2a15023e0df81f3252603f426684d1185a19f4038808f042a31ac29a889a811f4a4c5fb813480e304940d840198002016c04a8019024a5d8c2ac81b1203e06f401582e5019204bc1e5801f02e60f6c4414019812a000400c8111037201c4047801300b6018c02e806109aa013c18485091ae6363cb7d931520ba2a8c6b58d83056e30f2088d55500b607d469e812909a20882047c05b0a0a06e4038808f09a22eba047c06300ba363c0888da8803300d404a80fd0002089c12a81b904b203f402d806300ba018426a937d011e14246b983690a56361400c830501863ecc1a28f2109020cacb0691d484b30254000805b00c6017428282fd04b21b646d44259812a0bf400082550bea134412c42fd80be01844a683f50389096602d80fd04aa06f4031806124fe209c4248b4b010a466c3538c4d063d095602f805d00c234f469984d512aa585c6a28d3702231cc439686d900be018495b894c812b0254000805f00ba0184185811103e634ccb0b8d37081a34f402f805d07b214fc26d91271a7d044604a830b0816018c04a830b0222000402e81b900c235cc9328d8f087e355490e825905fa0952185c03500be01840d58365081249ec38a91d0860310840d54111a866095408842fd8be6016c02e806300c200046b9830111860c1460081bd037230e467294d32dee368c61e84a91b3600ac229849d1b39096612c832b04ab06f4000805b05fa17dc26e82551e410bf6000805b00c6017403085f51ae60c146be4295884224fa12cc05b037a06e412c802b0856080a12cc1bd037200a45e14221975e04d204ac00100b604940d88095024a08840d881bd0ab217dc26e87a504ab0c143e28342844306c40de8559052a09ac29b820310f902562ac806300ba018404a8d7324ba09ac0608258836307cca2182151fbd025608883e080f706c4922401d80be018c030897b03560d94a79927a8003020418d808d012a025c04c805f00c6018400e8001009a25644bd81ab0c0a49ec11087bf0df6494a026c05f00c60174030833a8003000400e807b0102017c0318061009a25ec17e899104aa49fc310833510690bf6940839907260b8e49a823987b60112026c05b00be018415a928104720c1c38683a125663c2473b8403009a316c72e86451cf50ad603182b512a64e144b1401d8002020400e82fd0102017c031806105c60c2c2a08ea11cee3a3c19c833706ce4994b138887017e14845e6430b81020c2c29f840d884224f2185c05f00c239dc19b843d1d090bf695985492ad1013e86f8123009d0b8e02d82510e8628ecb6f861506661594acf806300c20b8c4b1892b0e36108ca5142e3a48a0e343f493d912750076000808100c6018400e82e304a21d0cb6f89910bde1b6493f959f104e24d443694fc85c7007402d805f00c601840d5840924f610843de87c1104e21c493f899109ba198417e82e31afa18546cf8b4312690bf602f8061060a0c2c6068e732c4e1ca4a218034803b016c02f8063181e17f42fd85670ab2159430a803506661c040d5400180be018c030801d000206fc0dc82fd081a26440d5927f26a649ea206c1b905fa06fc040840a85fb01ec33086cd0da60c1468c8f20800300740f481eb01020c6c0e7805f00c6017403082fd039a000419dc11b0fd21f0c49e895318f249ea08dc05f00c2450408d927b1285046e401805f00c6219a000c08d0002025404b809900be018c4ac897b0356181411087151826302c08d8c0685fb007419d82fc84ab017c4ac899104aa25ea19dc661028d0bf6040805f00c6018417e8959132225ec93f86d90c0a20d44e78335901625cc91f812506c90bf604082d9056b0ad41c68982856b017c031886710121fb4922401d810250cc00e83e105b2044427184e5017e009c87588610563018c02e87c3071a1fa44019466822306fc205401d822250cc15a811103d207ac04082fd286600740a8c1cd20c6500c2dc807f017e506200ec1cd0676418c19c805b00c219847de974b05621b84371801d066a06840a843358e3e3734003819d02a10bf603d805b05f90ad62fa90871e41044602d8111056a01ec17ec1b702250ad602d811128660bf401480270cce137426c846108b643ac0e6833512aa04e460882b4866b02f419f8f0902ba17943588dcc85fb016c08894330102103419a8f210cc20bf219ac07b01020cd410181b9085510360f483050d9600ac81b90c087c3017c0318061132249fc41b88270f8221b493d9673035624d40df839913ad04469598081022225541f083d1037249942058959132206ac36c853d08423f4a205c3d905b10f860df83fd13ad0f6602f806300ba01843e187e922820e341d4d27b12990b6602f806300c2258c93f9385106e254c3e081bf24f624f2088c08128664acc0f5805b00c20cfc08884e509c20b640df81b90a62457c1d483d90c16242c4b1850b12790f661ec80610a763e1c7c187311ee10ea61d481aa87b3017c030890b07ea24f2088c33f0102552403d805b08c604440dc84d71436030c1b186a08223118caa484e30a6204e408841518ef246e42ec815087a3544ca8a90ea879705cc01d43bf91ca0ed638d92b6875b249c1ee88cc875724d41f088d88753018c0308045132249241ced35324fd) (ReplayFast.packedGroup 6 0x174030801f085e35bc0f492b31d7619147b8407f8d861be4394407791060f6c1ee8194809b108c00f80158842249a004c005000200241e885f51c25002600280010012005436587fb03d2544476440158002002403f807100ba15046d540098002001400497970a4a50644cf97148013005400486cb0002001402695371ec6096ca0c8710809b0004038951100ba013403b86eb0dce1c7c6c4407780ba013432086eb1b0d013602e87311b21005600486cb0002083400281eb03d24acc03887fb002a013404681e903d64b640d0962f27aa0732026c1e903d601dc026808d8e3e04f203bc05b0c823764762808d02fe05ac64288fd2c5e04040e682170862056a026cef30dd6546200ac6cb041a1fec82486450c86005403b9533009a54646fc8e4f02ca023203bc04d0342007c97840158c86191403b85d5073610bc00a40778c86191403b95191bf202340bc91b919e902361bb887a80ef1c7c34d40098d960004106800500e201dc0f492b30ff6002432284471f5901de0028077000201c4365820d00ba01fc6d686410c8a36bc6ad85d5041e52d4a0c823280ff001400085250d9608342a585432f2e02b49ea950480ef01740008071041a01dc602807f0a7202346ad863f0c3649c4478408d800201c403b807f0a4a1b2c10690491ada1d8421894ac80ff083402e8dad0c8219146d78d5b041e506438f932d2a6e36c203bc00100e21b2c106904903d24acc3fd80090c8a190c80d804d8e3e0242004cef9027a190438f8efa800b0004004820d00020024824800505260c5c060802904ba4c94a5640058012000402f805d0d9600146a18ead25663a9c3fd86eb1d1100160048001000a01341ae8290809b017c02e8edb256634d42238d2c800b0024365800100be01740268d3f1d5601fc3fd8e850dd23aa42238e6701ba07b4002871f0b1a01dc752407f800201c2026c0090d96000482480710a7e013447693d50c3223d2026c05d00c209e43d3811b09b64b3c26e94ac8013000402f805d00c224cc73d80091cfe02340478e7700fe39e4320804c811f13f42928891160a1b3a046c06100be39fc04686d91321023602f8061126600049558e770c8239e403fc71f0dce39f2004c05f00c239ec49980010dae14c426292b31cee023400486e50c820d8c03f408d9266017c03080710ff6190403fce711cf21c7c3768e7c80e3017c02e8061009b06ac47d8039a4f600663de800b8f5a09e2004c05f00c601840d5899124f64d4c3604001809a000401c8d3d00ba018c0308d7300e200246c7932b0ca10026031803900ba0004004808f1b51002604a801900e2000401c8d3d039a01fc031805d1b4a3e046c78009024a002c2dc856321d658042a48d551b46191400e400b8b1e018c02e8d3d039a34ac046809b00c6017434b91291ad50026000805d00c600e40388d3d1f02363c0268019039a34ac03f8da5052a165c6ce91e51b360024a058f548013017403180611ae6002c004809701321a5c3458d6b1b4e0f2433682991ac21e6c98a90931b06050c2578163088230f43b18d54812b018c01c805d000200640388d3d039a34ac03f8da500c235cc07e85092b12585c6c780951b52027c14a943b0b2e367204fc06300ba34ac046809b0b1e04948948d6b0d2e500c8f340958002018c02e803900e201846b996171b1e023e03f808e809b00640388001007201fc02e806300c235cc0608d3d017e43ac012831902124beca878d8f0d8e018c02e8094807301c400c8039018202fc2988433013e044201cc07f00e20064000804d022224cc09a805d00c2016c7c08d6f02a223749ba8505007206d40b8415180c2017449981cd1a4e35dc831815119da165c14a417189a631340ae4039a1d6380c01380fb00724b9c26f413586c60d02088c001126601c4088916106810446000807f02690136038801929de0134932809f813e4beca0c8dc707a1027e03f800100be0174aa0404d80fe01c400c94ef0002017c02e9513009a585caa094310406016c0da802a809b01fc03880190002418c26f8027013e0734a7b815102220134180411180ba36546c68d290b2e25cc30c896e813f01fc038800100be01746a18d450e620d3469b407f8002306c00c80710002027c69e92fb0be21c4431a805d00c601846b980c10efd01c600c800100e201fc0b8809f022105c603f805f00ba018405580bf036e34cc18384e708aa04c2088c001003201c403f805f00ba01840888d331a860bfc4aa8d45003e10d43988d36822301c408883fb26ea007c58841119faa06ec000801900e2452c03f84fb069e4dd468e83fd274a32da03fc05b00c6017403085091ae634f4324830305fe09c48288d8f1b5241840474071803e01c4031805d000201846b98303060e34f41388d8f00320ad4211893480e30064000805f00ba418c03f830720762efcaf484e509c602fc43080711a7634e42488d3e80ff00640008933036e007c03f811120761394430807080ff05c4062807e826b01740308d7b1aee1cc46b7411180b60b7c68e8bd3060e4f349268933272e14c40db8ccb1c06475204acda9011f1cc46d2407180320f8415882d88033000402d805f00ba018400c81bf04a234f40f98d3306060bfc0478a3b022239b4038805b037e34f402f806100ba34cc18182ff011e2f440f99293012a))) (q (ReplayFast.packedGroup 6 0x15e413387cd170101ee2a0801f0e26017c25e8b8e80ef007c59c805f1681018eb0f84b90556007c35696fd0cb2502c7d1955b26925bec0319469049a03c46bf80c11aa2061c34c40718e2e1aac2a084172cf9018e8788ddb0a32599a030c393211e12c4127885a80bb0f7400f806117460f8c59e83e700ba05d45d0805f1721018600f83dd07c62cf41f3805d140205d42ea8ba1172200d40fc8b9880bf150435585c90661017600f855480b7007c5554053803e2cf2027c01f2d6101361bb8ea280830c841948f0e807354fc27040318e3637f200ec53f007d006629f835324a2119c351884317764d52004c0310146205492f400584fe0e2a000c0050002002400f88e480130004002800911c2004c1ee88c080130014000801f07b62392000c00100be017403080090026006413c87af0f1238d402287db1e6a0d9200cc0090026000402e806104f21ebc3c48e35003100560098172801300040048015045a236200ac377003e00244648001082a017c02e806107b623142118437089223343e390d10f0a04340ef4009803e000420a805d00c20dcc19780010f5e1e2471a83dd12690006000804100020022002c015000a00e400e8365003e24d41ed804507be05d4447401d92f6181c20a805f00c601742b5923f003a20343c587db03c61f340224039800222d400ac005000200e44588015070d00e620a80050072017c0318e350f06200c433891707b6007c498403980261834002800100be018c0308e350f06200c08d886711a600e408a897f1626524c4c1403987ba24c2004c3db070d001602f8061001200e471a8783228249ec81a87870fda1e2c3068415000a016c031805d0f8601340278e3d0eea25241aa8926809f24f4029895c809b1c4c394403980120014000805b00c6017401c85e900a60e4445588b90e261f0c3f487ed206a2124208889d0726493420e800122a222bc2af8d628073000401c8041913e004c44b801f07ba228a01cc0010012229c01c87c110e218a4457855f0f7a1fb4002806300ba0f9443985d50f8622ac33092870e2218b444c4009800a000402d80090bd2014c4ac898b116a1054309871300be018c02e88490e521fb43c584f703c6119c239810d25360d92004c1ab000a000402f805d00c2102493d87bf22821e240048717116a0f943ed8041111e0d944ac85d70f41010630988568013017c030927b228210240228013001623644c58fe907ce007c03b817500690016002800100c601840048041117a0e7401c404180be018c0308e350f0e1e0c413914124fe0ea2004c0050012264201cc00100be018493d88a68013018c030927f106e1f0402f927b03550016000800500122644000806300c249fc41a87ef12b222d4031805d0c2657fa004c39100720e3400488aa807322f44b18e35247a4912005c2832df900260318061082a38d43c3878b104e01fa002c001001215942af8559000a26444bb861b0e32002a002c03500c6018493f86d9104e21b40028415116a2a84457400580c60014275400980c601840048071009a1bdc37e871b00720104027954d006a4a4449d4041801201c4020804c80e30e840e18d7504bd013600486150099013e268869308ea2fb42e881da809b0004005c06300c2013433f927e801300042fb800b009e0024026c8bd132238d43c1903525a60132027d54f0bee1344020c05b00c21bdc37e871b0072010401a8241000222f495c89908017553c2fb84d100b6018c005871b0e5e00e4020803509d6013600f893a8083343c82d40398002016c2088415113e12dc451400b8bee000400488bd132208b43068e350c361e0c3c58977206a207c2a082eb0ca622542dd85c92aae25b449d83cd07b609f2004c4d100c60184a518005883a3682000c01f000a002c01c801f000a000417180150c02017c03188e50012240a00ac423002900e649883db122d00661248044802b017c031886722a659ba002c01f000a0e4c1d98005002a06dc86a83930026002c000801b2b760104026803904620062026c05b00c601740308d4b1aaa0c3c1fd93a51a9d00e6009893507ba236200ac00521aa0e4c00980010036017c031805d28b256e420292c516420c3c6e88123003200547328d2d062a021a00cc88307ba21da00ac2310755002e00080050036016c005804f0029002e00f80050002006c0e0805b003200d4171800b11c223b438b841100f500660df8273031e20c47a28d088017104c031805d00c2002c13c87af0fde1f0c95a890a80170174030800a802b0e4c1694009843a202c4334005803e0014000806300ba0184217800911ce249c2118f6f1b1e0ddc7c6835d0fe500260008005085e017c031805d00c249ec21087bd1d1a363c3d681e91da6005413c8008802b017c030927b0f8221c43df880b00c6185400a893510ce18a4498922d125d005630a805f00c249ec3e088710f7e202c3de87ad00c6005447d88672bb623d491688f0802b102402e8061088e0cba002c01f000a1854000805f00ba01840048015002600e41d64015803e001430a800100be01845728015120e0ed448140158002001430a801f0012017c02e806107b60054493801907e5002602f8061077e239a002c06100120014026801f085e249c2118f74809b0014030800908420d347ba4005800201c4004804d000a) (q (ReplayFast.packedGroup 6 0xe0400d84230cd6001453e80cc8087013c00290d500e1006e00c8713009e0014021801b00da2bb40e28069168d01b638980190086001400d801300be2a2455b8adb00d30e3c07b4043800a013c8f5804300d21b5ca188d5700e101a60098019000a01a40468a8880d353f443480d702d9010e02780192aca108c38d871300861b5c1ee934f1536044401a4043809e0064576956508461c6c389800528625d2c1788043168e01a401a913d070a01e4038960d1535010e02783eb0d2a017c3588a9a8033013c0028043002601b45a38409010a006406f86d72e960bc4816914105ce044679a807081bf020420484230e361c4c018934f035200d40fa812b00e1006600c81c4810b010c009804f00da2d1c2048713008a57241058b632c1a01c2036c04f0086004c211871b077202145a880df060e0114ae4853f02221c3492a81470dae12fca7e854d10d20dc43f5834100da13d2088c30707fe1624062836f1121037e0218013009e02145a881c50cae1b6441f408581be0e7c1d08005009e010c00983b90d4a02140e2831506fd037e0028081009e010c00983b90d4a02140e28e6306f63472021c05f0d4a04540898111000a0ee43358ac7008611bc1ba80df156d04560888005024a108c1dc804f0d4a045496988691046080402282cd16c50456092807902ea04bc6a6815708ba3d7a088c04f0226044401a4113809e0402088c17500e1023604694fc81bf102407f40d794fa00d2038c05f07be0652027c3db003e013c5c88071082200d45d087172a01013e00f805f15563cd40274071809e01c42eb801f00be0f6c3908aab0d662e8a038c3db003e2e8c5c8804f02c6104438b800500e22bf407e8b87162a207441e8ba100022e640a481ff155501c65c88163006a2e840008b99029201c4555404f874a05cc0274043800a2b6c16e86a50db2021441f8abe80331a94042400581ae0014021801f00be05cc06f83db14b22df455589f30566006206fc04302e6017c06b800514962d1c54d803b0566045206bc043008a0f6c00f8ba0800b010c002823901ae00141ed811081af044c30680050086037c21180d700760b3408ad60d16c5037e1ed80058226007c5eb8ba100be2aac0028ba501be010c59e8717103a21a40b989f320da0066b068b98800b037c0218b3d00be2aac38b817313e604545d180050d66052457e91f9173200640008b8708f62e4208ac05f15561c5c104885d10221fe479a87451721044e00f804314960f6c52c41118086040206bc1730087004c06b80430b92017c56b40438086044a06bc04300260444021801301be035c02f89c91309035e06b810980260422021c175003e004c02f8aab07be010a089c0130223017c563410f80262afc555853d0e36108c2a686d70db20f3c56d40d7803e004c06f805f15561c6c21183df030205d456389c90e2a4d3c36b86d90d5a035c56d405b8026017c02d410980be2b6206fc05f01be004c20a8a2e81bf105406f410180be2a6a06fc4111495035e33086cf2df61a6a066c4830a1e3e2a063c1171729028e82c945880131864004406187260fdc8688b0d023e199485f80608143150402240938c2e024c05d81d12dd9027e8298136813745f44b4409980be0a5a04bc05f00dd02562eb92a881235d7c192408fa85e4492046c86d0e8e42e2043c659075e1a6a000c00101ad01fe00088388033182c29f841324e2212400c86d70f5a098406f407ba8d2095a03bd00904ee354202fc3dd00bd018e38987151729017e02f80632c3e01dc02f406380be018c03bc6ad00e5018e02f95e700f600d41f186ab003e018c2a1807706ca2e0c2a081ad06f221148ed881b0c36194c5c784450baa3094957407787c61aac031854300be0aac00f8077171215041bc807f08ce4a9c1c08af708262ffa03fc01f00fe595c5c2407787c61aac031854300be0aac00f853d08d601fc1bc807703ba2e6cb44883c80ff007c2ea8647001e3fac33c83b680f700d41f186ab003e088c59c85410b92018c59b8077835a20f4422810f10361114ab3405f8d56007c1f1807700be01fc01a806300f62e9c1b28b8927020de441e81dc80f70f8c03f803500be01dc355807b0baa023203fc05f00ee0f8c35582ab003e175c0438175120a011459d8b41230a150430d83790e2631a411f8bc714820e040ae81c502561c747a1811280bf01dc03f83e70a821aac155801f018e27dc1bc871300be2bcc4f7883d104631a4100899c80ef0f8c00f85bb00ee0bcc03f85cf007622140668bb9011e17244f7408f9d86344c9c8407f803e0f9c4fa407787c601dc03f8175008901fe2dd83e30d56007c2a085c3011e01fc300860d00ba156495090c5025a2902047c175168101fe00f871302ea2cec863837922864aba03bc3e30d56007c01a807f0a8201dc2e48b950e260de49578409082a2de486a8a5680ff00d41f186ab003e01145d3836508de03fc20484150142435452d40638556007c031807f0baa021c0468045174e0d94007898521a210240ec408d8556007c2a08077001e4344685808d12020de47e68c751f21023600f871300be2de42048b28810f007c0ba90c7008a2d04520871318d101fe031801f00fe05d40228b3b0a8211a203fc01f00f601145d38b9b06ca26148d0840904c2423c050407b80ee007c03d8b9d172a) (ReplayFast.packedGroup 6 0x3182090d0d1021a00ac00f8145194603dc62e411b80e605d4868810d0056007c0a284a3096a3d4c72380f787860422039c05d00be00ac028806b8726007c00987671a9a052c11d88ad090e04f464284a31dd5017602f90d5029635341c9801f0ece3ea40158051028a0174243806b089612542578ca318ba0f0c039406b87263ea48ca917d1a4a479a015c051003e05141c9919500260ec486880f70c8e1c8490a88ff0b421f14129812301f64b140ae979700561a4403540f787264344028801f028a465490a851b2c6202fc7ff8f8880c35e5c962405180a21c7c8688393003e3cbc86a80610147434400989eb07263cbc88492f101450146868811b023e435400f871f07260ec48ca801300a216241278b0d024241a405580af258a5c4407b822f274a18dc0424121a1a2465408d83930762007c009871f21aa01442c4824f161a04840d295b9243e03ac3774051815a0142090c11b02ea0e4c16783b082371c7c02f8d4d0296061400f805d1f5208ea084c05f003e004c1d281e5155a099c553410780325922048c7190b863902036c4090e261ca442b8e110f8201b2006c00d00460244084826b0212046a065c0bd21b502c608486d2811f042433092310da61b5c17885e6811702945b48004810f4214281801b8036150a035c23b03cd019e35586a5048d00e6754901d0bc64042011c63d0046019c1378098804700e40908557203e019c0a085d1003e3cd4043808b0b6216d40a98e1f00d658d401191b31a621b6c0f040239222019c2ab922b0426341c01181ca811717440a0806700723cd404381210aae407c245808b0b66023c66e8d072c69023e2ab85d1011616cc0a0806700723cd4043848b1baa123480f8e1f265a023c8d996350db60d0a047c0ab02ba0b541a2408b8ba2050403380391e6a021c2458dd5024224442ab801f031216bc388932d1a1e0d2c2178c750032056a03cccef0bc633da01cd60d07021744390805f00ce050414681210aae407c2e8801f0d4658d401c8467228e062c84b805720ba2d5c16b85b30b6a029c05680ab015e2c84345847f1baa0ae4683861502264cb4551812520e2049c04180cb1aba385201cc6a300be019c0a0828d0aae407c2e8801f2c6a119c01c85b30b62054c0c4832d091a1a2c3439091011e4cb41cf86cf085e226455193ff00f2036415d96490c32248c16d8126807317440338557203e58d43518121003e02c42da815300d613bc089803912ae022c27f86dd073e041a035c0c1275a0b2201cc5570ba216d40c481530c2a017c033901f2c6a119c0a0828d0242007c27781131222255c01c8d07026e115407791b301860ff462981270083359448684a1008100e6233842f1bee5c041d18aa3020e0494996803900d6049e5468a8309da2a3a035c28d00d635740658eba816318542e8814100be019c2ab901f2c6a0b2c1468a37003e16bc2998453212206942778d0f044a38041e09103241e2a8c115854121963e3c6c88f2b0652298a035cd65121a12cc68b4067ac6a174400f81750c7a0b042468bb90aae049c85290a700ce01ac0588e5b236616ca0add6490455023e1218121003e3fdc1d180b3011d055e30c912c82a306a4a7a80f8820303dc080810e80cb019489d40d581020c0cb298e2307fa026c6a7409586060bfcb2980f90802388c1d080d504c6025400280f7066502ee2df80ba828f34046798c76828704f47758ef70946321209ec13d093a126c645413d990612d47774107810a043c0839708826f11d42a141358b8610a2099cb21018a152a096c0910b0d049608481c7021e021401297088237024404241178212044208ac5db0ad1044e2ed8634800b17e400241118bf60012087c5fd0009042e2ff800482131354002410189ba001207cc1bf000903de2b28004814b157c0024061a32a0182007c013001d002e0b9800a8073149401c4017803e005a011c023014901a622b806880e30f6c03840f180be0fa206fc71505e9035e74d8a42812718040ea80928083035c0208d71063a3602020c041049500065538001155903667c68e810bc63e4a06bcf0f1abe0c8478f40cd8eba01640c581f6816f186405b40a5805205a204acbf7000902462ac80048057344c01583b31aa20af407d91572589023623a810a810f3f1419e40858bee001203cd443000901b681a809c80d31604240405d8726434409995b880b731b42f18cd880a73e2c2238ece809f02041838d1d057e347c1bd8d0f1cc5013602f806f07be2ab2021d3c30e99006e17b85272c7d005600a80048033017c5514015802a196c8fc92510e42006c00c84dd255202444e58245010d006e32d87210032074c388852d23f24944baf85f70bfa09ac8e781070baa07f46828098803314b48fc92512ebe135406c80f906aa314c10280f11b9a159c8e79278802b004c00a80190292002a00cc0152ebe196cad58d7d0026086c296952b001602547fa400b853e00ea002c019000a042400d400580ba006c009800b009a1ab400f800511aa2bfc087401b8036013c00c8a0116d9006e00d804f00862d8c00f8b3d0bae01140528b5a8087013c00c8b6d00360524080401b809e0f2a00cc01900b60064027805280331c4c027871b0846006400d80432aca017c54d86b12b9244f4038864700f1010e02f83b9008610bc00c8013009a)))) (q (q (ReplayFast.packedGroup 6 0x87c108979702ba015c030805323ca120c019805d062100ce05f803280a7006402940618d5a3e8ca054057800600b4108821f006200bc0ba92f108ce502c009815d017e017c2878ec900ba00ce08b80052cc632c2016c02d000500c6001805f0032004c03796f100c100be001802f076e1e3c05e8066805f004c0019469017a00b60b0878f2d09000e02f8019002600bc03780030062005c01e802d032e0edca3490ef016602b4060836d0a963b0402b803300e6479438f869880e73e2c7e086eb1f71015e66a8cbb0dd63332019c4af092e12a47e8868f1f8500b6009805f005e01bc001803d2df6492c0168019033a31fc09480671c0a02f4060834701960d7c1b692cd1db23afc76e81fb1cc20344291851f00fe3b4401991e51d9d00c6009805f005e01bc00196fb249600b400c85bb00ce02b405e80cb06be00c411e8ed91d7e38140d28593000e0cfc0aa4031825221d48e3402d844a004c02f8175006a006401e819d021a04a403d8ad106ca103c05d40038026017c017806f02ea00640018e17181200b41128031007a067408681090e360eec0414031805a0894009805f005e022c037402d8026017c017806f02ea00d400c802d006201dc0394031805a004c00c802f00be01bc0ba80350006385c02b90d11b6e0ecc1cb83950e1e38141e28091158a2ad42048093016e0c9c30a861f0c3a00c2049c0130b7636d40d1409180260064017805f00de05d401a80910059015e016800300323814009805f005e01bc09481971eda003c9348e3b02ea004c30d85c9158900b600180191c0a004c02f802f00de05d45688aad06ca00b40cb85bf001d00b600c8e1721a20ecc6db81ab0e1e1c341ca83970812015c016926880af06ac009806f02ea0d945688e3b00ba189c3128031800a02140d496bb03d234c40188d291c620d643c9857118b2066c71c40038006004c02f802f00de05d400c83a5044a015c1e183c7077a3064041808b8b7600f40d24083844a004c02f802f00de05d401a8019005600f40ce810d025201ec56881ab06ca103c2a885750fe240d48a087091fba0fbc04e86b9058901ee009806b25aa3bc2035c22d1455015e02f8aa9155a03c455387b70ba64b52001c01300be00bc0378175006a006403d806b00f6000c009805f005e01bc0ba80190a260f0c170819b193e065c7b6802b076e0ecc934870f072e4d9c02b805d021609ec8428f41092e13c203dc0030026017c017806f02ea006403b82e10026017c017806f02ea01dc7b6926926ce164c56285c915a101de5548aad0b7a2a9a001c01300be00bc0378129000616ec7bb40038026017c017806f02ea00d400c800300d701cc55640038032004c02f802f00de04a403580f325a20e5c38781cf074a144c1e182e10336327c00181e900b20fb402e8f488007000c08c8d6880e74b6c554406b82ea03dc6ef402f80260a9c00c8163005e0a0483b823b025e1762033c01300f5018e015842e80c301840af8dff02f50186140931302dd017600986210c322b4202cc10f000a14bc934935e80af48acb5d819c80a35e5c1e083a6807b004c82e8d4d00261d7401e8f1500ad00f6009805700a205d4009875d003e00ac21780a7015602bc07180e5007a175481480590116017445b806113d65b7415185b3242a0ec453b868b00ee12044d6850d09c2405406c4059805602ac814803501ca038c009875d015e02b4053801f0c2a46cc08980a500b20a8c4f583b31a2604045b083410b2201840318177189e17240f74063803e00ac21780131b86017c5148a2b0e2a0c4a030c01f005610bc00988b71b86017c518405988b6344c848403d865600f407181750026007c02c805d06ca017c05c800e80bb007c015842f0026041a02cc0e3007a02ac053801f034205840129006807b038c05580ad00a205d40cc832b007a0ecc0cc801f00260a240ba875d005610bc3879223275a00646e1805926ce13c402f8a2d145628c42cb972280b3007c009805f14510066015801f0026006201ec32b003e004c14485bb01ca038c3ae80af015600ac217868f210a146c8f2870f24461ab4085805900c600f445b817716f6024c62740598a0e007c015842f00264d9c70d85e300be2a8c2878e8a80a305d4009875d003e00ac2178647006a04841d9870f0e1a1c84144819b076e0984003805720d6029c055832b24460014a2e8547210a19ec670805100ce0d22028c01f005610bc0098a53007a2a8c0bb89010d52533a01ecdc301b20de4514402b80264654028802b00d6434402e875d00b2015c0ba811f0332039c8c5803d0f9e4e8c284405d80ba0e4c00f806100e656e4075921e80e7018404180fa80c3018400f80730146046a041c06121a20e4c1d8806b00ba017c028801f028a46540099797026622b4041878f2496047c1a4824f2316019c14340fb80c24344035805d005601441c99195003e012c0a184fb2f2e4b148ef80fb23165c44034808480c30144323802300ba0e4c00f90d100e638ac030406b80a2049432380510a86017402f802b00d504962a18051003e434403980a3023604860cc8720814743440c680a2823701cc0ba90d1021a00ac028801f028a046c0908f4f01ee392c24e8e50824343440868051003e051465580f718cd046e039817521a2043400f81450236048424d8ca501ee) (q (ReplayFast.packedGroup 6 0xac1528029004232a41e9802b054a00a40578021004a2444a56804101c203b400187210d5a1ac402bc0af2e2e4cac6f08d1d0519010601582a50052008465487210d5a00944888057015e0104247828f0e2201a40d38c94808300ac1528029004232a439086ad004a244401187cf051e00f638885ad07ad00ae01480af0056123c02b803d0e4216b43588185034a025a015c03d0e421ab43588057015600ac3e780690046212c0cf804c80570a3c07680e105ca0a3c07080ed007a1c8435686b1015a2c8422f802b1546240457a826500820194001828c80cb0ab416184a10926324a020d6fb28d20102015c70f0d5a1ac40108025122202b4015828d00ca1a84b7d858880cb02bc056868d1bc21b9201ec7210d62009402b80ab015a43a49969087007a058403f403d80520084012891116421c446879087265a43a439086ad0d62008c3e7803d051e117c07680e115460d1415682c315ea1284486403d804600a401080251222421c99690e91b921c843588057015602b401e807f013e056201ec0290042009448887111a1e4cb4390868b2e961ab46e480230f9e0e2484390e90d62015c04185af007a02bc05580ad00ca0d0a01ec023006a089c59080af15ca0e0442b9141045601ac077807b007a06a4992406b9642038403e806b2c9214ec216407b81123c3403d8d64811300d457a83f116060abc5834083815a01fe6f981a5070203d203dc5c902ed015e02b800301d601e600080778a8208aa02bc029015e015c011848f00dd01ce1ed8b9a80af037407580e301d202bc0568029004a008402b87cf051e123c358829d1f120ba4372850d189a093c67097291325015e359827500ad01be358886a80db1acc2ef406b885e01ac7f58fb902ee172445b406b885e01ac7e684ad199901ae0bb846f1201018e33c95d680a7014c515401180a629ba007ce4505f500360298a46800300440008049001a003c03183db0846000ca95960d0b762d6442f836480c7003c00680010092004400f800316721044044952b2c1a16ec5c78b2d06c90156b0e80488023012479a800f800608ac001800100b6008c01f801f0092003c2eb800d0b86186c42f9017087a10fc7d38ef3042a004201fc05f003e0b42007c5d7004604ac80f855d17d636d40668f76801b00040248003007e016c2eb800d0256003c115400d80be000c02a83db001a289a02ac05f003e000c514860d045500fe1428048801f180409640018ad600d40008003001e108c38d8049003e00fc32385d504561724b4b84c71f9a18540528005085e16c41fc9090807f000402f800307b6003c2118a990b7e217c115400f809200041ed871b08461c54001952b2c1a1ac42dd8045098e217c0078b6700aa00545758b0b0389003e23786a52142053a000c003003e0124000806b00be2a44b0680010006011400f805f03ca16fc548803f0852071436b8062800301ac036806f001e10442b5805f003e0002037c06d0ad600d42df84110e2a007c0378b2d00e326145d3406f8e3215ac01a86b10b7e037a036c4110092007c036806f00d61c54a9585bb00e226145ce407180aa2bec93886d70db207245cf406fac1a0122036c7150ad6017c00f80031552191c01a822b0b921a8c191406b8ad600d202dc05f003e016a033c6b100aa420406f40638cc248c4842813880bb000c115404980060264358801d8006002a006c01d008a012400680450c1a10541168023008a113c02e8653102a5a448918b6680bb008c79a89508093008c0248045003a003623c88151026201481a8aa10dae011430d860d070648c4288800c803b007479a83ca803b026401185d72b4201142a180a1009204d42e18c252b82291406b801d0389014e029801f06ca017430d85c304d2000c59c405d86ca08b401a84150e2e44aa02dc1b3154d004e00981490d66002a029c003003e017c0b98b8d00a627bc1ab864680a7017c03883db0baa54ac54b4039828e014c24d803880a7014c67440578a320862029cce30bc631ba026c0030131012602f8a98807b59042a14033a75a1c2c34c40318a4a081a017c1d7096a129c24d8cd6803300640178031006612bc01cc07918e100ce7f385e31d2d00c625a84a700b500be01784b5094e337a017ccf7095e3fb200cc147110212a401c400f82e6000e00f801300be000c017806f0c8e003c00c86ad15b90066009805f001e00ac0d584090006008c1b2802f00de191c351803508de03fa007c019044a000c009805f005e01bc2ea8023007a069c00781290b9201aa00cc05f0026000c017806f0c8e1ab401885c900be004c0018023005e01bc2a080190c8e1a8c553921b159a00ac559838f08121c6c01a8049159604fc036808f0a1d00c602f8013000600bc03785d5005610bc00c800f1dae52dc2a08d531f9900be015842f0006008c02f80190026058c017804d0b9600c4114823b1dae00f463f817b20ee05f4b4d85a30b560a6c00240318026058c0268003004600bc2e5802b085e00d400c803d00620434091803320ee089490e829b014a001430a864d064e205437f8e688067058c88481592f2e150476a8183199900c601e8163005610bc00c83b302f60a041cb9164805f0f7c0b3400380c6000a016c03500be2b5456f81f91599000e017803102ea000c978805f0032004c01e802d017e) (ReplayFast.packedGroup 5 0x5c2eb800f800600f400040098066150400580290d624d2400b800300025e5c17c8133001201342ea801b00220df40d7800f0261004604086b1002e000c95e937505ca004497380d5023a0e8c04d8c4c8023065c6bc892d001f30dc8f3400980020be400580290d62005c00182910012175401b80a901a5002600082f905225e5c0018227006a00a43589349001200cc00b85bb003601bc00780c30a5604e438581570041003e001803e801700cc2a080290d6200cc0048055002e002c00e85d5001d002e00180170016175402b8011180608b41ed8a5c8023004400b85bb0006559c40a87b925be011c063404f8bae002a007c0350e26005c2dd8003130a44b430d8b8c801300cc014800300824d242a08009146e290c8a18de51ba61c6c352948f08464722004c0290d6200cc2a0800102665e5c02093490006003c0e780290d6200cc2a080010266104402087270556005c001831b010200245a58b350d4a365c0b9807500763d6c6694009802e0104000805305f24d242dd8003009e414407c815100b63cd42ea800916b1016e9a48017000600dc9738fb30bd6151401180870271014e0408c1d006e388a020c5430081013601b8fb2801f2b94840800f0cc21194186803f81ce0d6a019c003008a10440148003008a005c2dd80331e6a00d41b283db00e100ce01486b1019d00a6001822b00be005c034854100020be402685d70baa00ac00d80290d3e3734370905080535bec15493ad006600940148665022a02c4828402b8e3e005e00f952b000601ac00b952b000600fc02e80770c36170c00097970266477c7bc4017aa5600ac01180030456005c2e4805a80635e5c03c402b80e6018c03f807d0056280439086a3004600d4a958003044e0a341ea9095255e0aec82b82af027500ae03e80012a56000c02980310a4e152c070802b299900c6029807d0002150ca958003003e017c04c813308be2a8c0419375257a562404a830723aa00c2041c02300060f0404f405380fa00042a180232a56000c07e83c1003e017c115813300a6172485e407faa56417403dc07b0001018ea95800300c6417403c4063aa56008c001872100c601cc351803507aa30bc034807d000214041a290952cd6007c136407daa5601ee001807680e754ac001806b98ea01e2034d1c50a860002032c44f0a8201ca02bcb9d07b62d9a020c54100010086bcb91df0a961494042400f80520084007403d82e600ec2a08248801b1c5438b800c80571c840108025122200a40158ca900820194034871101c203b41528029004232a400186ad0d6200944888057007a56d2034c02b054a00a4010823680cb))) (q (q (ReplayFast.packedGroup 4 0x175c003818d25e206440f8800d006a10fca9780170092175c01a85bb00062e344c28056802700ac003801703260072008d085004e040c08291ab23ba042c84880188013001c00b818d0baa41540138050800f0084008858f0052002435980170cb2018433d82a1000e00542a197972386006caad93490bb2537c0098f9e802b000c000803d0052002435980110b1e196433d801523a64214010801723ca02d42448f9f046a044431080610d2e49f4062827f04ea001c85a8d7f090a119c2dd8f35006a1c642cc87fd10020d940bb9530802b000400480290d66196433d84670022005c2dd800329be1b5c01e8f350e3200d400a873310d21ee479c854106c9005601a87190d66005c2dd80030c42186c00a804500ce0d92010d6fd0011004600480290d66005c001804f00125bf401486b30cb219ec00b800300223e8c2ec82a1000e019400085432f2e006c9a4806d29be004e8208d790339004601480130011002e1ed89f713de10444c240098066010401486b1002e4d2400580090046175c008808105ee01bc0109327247602342c1804301924dd2010c0290d620024011800b0022020417b80170bae4d2417c803700b64b9c3ac90510a5637342bf8dd30bc9004600b85d700461ac4001801105f2006c148806f05160bbc1a880da8023) (ReplayFast.packedGroup 3 0xc0028061044e00d400392f1004a040c082945f0e2201ec330853905f231d420383d5063e315c0164015800a004c00a82f906c201ec35882ec802b50bc0034005800e00141b5942e800b001c00180050d121ac400a80312e1500569d68711017a040c0b04005802e001c0248191031a175c9788013000607c400291b102c2014405f8001001a00bc03b801500b2044438587d3022e403a00ac06f000200bc6988039093a12d47fd900b0bc63a7a006d08523ca00640884005800e005c024818d25e206440f885d70026000c0128027020604140a6912523ae1c4452186592356012c017800123be001400b80490006)) (q (ReplayFast.packedGroup 2 0x1754002979702b2040cb414005802e00042ea800e8003001400b80490bae004c0038061002a002434f869d0cc2598c1638161000246ac0174009800e005c024818d002a4bc40c881f1000a01842eb8013001200448d88161017e003200ac00700061ac400a803102c1005600986b10d46005400b80490bae) (ReplayFast.packedGroup 1 0x3e000c00b80010baa05cc01d8005004600d42dd800a800b001c00b80010b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40656 : (runProg 6 (evenMask 217) (s40656,get4 s40656 0) p40656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h54 h56 h63 h64 h66 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u51 := (R u115 Z2613 115)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u115 Z3046 115) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7825,(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z4851,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5839 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z7179,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨Z905,Z5057,Z905,Z905⟩,⟨(R (R Z1762 u66 66) u100 100),Z6785,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7344,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4240,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨Z1963,Z6881,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z7489,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4634,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5425,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2171,Z6985,Z2171,Z2171⟩,⟨Z3449,Z7673,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,Z7849,(R u65 Z29 65)⟩,⟨(R u71 Z751 71),(R Z4885 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6581,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u63 Z2413 63),Z7227,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4060,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u115 Z950 115),Z5084,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u36 Z1827 36),Z6810,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R u115 Z2665 115) u123 123),Z7383,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩⟩,⟨⟨Z470,Z4297,Z470,Z470⟩,⟨Z1079,Z5277,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6899,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124),Z7516,(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124),(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z595 u92 92),Z4740,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u121 Z1280 121),(R Z5481 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z7021,Z2217,Z2217⟩,⟨Z3519,Z7714,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),Z4937,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u32 Z1614 32),Z6730,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2459,Z7265,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z332 71),Z4123,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z981 28),(R Z5141 u112 112),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1879,Z6834,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z7436,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z500,Z4388,Z500,Z500⟩,⟨(R (R Z1126 u94 94) u118 118),Z5321,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u56 (R u36 Z2047 36) 56),Z6928,(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨Z3321,Z7597,Z3321,Z3321⟩⟩,⟨⟨Z641,Z4762,Z641,Z641⟩,⟨(R u28 Z1347 28),(R Z5710 u112 112),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z7056,Z2246,Z2246⟩,⟨Z3596,Z7775,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,Z4971,Z864,Z864⟩,⟨(R u65 Z1703 65),Z6759,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7298,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4191,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1012,Z5179,Z1012,Z1012⟩,⟨Z1920,Z6861,Z1920,Z1920⟩,⟨(R u115 Z2863 115),Z7463,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨Z545,Z4538,Z545,Z545⟩,⟨(R u71 Z1163 71),Z5378,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6953,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z7634,Z3385,Z3385⟩⟩,⟨⟨Z676,Z4790,Z676,Z676⟩,⟨(R u28 Z1402 28),Z5757,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2304,Z7107,Z2304,Z2304⟩,⟨Z3663,Z7799,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7829,(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4859,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6197,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2360 62),Z7195,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z297,Z4012,Z297,Z297⟩,⟨(R Z914 u66 66),Z5065,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u115 Z1803 115),Z6790,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2643 115),Z7350,(R u115 Z2643 115),(R u115 Z2643 115)⟩⟩,⟨⟨(R u65 Z431 65),Z4260,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1060,Z5231,Z1060,Z1060⟩,⟨(R (R Z1974 u110 110) u118 118),Z6886,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7497,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z573,(R Z4650 u112 112),Z573,Z573⟩,⟨Z1235,(R Z5457 u112 112),Z1235,Z1235⟩,⟨(R Z2186 u122 122),Z6990,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3456,Z7684,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z770 32),Z4906,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1590,Z6681,Z1590,Z1590⟩,⟨Z2423,Z7241,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z964,Z5093,Z964,Z964⟩,⟨(R u36 Z1831 36),Z6815,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2682 36),Z7390,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1088,(R Z5285 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6908,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7520,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4744 u112 112),Z599,Z599⟩,⟨(R u28 Z1291 28),(R Z5490 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2224,Z7026,Z2224,Z2224⟩,⟨Z3528,Z7724,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z828 1),Z4943,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6737,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2472,Z7275,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z336 7),Z4131,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z987 28),(R Z5150 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1897,Z6848,Z1897,Z1897⟩,⟨Z2761,Z7441,Z2761,Z2761⟩⟩,⟨⟨Z518,Z4399,Z518,Z518⟩,⟨(R u7 Z1132 7),(R Z5333 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6933,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3341,Z7602,Z3341,Z3341⟩⟩,⟨⟨Z649,Z4770,Z649,Z649⟩,⟨Z1358,(R Z5718 u112 112),Z1358,Z1358⟩,⟨(R u36 Z2253 36),Z7064,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3616,Z7780,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z880,Z5012,Z880,Z880⟩,⟨(R u36 Z1714 36),Z6764,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2551 121),Z7303,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4200,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1019,Z5198,Z1019,Z1019⟩,⟨Z1924,Z6866,Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z7467,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4562 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u71 Z1171 71),Z5386,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,Z6962,Z2131,Z2131⟩,⟨Z3413,Z7639,Z3413,Z3413⟩⟩,⟨⟨Z680,Z4795,Z680,Z680⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5768 u112 112),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R Z2319 u61 61),Z7121,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3671,Z7806,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7835,(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4864,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6313,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u62 Z2367 62),Z7200,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4024 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z938,Z5073,Z938,Z938⟩,⟨(R u36 Z1819 36),Z6795,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u115 Z2651 115),Z7366,(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨Z452,Z4276,Z452,Z452⟩,⟨Z1070,(R Z5261 u112 112),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6890,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7506,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z579,(R Z4659 u112 112),Z579,Z579⟩,⟨(R u121 Z1265 121),Z5465,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z7004,Z2194,Z2194⟩,⟨Z3489,Z7701,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z777 32),(R Z4914 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6714,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2449 u112 112),Z7257,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z973,Z5098,Z973,Z973⟩,⟨(R u36 Z1835 36),Z6822,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u124 (R u115 Z2701 115) 124),Z7407,(R u124 (R u115 Z2701 115) 124),(R u124 (R u115 Z2701 115) 124)⟩⟩,⟨⟨(R Z487 u66 66),Z4339,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R Z1101 u54 54),(R Z5294 u112 112),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2019 71),Z6919,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z3231 63),Z7552,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z621,Z4752,Z621,Z621⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5543,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2236 u123 123),Z7036,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3534,Z7728,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨(R u65 Z845 65),Z4948,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6748,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),Z7285,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z997,(R Z5158 u112 112),Z997,Z997⟩,⟨Z1902,Z6853,Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),Z7454,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z525,Z4522,Z525,Z525⟩,⟨(R u7 Z1141 7),Z5365,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6938,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩,⟨⟨Z653,Z4776,Z653,Z653⟩,⟨Z1384,Z5726,Z1384,Z1384⟩,⟨(R u124 Z2271 124),Z7071,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3645,Z7789,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z265,Z3886,Z265,Z265⟩,⟨Z891,Z5017,Z891,Z891⟩,⟨(R u36 Z1727 36),Z6774,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2582 u54 54),Z7332,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z387,Z4219,Z387,Z387⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨Z1937,Z6871,Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7473,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z553,(R Z4594 u112 112),Z553,Z553⟩,⟨Z1182,(R Z5397 u112 112),Z1182,Z1182⟩,⟨Z2151,Z6975,Z2151,Z2151⟩,⟨Z3427,Z7655,Z3427,Z3427⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4804,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1470 u61 61),Z5790,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2334,Z7141,Z2334,Z2334⟩,⟨Z3707,Z7811,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,Z7844,(R u65 Z25 65)⟩,⟨(R u71 Z745 71),(R Z4876 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1519 62),Z6413,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2404 63),Z7220,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4052,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z943 u51 51),Z5079,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u36 Z1823 36),Z6802,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R u115 Z2660 115) u123 123),Z7375,(R (R u115 Z2660 115) u123 123),(R (R u115 Z2660 115) u123 123)⟩⟩,⟨⟨Z461,Z4284,Z461,Z461⟩,⟨Z1075,Z5269,Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7510,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z587,Z4734,Z587,Z587⟩,⟨(R u121 Z1274 121),Z5473,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z7009,Z2210,Z2210⟩,⟨Z3501,Z7705,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z805 u96 96),Z4923,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6719,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2453 u127 127),Z7261,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4099,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z977,(R Z5108 u112 112),Z977,Z977⟩,⟨(R u36 Z1839 36),Z6828,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2732,Z7423,Z2732,Z2732⟩⟩,⟨⟨(R Z492 u66 66),Z4348,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨Z2030,Z6924,Z2030,Z2030⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7581,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4758,Z629,Z629⟩,⟨Z1341,(R Z5559 u112 112),Z1341,Z1341⟩,⟨(R Z2241 u123 123),Z7048,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3874,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u65 Z853 65),Z4958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z6755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7293,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1003,Z5166,Z1003,Z1003⟩,⟨Z1909,Z6857,Z1909,Z1909⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7458,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z540,(R Z4527 u112 112),Z540,Z540⟩,⟨(R u7 Z1148 7),Z5373,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z6942,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7623,Z3375,Z3375⟩⟩,⟨⟨Z658,Z4784,Z658,Z658⟩,⟨(R (R Z1392 u92 92) u123 123),Z5739,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7077,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3653,Z7794,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z270,Z3980,Z270,Z270⟩,⟨Z897,Z5030,Z897,Z897⟩,⟨Z1746,Z6778,Z1746,Z1746⟩,⟨Z2602,Z7339,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z415 65),(R Z4226 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨(R Z1950 u54 54),Z6876,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2935 57),Z7482,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z557,(R Z4622 u112 112),Z557,Z557⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5421,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2161,Z6980,Z2161,Z2161⟩,⟨Z3443,Z7659,Z3443,Z3443⟩⟩,⟨⟨Z705,Z4809,Z705,Z705⟩,⟨Z1485,Z5803,Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u125 125),Z7163,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3713,Z7820,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7826,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4852 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6041,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2354 62),Z7185,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R Z294 u66 66),Z3991,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z908,Z5058,Z908,Z908⟩,⟨(R (R Z1764 u66 66) u100 100),Z6786,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7346,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4255,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1054,Z5225,Z1054,Z1054⟩,⟨(R (R Z1971 u110 110) u118 118),Z6882,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7490,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4635,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5454,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2177,Z6986,Z2177,Z2177⟩,⟨Z3451,Z7679,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z754,Z4890,Z754,Z754⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6661,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u63 Z2415 63),Z7237,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4063,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u115 Z952 115),Z5088,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z1828 36),Z6811,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2666,Z7387,Z2666,Z2666⟩⟩,⟨⟨Z472,Z4298,Z472,Z472⟩,⟨Z1081,(R Z5278 u112 112),Z1081,Z1081⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3189 62),Z7517,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z596 u92 92),Z4741,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1282,Z5482,Z1282,Z1282⟩,⟨Z2219,Z7022,Z2219,Z2219⟩,⟨Z3522,Z7717,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),Z4938,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6731,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2461,Z7267,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z333 71),Z4124,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z982,Z5142,Z982,Z982⟩,⟨Z1893,Z6835,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z7437,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z514,Z4391,Z514,Z514⟩,⟨(R (R Z1127 u94 94) u118 118),Z5323,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6929,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3322,Z7598,Z3322,Z3322⟩⟩,⟨⟨Z644,Z4764,Z644,Z644⟩,⟨(R u28 Z1349 28),Z5711,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2247 36),Z7059,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z875,(R Z4972 u112 112),Z875,Z875⟩,⟨(R u65 Z1704 65),Z6760,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7300,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4192,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1015,Z5193,Z1015,Z1015⟩,⟨Z1921,Z6863,Z1921,Z1921⟩,⟨(R u115 Z2864 115),Z7464,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨Z546,Z4539,Z546,Z546⟩,⟨(R u71 Z1165 71),Z5382,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z7635,Z3386,Z3386⟩⟩,⟨⟨Z677,Z4791,Z677,Z677⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5761 u112 112),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2310,Z7117,Z2310,Z2310⟩,⟨Z3665,Z7801,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7830,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4860,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1507 62),Z6209,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2362 62),Z7197,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R Z298 u66 66),Z4020,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z915 u66 66),(R Z5066 u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u115 Z1805 115),Z6791,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2645 115),Z7362,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨Z436,Z4271,Z436,Z436⟩,⟨Z1062,Z5258,Z1062,Z1062⟩,⟨(R (R Z1975 u110 110) u118 118),Z6887,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7498,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,(R Z4651 u112 112),Z574,Z574⟩,⟨(R u57 Z1239 57),Z5458,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6991,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3458,Z7697,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3783,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z771,Z4911,Z771,Z771⟩,⟨Z1591,Z6689,Z1591,Z1591⟩,⟨Z2438,Z7243,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z4079,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z970,Z5094,Z970,Z970⟩,⟨(R u36 Z1832 36),Z6816,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u56 (R u36 Z2685 36) 56),Z7391,(R u56 (R u36 Z2685 36) 56),(R u56 (R u36 Z2685 36) 56)⟩⟩,⟨⟨Z479,Z4327,Z479,Z479⟩,⟨Z1090,Z5286,Z1090,Z1090⟩,⟨(R u71 Z2013 71),Z6911,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z3228 63),Z7534,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z609,Z4745,Z609,Z609⟩,⟨(R u28 Z1302 28),Z5495,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2226,Z7028,Z2226,Z2226⟩,⟨Z3530,Z7725,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u1 Z830 1),Z4944,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,Z6739,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z7276,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4132,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z988 28),Z5151,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1898,Z6849,Z1898,Z1898⟩,⟨Z2764,Z7442,Z2764,Z2764⟩⟩,⟨⟨Z519,Z4400,Z519,Z519⟩,⟨(R u7 Z1135 7),Z5334,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6934,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3351,Z7603,Z3351,Z3351⟩⟩,⟨⟨Z650,Z4773,Z650,Z650⟩,⟨Z1378,Z5719,Z1378,Z1378⟩,⟨Z2255,Z7068,Z2255,Z2255⟩,⟨Z3619,Z7785,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z882,Z5013,Z882,Z882⟩,⟨(R u36 Z1723 36),Z6767,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2560,Z7308,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z369 71),Z4210,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1020 u92 92),Z5199,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1925,Z6867,Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z7469,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨(R u71 Z1172 71),(R Z5390 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z6965,Z2136,Z2136⟩,⟨Z3422,Z7641,Z3422,Z3422⟩⟩,⟨⟨Z683,Z4799,Z683,Z683⟩,⟨Z1447,(R Z5770 u112 112),Z1447,Z1447⟩,⟨(R Z2320 u61 61),Z7123,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3672,Z7808,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,Z7836,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4868,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6325,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u62 Z2368 62),Z7201,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4028,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z940 u51 51),Z5074,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u36 Z1820 36),Z6798,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u115 Z2652 115),Z7367,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨Z453,Z4278,Z453,Z453⟩,⟨Z1072,Z5262,Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7507,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z581,(R Z4660 u112 112),Z581,Z581⟩,⟨(R u121 Z1268 121),(R Z5466 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z7005,Z2196,Z2196⟩,⟨Z3495,Z7702,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z4915,Z780,Z780⟩,⟨(R (R Z1603 u96 96) u127 127),Z6715,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7258,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z974,Z5105,Z974,Z974⟩,⟨(R u36 Z1836 36),Z6823,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u124 Z2707 124),Z7408,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z488 u66 66),(R Z4342 u112 112),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1102 u54 54),Z5299,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7557,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4753,Z625,Z625⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5544 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2238 u123 123),Z7037,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3566,Z7729,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3866,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u65 Z847 65),Z4952,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z6749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),Z7286,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4159,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z999,Z5159,Z999,Z999⟩,⟨Z1903,Z6854,Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z7455,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z526,Z4523,Z526,Z526⟩,⟨(R u7 Z1143 7),(R Z5366 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6939,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,Z7613,Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z4777 u112 112),Z654,Z654⟩,⟨(R (R Z1389 u92 92) u123 123),Z5728,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2272,Z7073,Z2272,Z2272⟩,⟨Z3647,Z7790,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z267,Z3975,Z267,Z267⟩,⟨Z892,Z5021,Z892,Z892⟩,⟨Z1729,Z6775,Z1729,Z1729⟩,⟨(R Z2585 u54 54),Z7334,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1032,Z5204,Z1032,Z1032⟩,⟨(R Z1945 u54 54),Z6872,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7479,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4595 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 Z1193 32),(R Z5399 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2157,Z6976,Z2157,Z2157⟩,⟨Z3428,Z7656,Z3428,Z3428⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4805,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1471 u61 61),Z5792,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2336,Z7145,Z2336,Z2336⟩,⟨Z3708,Z7813,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7845,(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z4877,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1520 62),Z6513,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2407 63),Z7221,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4056,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z945,Z5080,Z945,Z945⟩,⟨(R u36 Z1824 36),Z6803,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R u115 Z2661 115) u123 123),Z7377,(R (R u115 Z2661 115) u123 123),(R (R u115 Z2661 115) u123 123)⟩⟩,⟨⟨Z462,(R Z4286 u112 112),Z462,Z462⟩,⟨Z1076,(R Z5270 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7513,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z590,Z4735,Z590,Z590⟩,⟨(R u121 Z1276 121),(R Z5474 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z7010,Z2212,Z2212⟩,⟨Z3503,Z7707,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z807 u96 96) u112 112),Z4927,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u32 Z1608 32),Z6720,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2455,Z7262,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z978 28),Z5109,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1842 36),Z6830,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2735,Z7425,Z2735,Z2735⟩⟩,⟨⟨Z493,Z4355,Z493,Z493⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨(R u36 Z2041 36),Z6925,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨Z631,Z4759,Z631,Z631⟩,⟨(R u28 Z1343 28),(R Z5566 u112 112),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,Z7049,Z2242,Z2242⟩,⟨Z3591,Z7772,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u65 Z854 65),(R Z4959 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7294,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4168,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1006,Z5168,Z1006,Z1006⟩,⟨Z1911,Z6858,Z1911,Z1911⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7459,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z541,(R Z4528 u112 112),Z541,Z541⟩,⟨(R u7 Z1149 7),Z5374,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6945,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7625,Z3376,Z3376⟩⟩,⟨⟨Z663,Z4785,Z663,Z663⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5753,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2295,Z7078,Z2295,Z2295⟩,⟨Z3654,Z7795,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,⟨Z899,Z5032,Z899,Z899⟩,⟨Z1755,Z6780,Z1755,Z1755⟩,⟨(R (R Z2607 u118 118) u122 122),Z7340,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4227 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1046,Z5213,Z1046,Z1046⟩,⟨Z1951,Z6878,Z1951,Z1951⟩,⟨(R u57 Z2936 57),Z7485,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4623 u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1209,Z5422,Z1209,Z1209⟩,⟨Z2162,Z6981,Z2162,Z2162⟩,⟨Z3445,Z7663,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),Z4816,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R Z5817 u112 112),Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),Z7166,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3715,Z7821,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7827,(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4853,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6097,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z7193,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R Z295 u66 66),Z3992,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z911 u66 66),Z5063,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨(R u115 Z2640 115),Z7348,(R u115 Z2640 115),(R u115 Z2640 115)⟩⟩,⟨⟨(R u65 Z428 65),Z4256,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1056,(R Z5228 u112 112),Z1056,Z1056⟩,⟨(R Z1972 u110 110),Z6884,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2946 57),Z7494,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4636,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5455,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6987,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3452,Z7680,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,Z4904,Z758,Z758⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6673,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u63 Z2418 63),Z7239,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u115 Z958 115),Z5091,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u36 Z1829 36),Z6813,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u56 (R u36 Z2678 36) 56),Z7388,(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩⟩,⟨⟨Z473,Z4300,Z473,Z473⟩,⟨Z1082,Z5279,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6901,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3190 62),Z7518,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4742,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨Z2220,Z7024,Z2220,Z2220⟩,⟨Z3524,Z7719,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),Z4941,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6732,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2463,Z7270,Z2463,Z2463⟩⟩,⟨⟨Z334,Z4127,Z334,Z334⟩,⟨(R u28 Z984 28),Z5148,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,Z6836,Z1894,Z1894⟩,⟨Z2757,Z7439,Z2757,Z2757⟩⟩,⟨⟨Z515,Z4392,Z515,Z515⟩,⟨(R (R Z1128 u94 94) u118 118),Z5330,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6931,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3326,Z7599,Z3326,Z3326⟩⟩,⟨⟨Z646,Z4768,Z646,Z646⟩,⟨(R u28 Z1350 28),Z5713,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2249,Z7061,Z2249,Z2249⟩,⟨Z3614,Z7778,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z877,Z5002,Z877,Z877⟩,⟨Z1706,Z6761,Z1706,Z1706⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7301,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1017 u92 92),Z5194,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1922,Z6864,Z1922,Z1922⟩,⟨(R (R Z2875 u120 120) u127 127),Z7465,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z547,Z4540,Z547,Z547⟩,⟨(R u71 Z1167 71),(R Z5383 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6955,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z7636,Z3388,Z3388⟩⟩,⟨⟨Z678,(R Z4792 u112 112),Z678,Z678⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5762,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2316 u61 61),Z7119,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3666,Z7802,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z7833,(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R Z4861 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1509 62),Z6245,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),Z7198,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4022 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z916 u66 66),Z5067,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u115 Z1808 115),Z6793,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 Z2646 115),Z7364,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨Z440,Z4272,Z440,Z440⟩,⟨Z1064,Z5259,Z1064,Z1064⟩,⟨(R (R Z1976 u110 110) u118 118),Z6888,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7503,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z576,(R Z4652 u112 112),Z576,Z576⟩,⟨(R u57 Z1242 57),Z5460,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7002,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3469,Z7699,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z774 32),Z4912,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1600 u96 96),Z6705,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2440,Z7244,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z971,(R Z5095 u112 112),Z971,Z971⟩,⟨(R u36 Z1833 36),Z6818,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u124 (R u115 Z2694 115) 124),Z7396,(R u124 (R u115 Z2694 115) 124),(R u124 (R u115 Z2694 115) 124)⟩⟩,⟨⟨Z482,Z4334,Z482,Z482⟩,⟨(R Z1098 u54 54),Z5288,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2016 71),Z6917,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3229 63),Z7535,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z615,Z4747,Z615,Z615⟩,⟨Z1313,(R Z5535 u112 112),Z1313,Z1313⟩,⟨Z2230,Z7030,Z2230,Z2230⟩,⟨Z3531,Z7726,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3837,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u65 Z840 65),(R Z4945 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6743,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),Z7277,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4135,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z989,Z5153,Z989,Z989⟩,⟨Z1899,Z6851,Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z7443,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z520,Z4407,Z520,Z520⟩,⟨(R u7 Z1137 7),Z5336,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6935,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩,⟨⟨Z651,Z4774,Z651,Z651⟩,⟨Z1379,Z5721,Z1379,Z1379⟩,⟨(R u36 Z2257 36),Z7069,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3620,Z7787,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z885,(R Z5014 u112 112),Z885,Z885⟩,⟨(R u36 Z1724 36),Z6771,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2576,Z7309,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z370 71),Z4211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1021 u92 92),Z5200,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1928,Z6868,Z1928,Z1928⟩,⟨(R u56 Z2897 56),Z7470,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z551,Z4575,Z551,Z551⟩,⟨(R u71 Z1174 71),Z5391,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z6971,Z2141,Z2141⟩,⟨Z3424,Z7653,Z3424,Z3424⟩⟩,⟨⟨Z689,Z4802,Z689,Z689⟩,⟨Z1461,Z5775,Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z7124,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3675,Z7809,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7841,(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R Z4869 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6329,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2401,Z7203,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z307 7),Z4035,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z941 u51 51),Z5077,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u36 Z1821 36),Z6799,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u115 Z2655 115),Z7369,(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨Z456,Z4280,Z456,Z456⟩,⟨Z1073,Z5264,Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7508,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z583,Z4680,Z583,Z583⟩,⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z7006,Z2198,Z2198⟩,⟨Z3498,Z7703,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z785,Z4917,Z785,Z785⟩,⟨(R (R Z1604 u96 96) u127 127),Z6716,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7259,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4095 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z975 28),Z5106,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1837 36),Z6825,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2719,Z7414,Z2719,Z2719⟩⟩,⟨⟨(R Z490 u66 66),(R Z4343 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1103,Z5313,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6921,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7558,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4754,Z626,Z626⟩,⟨(R (R Z1339 u94 94) u122 122),Z5545,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2239 u123 123),Z7038,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3570,Z7731,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3868,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z6751,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7289,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z342 7),Z4160,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1000,Z5161,Z1000,Z1000⟩,⟨Z1905,Z6855,Z1905,Z1905⟩,⟨(R Z2771 u125 125),Z7456,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z529,Z4524,Z529,Z529⟩,⟨(R u7 Z1145 7),Z5367,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6940,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩,⟨⟨Z655,Z4778,Z655,Z655⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5732 u112 112),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u124 Z2278 124),Z7074,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z268,Z3976,Z268,Z268⟩,⟨Z894,(R Z5022 u112 112),Z894,Z894⟩,⟨Z1743,Z6776,Z1743,Z1743⟩,⟨(R Z2586 u54 54),Z7336,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1038,Z5208,Z1038,Z1038⟩,⟨(R Z1948 u54 54),Z6874,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7480,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z555,Z4600,Z555,Z555⟩,⟨(R u56 Z1195 56),Z5404,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2159,Z6978,Z2159,Z2159⟩,⟨Z3430,Z7657,Z3430,Z3430⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4806 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1472 u61 61),(R Z5796 u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2339,Z7153,Z2339,Z2339⟩,⟨Z3710,Z7815,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7846,(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z4879,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z6521,Z1553,Z1553⟩,⟨(R u63 Z2409 63),Z7223,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u7 Z312 7),Z4058,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u115 Z947 115),(R Z5081 u112 112),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u36 Z1825 36),Z6807,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u115 Z2663 115) u123 123),Z7378,(R (R u115 Z2663 115) u123 123),(R (R u115 Z2663 115) u123 123)⟩⟩,⟨⟨Z467,(R Z4288 u112 112),Z467,Z467⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7514,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4736,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1277 121),Z5475,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z7016,Z2214,Z2214⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4930 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6725,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2456,Z7263,Z2456,Z2456⟩⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z979 28),Z5138,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1844 36),Z6831,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7433,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z496,Z4379,Z496,Z496⟩,⟨(R Z1123 u94 94),Z5319,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 (R u36 Z2042 36) 56),Z6926,(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,⟨Z3318,Z7585,Z3318,Z3318⟩⟩,⟨⟨Z632,Z4760,Z632,Z632⟩,⟨(R u28 Z1344 28),Z5708,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2243,Z7054,Z2243,Z2243⟩,⟨Z3594,Z7773,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z6757,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7295,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4174,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1008,(R Z5172 u112 112),Z1008,Z1008⟩,⟨Z1914,Z6859,Z1914,Z1914⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7460,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z543,Z4531,Z543,Z543⟩,⟨(R u71 Z1158 71),(R Z5375 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z6950,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7629,Z3382,Z3382⟩⟩,⟨⟨Z664,Z4788,Z664,Z664⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5754 u112 112),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2297,Z7084,Z2297,Z2297⟩,⟨Z3656,Z7796,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z288,Z3984,Z288,Z288⟩,⟨Z901,(R Z5036 u112 112),Z901,Z901⟩,⟨(R (R Z1760 u66 66) u100 100),Z6782,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7341,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4228 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1049,Z5214,Z1049,Z1049⟩,⟨Z1954,Z6879,Z1954,Z1954⟩,⟨(R u57 Z2939 57),Z7487,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4624 u112 112),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1220,Z5423,Z1220,Z1220⟩,⟨Z2164,Z6983,Z2164,Z2164⟩,⟨Z3446,Z7669,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z4819 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,(R Z5819 u112 112),Z1490,Z1490⟩,⟨(R (R Z2346 u110 110) u125 125),Z7167,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3716,Z7823,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7828,(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4855,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1499 u125 125),Z6145,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),Z7194,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z913 u66 66),Z5064,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1791 u51 51),Z6789,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2642 115),Z7349,(R u115 Z2642 115),(R u115 Z2642 115)⟩⟩,⟨⟨(R u65 Z430 65),Z4259,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1058,Z5229,Z1058,Z1058⟩,⟨(R Z1973 u118 118),Z6885,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z7496,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4649 u112 112),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5456,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6988,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3455,Z7681,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z765,Z4905,Z765,Z765⟩,⟨(R u63 Z1566 63),Z6677,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2420 63),Z7240,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4067,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u115 Z961 115),Z5092,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1830 36),Z6814,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u56 Z2679 56),Z7389,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z476,Z4315,Z476,Z476⟩,⟨Z1087,Z5281,Z1087,Z1087⟩,⟨(R u71 Z2010 71),Z6905,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3193 62),Z7519,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4743,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1290 28),(R Z5488 u112 112),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2222,Z7025,Z2222,Z2222⟩,⟨Z3527,Z7723,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6733,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2469,Z7273,Z2469,Z2469⟩⟩,⟨⟨(R u7 Z335 7),Z4128,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z986,Z5149,Z986,Z986⟩,⟨Z1895,Z6837,Z1895,Z1895⟩,⟨Z2758,Z7440,Z2758,Z2758⟩⟩,⟨⟨Z517,(R Z4396 u112 112),Z517,Z517⟩,⟨Z1129,Z5332,Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u120 120),Z6932,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨Z647,Z4769,Z647,Z647⟩,⟨(R u28 Z1351 28),Z5717,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u36 Z2251 36),Z7063,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3615,Z7779,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z879,(R Z5005 u112 112),Z879,Z879⟩,⟨Z1712,Z6762,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7302,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1018 u92 92),Z5197,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1923,Z6865,Z1923,Z1923⟩,⟨(R u56 Z2884 56),Z7466,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z548,Z4556,Z548,Z548⟩,⟨(R u71 Z1169 71),Z5384,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6957,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7638,Z3390,Z3390⟩⟩,⟨⟨Z679,Z4793,Z679,Z679⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5764,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2318 u61 61),Z7120,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3670,Z7803,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7834,(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1510 62),Z6269,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),Z7199,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4023 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,Z5069,Z917,Z917⟩,⟨(R Z1813 u100 100),Z6794,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u115 Z2649 115),Z7365,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨Z450,Z4274,Z450,Z450⟩,⟨Z1067,Z5260,Z1067,Z1067⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7505,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,(R Z4658 u112 112),Z577,Z577⟩,⟨(R u57 Z1248 57),Z5464,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7003,Z2189,Z2189⟩,⟨Z3470,Z7700,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z775 32),Z4913,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6713,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7247,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z972 28),Z5096,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1834 36),Z6820,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u115 Z2696 115),Z7400,(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨Z485,Z4335,Z485,Z485⟩,⟨(R Z1100 u54 54),(R Z5292 u112 112),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2018 71),Z6918,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z3230 63),Z7536,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z620,Z4751,Z620,Z620⟩,⟨Z1322,Z5536,Z1322,Z1322⟩,⟨Z2233,Z7033,Z2233,Z2233⟩,⟨Z3533,Z7727,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3854,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u65 Z843 65),Z4946,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6744,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2478 u64 64),Z7283,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4136,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z990 28),Z5157,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1900,Z6852,Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),Z7453,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z522,Z4408,Z522,Z522⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨Z652,Z4775,Z652,Z652⟩,⟨Z1381,(R Z5725 u112 112),Z1381,Z1381⟩,⟨(R u36 Z2260 36),Z7070,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3644,Z7788,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z890,Z5015,Z890,Z890⟩,⟨(R u36 Z1726 36),Z6772,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2581 u54 54),Z7328,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z386,Z4212,Z386,Z386⟩,⟨(R Z1022 u92 92),(R Z5201 u112 112),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1931,Z6869,Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7472,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u28 Z552 28),Z4591,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1175 71),Z5393,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z6973,Z2145,Z2145⟩,⟨Z3425,Z7654,Z3425,Z3425⟩⟩,⟨⟨(R Z699 u94 94),Z4803,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1469 u61 61),(R Z5789 u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2332,Z7127,Z2332,Z2332⟩,⟨Z3677,Z7810,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7843,(R u65 Z24 65)⟩,⟨(R u71 Z742 71),Z4870,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1518 62),Z6337,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2402,Z7218,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z308 7),Z4051,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z942 u51 51),Z5078,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u36 Z1822 36),Z6801,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u115 Z2658 115),Z7372,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨Z459,Z4283,Z459,Z459⟩,⟨Z1074,Z5268,Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z6894,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7509,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z585,Z4733,Z585,Z585⟩,⟨(R u121 Z1271 121),Z5469,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z7007,Z2207,Z2207⟩,⟨Z3500,Z7704,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,Z4921,Z795,Z795⟩,⟨(R Z1605 u127 127),Z6717,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7260,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4096 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z976,Z5107,Z976,Z976⟩,⟨(R u36 Z1838 36),Z6826,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2731,Z7419,Z2731,Z2731⟩⟩,⟨⟨(R Z491 u66 66),(R Z4344 u112 112),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1105,Z5316,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6923,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7561,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,Z4757,Z628,Z628⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5547,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2240 u123 123),Z7044,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3581,Z7769,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3873,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z6752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7291,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1002,(R Z5165 u112 112),Z1002,Z1002⟩,⟨Z1908,Z6856,Z1908,Z1908⟩,⟨Z2825,Z7457,Z2825,Z2825⟩⟩,⟨⟨Z535,(R Z4526 u112 112),Z535,Z535⟩,⟨(R u7 Z1146 7),Z5369,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6941,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z7616,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4780,Z657,Z657⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5734 u112 112),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u124 Z2284 124),Z7075,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3651,Z7793,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z269,Z3979,Z269,Z269⟩,⟨Z895,(R Z5029 u112 112),Z895,Z895⟩,⟨Z1744,Z6777,Z1744,Z1744⟩,⟨Z2596,Z7338,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨(R Z1949 u54 54),Z6875,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2933 57),Z7481,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4607,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z5420,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2160,Z6979,Z2160,Z2160⟩,⟨Z3441,Z7658,Z3441,Z3441⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4807,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1484,(R Z5798 u112 112),Z1484,Z1484⟩,⟨(R (R Z2342 u110 110) u125 125),Z7157,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,Z7847,(R u65 Z28 65)⟩,⟨(R u71 Z749 71),(R Z4883 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1554 32),Z6525,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u63 Z2411 63),Z7225,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z948,Z5082,Z948,Z948⟩,⟨(R u36 Z1826 36),Z6809,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R u115 Z2664 115) u123 123),Z7381,(R (R u115 Z2664 115) u123 123),(R (R u115 Z2664 115) u123 123)⟩⟩,⟨⟨Z469,Z4292,Z469,Z469⟩,⟨Z1078,Z5273,Z1078,Z1078⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7515,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨(R u121 Z1279 121),Z5477,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z7017,Z2216,Z2216⟩,⟨Z3506,Z7713,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),Z4931,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6727,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2458,Z7264,Z2458,Z2458⟩⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z980,Z5140,Z980,Z980⟩,⟨Z1871,Z6832,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z7435,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z499,Z4387,Z499,Z499⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5320 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u56 Z2044 56),Z6927,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩,⟨⟨Z635,(R Z4761 u112 112),Z635,Z635⟩,⟨(R u28 Z1346 28),Z5709,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2244 36),Z7055,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3595,Z7774,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,Z4969,Z859,Z859⟩,⟨(R u65 Z1701 65),Z6758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7296,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4176,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1009,(R Z5174 u112 112),Z1009,Z1009⟩,⟨Z1919,Z6860,Z1919,Z1919⟩,⟨(R u63 Z2839 63),Z7461,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z544,Z4532,Z544,Z544⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6952,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩,⟨⟨Z673,Z4789,Z673,Z673⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5755,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2299,Z7098,Z2299,Z2299⟩,⟨Z3658,Z7798,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z289,Z3988,Z289,Z289⟩,⟨Z903,(R Z5038 u112 112),Z903,Z903⟩,⟨(R (R Z1761 u66 66) u100 100),Z6784,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2610 u122 122),Z7342,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4232,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1051,(R Z5215 u112 112),Z1051,Z1051⟩,⟨Z1957,Z6880,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z561,Z4627,Z561,Z561⟩,⟨(R Z1229 u96 96),(R Z5424 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2166,Z6984,Z2166,Z2166⟩,⟨Z3447,Z7672,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),Z4849,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5824,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7173,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3719,Z7824,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40656 ok40656)
