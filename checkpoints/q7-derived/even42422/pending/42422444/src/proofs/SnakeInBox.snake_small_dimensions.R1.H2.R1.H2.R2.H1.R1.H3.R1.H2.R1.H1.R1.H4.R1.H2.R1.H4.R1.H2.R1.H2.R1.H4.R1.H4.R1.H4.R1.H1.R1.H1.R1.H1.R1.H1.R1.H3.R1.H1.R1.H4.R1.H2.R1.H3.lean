import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s38957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 7305658332095684329492) (lf 57349)) (node (lf 6375596055) (lf 11543085080) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 9150593961442522431532) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1103492968776024076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 40134926016521) (lf 3244399) (lf 7305658338692754096160) (lf 40134926016521)) (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 119859653066816) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 1103512763743715396) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214731785) (lf 954848888546885643) (lf 7305793455477668479024) (lf 2214731785)) (node (lf 3288719403) (lf 1053928081825906716) (lf 3288719403) (lf 3288719403)) (node (lf 5839167561) (lf 126458065109076) (lf 5839167561) (lf 5839167561)) (node (lf 17114783927) (lf 828753600028393480) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 1144024265575612488) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 136347495612456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 1053965465221333078) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277077) (lf 7231844329804901122060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204357) (lf 3244363) (lf 8191048005539336503318) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 954868679756480536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 8486403093894271664182) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1103492969447112726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 3187075) (lf 828759099465662500) (lf 352267)) (node (lf 26940786663433) (lf 1116978477548240924) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 8486484164185122619456) (lf 16040845519) (lf 16040845519)) (node (lf 1958125) (lf 8781280757807751200776) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252833928) (lf 125351036780555) (lf 936857579513495614) (lf 7674638256168252833928)) (node (lf 1450033) (lf 9371999917527620468764) (lf 1450033) (lf 1450033)) (node (lf 6510157849) (lf 139652607492186) (lf 6510157849) (lf 6510157849)) (node (lf 2007229) (lf 882806691161735176) (lf 2007229) (lf 2007229))) (node (node (lf 10537361555) (lf 16644137080) (lf 10537361555) (lf 10537361555)) (node (lf 103366039781530) (lf 8264961094718503436332) (lf 103366039781530) (lf 103366039781530)) (node (lf 9371954918371161129118) (lf 9371954915616207143002) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522845) (lf 8191120057635816423436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 7674593214670058078230) (lf 1409359877)) (node (lf 1335331) (lf 14630469656) (lf 1335331) (lf 1335331)) (node (lf 4899528713) (lf 8486457137089800208438) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261609034) (lf 1103492970386636836) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774698310208405636) (lf 85770966892568) (lf 7674728330355460833316) (lf 774698310208405636)) (node (lf 15771984035) (lf 9150404801462079504412) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 8043735289215570313288) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 6493929528659879837704) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1026920777309929512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 1026937269984608340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 8191291192222633558024) (lf 3187075) (lf 3187075))) (node (node (lf 10478164980977407000588) (lf 1008926169741606923) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 123709957996704) (lf 9150621013826612281444) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 828744804740546580) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 828753601236353050) (lf 11074183301)) (node (lf 2751766563) (lf 123151745466392) (lf 2751766563) (lf 2751766563)) (node (lf 1663051) (lf 8412724203990356328502) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1103489672254357546) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 9328836632) (lf 909828290939273254) (lf 1695889)) (node (lf 103915460059301) (lf 123155772080156) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785989) (lf 9371927884122838220872) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007253) (lf 7231844327605877866504) (lf 2007253) (lf 2007253))) (node (node (lf 116558702747780) (lf 1144019866924613643) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638307680279) (lf 14630469672) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241869909) (lf 8634103163766457532500) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 85767678558232) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 981879282807259180) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 1103475376321282056) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 7674566191972782178324) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 7674638249566820237332) (lf 548869)) (node (lf 14966595743) (lf 1026915279751708696) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 9371981911925203976236) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 738671711003901972) (lf 16040911075) (lf 16040911075))) (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 7305793446681575456800) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 1144040757645852696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 128655746220096) (lf 6375989319) (lf 6375989319)) (node (lf 17114718443) (lf 1103503968455868496) (lf 17114718443) (lf 17114718443))) (node (node (lf 5436088337) (lf 1144000075715018763) (lf 107764488110142) (lf 5436088337)) (node (lf 3154468903) (lf 9150566931048665137180) (lf 3154468903) (lf 3154468903)) (node (lf 8120967255) (lf 14630469718) (lf 8120967255) (lf 8120967255)) (node (lf 25233924214) (lf 7674593206973476683784) (lf 25233924214) (lf 25233924214))) (node (node (lf 1677910025) (lf 1138774) (lf 1677910025) (lf 1677910025)) (node (lf 12886417590) (lf 1117012562409111592) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424395685918) (lf 1053967664244621398) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 6125057699778824273932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3178833) (lf 828750302432985110) (lf 1204359)) (node (lf 123705863954589) (lf 1053947873035026456) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 12214517814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040039) (lf 747685507328426016) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 3416479) (lf 7674638258362913259556) (lf 1400971)) (node (lf 1333091880732491784) (lf 774704903586414620) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1513262256791076880) (lf 9371981922920320254016) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040730801) (lf 6051198663690790535176) (lf 16040730801) (lf 16040730801))) (node (node (lf 5570207763) (lf 136348502523944) (lf 8781541999571487998020) (lf 5570207763)) (node (lf 35737416572945) (lf 900814488306286632) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691792315561036808216) (lf 136354475212896) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 134156258083004) (lf 1071957875511640072) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 14698143899) (lf 981901273039798283) (lf 14698143899) (lf 14698143899)) (node (lf 1548445) (lf 9371765739143089799212) (lf 1548445) (lf 1548445)) (node (lf 6510338129) (lf 9371972930014716657754) (lf 6510338129) (lf 6510338129)) (node (lf 3277089) (lf 1071957875780075532) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 999881586957074454) (lf 2483134469)) (node (lf 2886000675) (lf 15704342552) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 981884780365398070) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176132714901618730) (lf 134702523793446) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 253969) (lf 94567060045848) (lf 8191264186018032074788) (lf 253969)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 7674521149379438624776) (lf 2007267) (lf 2007267))) (node (node (lf 1677893637) (lf 981884780365135883) (lf 1677893637) (lf 1677893637)) (node (lf 1499315) (lf 981890277923356712) (lf 1499315) (lf 1499315)) (node (lf 121510733439179) (lf 1144030862041071700) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 5903624713299868942348) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682651) (lf 1035951068926492768) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 125355869110316) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 9372063007504822370404) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 6051225691885624573972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3457381) (lf 999883785980330010) (lf 1105927)) (node (lf 55528357437477) (lf 136347495612440) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206509461699) (lf 8486529194683838267446) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 1103490772168654896) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302663) (lf 125353386082328) (lf 7305793449980110340134) (lf 1302663)) (node (lf 97318390243469) (lf 136349911810076) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364932) (lf 9150593976835685220424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147479) (lf 6125057697579801018376) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 954873081225707592) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 16643981352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 9150621005030519259220) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 6493929530858903093260) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939724) (lf 1035913683047514136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1053936877918928940) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594596) (lf 1103489669972656136) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408183) (lf 6493992585651732906004) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 999900282278887444) (lf 286731)) (node (lf 1318945) (lf 12214255640) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 105565330604086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 1103489670777962516) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3424627) (lf 6494001601647080685604) (lf 900799099506311300)) (node (lf 127005338427555) (lf 774704900767809564) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448519) (lf 8043735284817523802176) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 5682227753418909384712) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 109960223064104) (lf 936856486981271620) (lf 11879456909)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 8120885273) (lf 15704342614) (lf 8120885273) (lf 8120885273)) (node (lf 1007723) (lf 7305676339897124077576) (lf 1007723) (lf 1007723))) (node (node (lf 2214797321) (lf 15033171979) (lf 2214797321) (lf 2214797321)) (node (lf 136352328261814) (lf 1053967664244621352) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 1117019159478976598) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3293521) (lf 828752501456273430) (lf 1335435)) (node (lf 123708011454621) (lf 109956934729752) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177416278150) (lf 126456051843126) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1876169) (lf 1103473179177041956) (lf 1876169) (lf 1876169))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 891813892295540772) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 8486276978811053899804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 119860189937736) (lf 15101206735) (lf 15101206735)) (node (lf 1712305) (lf 7231790284410349322248) (lf 1712305) (lf 1712305))) (node (node (lf 12013707411) (lf 11543085067) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 981879282806915112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 136354743648356) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 999873890375680008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236565) (lf 123151745466379) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 8633941012189639344172) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600452128) (lf 9372063002007264231514) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 7674755338759085572108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 6051252716781923729434) (lf 4630814725)) (node (lf 15235063971) (lf 981901273039798296) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 1053942375477067830) (lf 14027399367) (lf 14027399367)) (node (lf 129207851638955) (lf 1103490771497566246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 105557411430411) (lf 828755801064947750) (lf 385035)) (node (lf 59926672416781) (lf 7822320292945868685340) (lf 59926672416781) (lf 59926672416781)) (node (lf 981901281160872082) (lf 1026930672914841672) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 6051225685288554807304) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 12885426187) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 13422362664) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8634058127770183745620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 1117021359509012586) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 139649520484396) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 134700107522068) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 7305604288900155785236) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3457383) (lf 828752502127362080) (lf 581639)) (node (lf 88255274378863047984037892) (lf 1035947767908483096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 9372062982216054931510) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 128652189450264) (lf 8781541983078813581350) (lf 1695903)) (node (lf 130303739076749) (lf 8486457122796149047324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 9150620998433449492552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523800631) (lf 738665109840494600) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279848181766) (lf 981894675969933323) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 1008922871206674472) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1008926169741606998) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 94560953106456) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 1103503963624030216) (lf 15369789637) (lf 15369789637)) (node (lf 3244351) (lf 7305649324896429572116) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8191237155624174780436) (lf 548899)) (node (lf 35736342732817) (lf 1026920777309929496) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1103472078725873686) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576452) (lf 3424633) (lf 7674593222366639472676) (lf 109960827576452)) (node (lf 1035927981531652230) (lf 954848888546983964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 1008911876090413120) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 6272523563778688778248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940553) (lf 116553870016523) (lf 999907981276201030) (lf 14026940553)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 8120868937) (lf 125358956118106) (lf 8120868937) (lf 8120868937)) (node (lf 893021) (lf 7453277314084833198088) (lf 893021) (lf 893021))) (node (node (lf 10404368998033136959498) (lf 15704342539) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12013887643) (lf 1144050653250650152) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612319) (lf 8412724223781565628506) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3424597) (lf 6494001593950499291158) (lf 1597603)) (node (lf 1008911880453079196) (lf 1117002666804314136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899528773) (lf 954863182332723254) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 101166076616740) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3441023) (lf 891802890870964260) (lf 95118293082253)) (node (lf 11611234467) (lf 819740899860201500) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 128656283091016) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 8781316786604770230280) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 139653681234026) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114775790) (lf 8781532959386884407304) (lf 17114775790) (lf 17114775790))) (node (node (lf 51129505521677) (lf 128649974693899) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893667069982) (lf 8043681230626878980140) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890896033) (lf 8634112177562782056544) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408169) (lf 5903633724897170210836) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 7305631313796454940698) (lf 13221568645)) (node (lf 12013887651) (lf 1053958868151468056) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 8412697182392592056374) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062978719843958954) (lf 936839990213214246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 116557292929048) (lf 7674638259462424887334) (lf 1187979)) (node (lf 11068532859376786243596) (lf 9371846795140289593372) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241820693) (lf 8265123239698251857992) (lf 6241820693) (lf 6241820693)) (node (lf 1728691) (lf 6051252706886319079432) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1008911876090232843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 169328146415636) (lf 1117002666804314152) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253801626) (lf 8634085149367948017748) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 819740897712504856) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115221553312) (lf 8486457131592242069548) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 1103466580228128776) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 6125039689778361270292) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3457387) (lf 8191093047033168429088) (lf 1630343)) (node (lf 1026915284114751620) (lf 1035951066443415576) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 134706147819630) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 101166881423408) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 981870486714236956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641470487) (lf 14227783764) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114800375) (lf 7674584199774221926408) (lf 17114800375) (lf 17114800375))) (node (node (lf 100065692762246) (lf 1035937874518523976) (lf 100065692762246) (lf 100065692762246)) (node (lf 135801968320663) (lf 119852807929896) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1117012562409111638) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7674539165976971395084) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 119852807553048) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 9371927868729675431980) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1103475376589717516) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8781388850795878055956) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 7674593213570546450452) (lf 90117)) (node (lf 6375858207) (lf 954857684640038936) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 9150611975841031946284) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012121219142) (lf 1103496267310956556) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 40134926082057) (lf 3260783) (lf 7674593220167616217120) (lf 40134926082057)) (node (lf 56628003282983) (lf 1053967664244621336) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 123158187999296) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 1103496271203270726) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 85767678558219) (lf 7674728336952530599984) (lf 3288473609)) (node (lf 3288719399) (lf 1116978477548617756) (lf 3288719399) (lf 3288719399)) (node (lf 8120885333) (lf 128657088397396) (lf 8120885333) (lf 8120885333)) (node (lf 16577781943) (lf 7231871349203642138632) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 14227767307) (lf 1677910037) (lf 1677910037)) (node (lf 1107986675685179542) (lf 1008926169741606952) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825364451415) (lf 1117015860944044118) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335429) (lf 3260747) (lf 6051252714582900473878) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 105558888153112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98530627489893313900199942) (lf 9150485880549023481910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1103496267982045206) (lf 1892581) (lf 1892581))) (node (node (lf 614411) (lf 3219847) (lf 7231916400593078714404) (lf 614411)) (node (lf 26940786647049) (lf 1144000075715117084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 16040960177) (lf 5534689829625983565832) (lf 16040960177) (lf 16040960177))) (node (node (lf 1204243) (lf 126452897726504) (lf 1071965570347876414) (lf 1204243)) (node (lf 26941189365801) (lf 9372062967922403770396) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 125359358771296) (lf 8120967193) (lf 8120967193)) (node (lf 1941725) (lf 891813890416492552) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 17046683659) (lf 120407060603027) (lf 120407060603027)) (node (lf 11946770586) (lf 8412535047308448284716) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621381278) (lf 8486529214475047567450) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178785) (lf 8781415867995595816972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 6494019608349008805910) (lf 2483101701)) (node (lf 2617548835) (lf 15033171992) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 8634031089679745056822) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133265261609002) (lf 1103496268921569316) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 774704907479523466) (lf 85763786211339) (lf 8191237164420267802660) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 7379562406379015110684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987))) (node (node (lf 1946329107) (lf 954863182198259723) (lf 1946329107) (lf 1946329107)) (node (lf 1466419) (lf 1035927976698888232) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 1035944469373567060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 8781587002582412951560) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 1053962166686400523) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356162593) (lf 11543429164) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709823778976) (lf 9371981942711529554020) (lf 123709823778976) (lf 123709823778976)) (node (lf 3309867) (lf 7231799298206673846292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 7453250302382673575962) (lf 13221666949)) (node (lf 3020202019) (lf 125351037157400) (lf 3020202019) (lf 3020202019)) (node (lf 12175256455500754599946) (lf 8486511180285328752694) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 1103490771766001706) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 119852807421963) (lf 936849888703545382) (lf 1302667)) (node (lf 95119232770189) (lf 125354795368476) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330785941) (lf 8412724213885960978504) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 7305631303900850290696) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 15033172008) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869853) (lf 9150611997831264501844) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 6051207673089068548108) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 981870486713761816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5570601027) (lf 1008900880974135340) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 1103478674856214536) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 8781370836397368541204) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 101165002375188) (lf 155655)) (node (lf 10671579287) (lf 1035922479140667416) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 9150638997438796218412) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 1103473178103300116) (lf 15504007367) (lf 15504007367))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 7674728328156437577760) (lf 79791760605869319544422404)) (node (lf 88859811120685952419553286) (lf 1117021358502264856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 1103512764549021776) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219409) (lf 94560953106443) (lf 108863999754302) (lf 5436219409)) (node (lf 4228243499) (lf 9371927859933582409756) (lf 4228243499) (lf 4228243499)) (node (lf 6510272537) (lf 15033172054) (lf 6510272537) (lf 6510272537)) (node (lf 16712130745) (lf 8191102041038283653128) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 14630469643) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 1026943867054456872) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658223678075989245982) (lf 1117018059967332438) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 6272631652368769122316) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3211601) (lf 6125057705276382412822) (lf 1335431)) (node (lf 123708011454623) (lf 1116998268757737496) (lf 123708011454623) (lf 123708011454623)) (node (lf 927851487757353094) (lf 119858981978166) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1892553) (lf 134702523744288) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 3441021) (lf 8191147092427720228900) (lf 1663115)) (node (lf 1400875) (lf 8043555121041219354652) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 9371999937318829768768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941713) (lf 6124985639985762959368) (lf 1941713) (lf 1941713))) (node (node (lf 1812127763) (lf 136348770959400) (lf 8191291225207982391364) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 11543085096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449786155032) (lf 139653010145376) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2089087) (lf 882780298319216648) (lf 2089087) (lf 2089087))) (node (node (lf 14698111123) (lf 1035944471588290644) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 9150621008329054142554) (lf 6510338081) (lf 6510338081)) (node (lf 3326241) (lf 909804095509348364) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 11208532131) (lf 16643981336) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 1008906378532274230) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 101166210834470) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 94560952975371) (lf 8191291207615796346916) (lf 385041)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 8191029983444245594120) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 1008906378532012043) (lf 5704458261) (lf 5704458261)) (node (lf 12282388643) (lf 1008911876090232872) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 8265123246295321624660) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 126455380754476) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 9371999958209550696550) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 6125012668180596998164) (lf 3440941) (lf 3440941)))) (node (node (node (lf 73735) (lf 3539301) (lf 8781541976481743814682) (lf 73735)) (node (lf 6778331173) (lf 139646433148952) (lf 6778331173) (lf 6778331173)) (node (lf 129207314800843) (lf 9371972910223507357750) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 1103492971191943216) (lf 1941733) (lf 1941733))) (node (node (lf 1433735) (lf 126452897726488) (lf 7674728331454972461094) (lf 1433735)) (node (lf 103915728511117) (lf 139648446742556) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364884) (lf 9371954905720602493000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 6272631650169745866760) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 954873081494143048) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 17046683688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 9150639019429028773972) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 6051225687487578062860) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 1053928081825431576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1116987273641639980) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103490769484300296) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 828752501322055700) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 1071957876316946452) (lf 548875)) (node (lf 35736342749213) (lf 100061329932312) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670170696942895236) (lf 8043645207327418089526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1103490770289606676) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3252619) (lf 828753601907441700) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 864776894657396764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 17114718383) (lf 5903588682303826657288) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 1105960) (lf 999906881764573252) (lf 14026940557)) (node (lf 7449600047) (lf 9371954881531346681884) (lf 7449600047) (lf 7449600047)) (node (lf 6510256201) (lf 16643981398) (lf 6510256201) (lf 6510256201)) (node (lf 1007707) (lf 828759097586614280) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 15033524320) (lf 1269787) (lf 1269787)) (node (lf 16644571321) (lf 1117018059967332392) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 1117021358502264918) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 8191093036038052151308) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3342673) (lf 738672806421889046) (lf 1597579)) (node (lf 123708011454609) (lf 1008916274136809496) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 128655075131446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711983305) (lf 1103475378200330276) (lf 16711983305) (lf 16711983305))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 936849888569327652) (lf 9887652990688889487364)) (node (lf 10994736874783047434250) (lf 8633850931400998748188) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206729) (lf 123158724870216) (lf 15101206729) (lf 15101206729)) (node (lf 130857723101360) (lf 7305577260705321746440) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14161191059) (lf 94563771711499) (lf 8781587036667273412678) (lf 14161191059)) (node (lf 106114751783085) (lf 1008900880973791272) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189267) (lf 139653278580836) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902398014) (lf 7305793433487435923464) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888236557) (lf 125351037157387) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 109962706092076) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025212113) (lf 8486529217773582450784) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227943) (lf 8191264172823892541452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 6125039693076896153626) (lf 9463472261)) (node (lf 11476983971) (lf 1008922871206674456) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 1116992771199778870) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458690250) (lf 891803993939427366) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647199) (lf 109960223064088) (lf 828759099599880230) (lf 647199)) (node (lf 11068262641749675245580) (lf 900805693153017884) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 1053952271081717832) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 6125012661583527231496) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 954868679756480523) (lf 117108525670547) (lf 117108525670547)) (node (lf 3422855189) (lf 954873077803057192) (lf 3422855189) (lf 3422855189)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1117021359777448042) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054320) (lf 954857684774584364) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789635) (lf 1103458883646619656) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7674539170375017906196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3359083) (lf 738678303980027936) (lf 1122439)) (node (lf 125905692565637) (lf 1117012562409111576) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398212746) (lf 109964048269376) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324327) (lf 134703463465030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 136348502523928) (lf 8191291208715307974694) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8634031075386093895708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376054855) (lf 9371981927318366765128) (lf 6376054855) (lf 6376054855)) (node (lf 7986798679) (lf 7231862342004387381256) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 981894679258415176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 1026937269984591912) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 1026940568519524438) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 105557411561496) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 1103512759717183496) (lf 15369789605) (lf 15369789605)) (node (lf 3277119) (lf 7453223277486374420500) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7674737328758622568468) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 1035927976698888216) (lf 53328528777233) (lf 53328528777233)) (node (lf 56629748359235) (lf 7822320307239519846454) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 1103473178237517846) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 3449251) (lf 8191102056431446442020) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1008892084880736284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1116998268757917760) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 6493884492663606050824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879587985) (lf 9060401192) (lf 1071965575314260038) (lf 11879587985)) (node (lf 11745452199) (lf 9371972895929856196636) (lf 11745452199) (lf 11745452199)) (node (lf 5704851481) (lf 126458467762266) (lf 5704851481) (lf 5704851481)) (node (lf 208915397443676) (lf 7674638242969750470664) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (node (lf 12617924778) (lf 7379517379178834346028) (lf 12617924778) (lf 12617924778)) (node (lf 1144037465621479630) (lf 8486511200076538052698) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391773) (lf 8191102043237306908684) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 1144024264971190296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 8043735279319965663286) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 134701180764196) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293049477) (lf 3473791) (lf 936838887815757860) (lf 95118293049477)) (node (lf 129204227498147) (lf 8043600157037493141532) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322158224) (lf 136352864600136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007715) (lf 5903633718300100444168) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 864791193073483830) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1144008871808172072) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961290) (lf 139654620758136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114775774) (lf 7674737322161552801800) (lf 17114775774) (lf 17114775774))) (node (node (lf 10477894764999764770828) (lf 136348502523990) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732696719620923834398) (lf 8265042159511796252716) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709958095056) (lf 9150621011627589025888) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457321) (lf 6051207677487115059220) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 7453205266386399789082) (lf 10000375941)) (node (lf 15235113123) (lf 1117009263874179096) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 8634058111277509328950) (lf 13490495625) (lf 13490495625)) (node (lf 1071985919098699946) (lf 1071947979034574886) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 116553869885451) (lf 101166210334758) (lf 1187975)) (node (lf 97318390292645) (lf 116558702215196) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704818709) (lf 8486484168583169130568) (lf 5704818709) (lf 5704818709)) (node (lf 1108019663920054450) (lf 6125039683181291503624) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558702747794) (lf 1026926277217255488) (lf 116558702747794) (lf 116558702747794)) (node (lf 20669825044) (lf 1144024264971190312) (lf 20669825044) (lf 20669825044)) (node (lf 990912328639266970) (lf 9150593983432754987092) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 900805692213133336) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 8634031084182186917932) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007331) (lf 1103469878763061256) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 828750302298767380) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3506539) (lf 8781388857392947822624) (lf 1122313)) (node (lf 125355399856260) (lf 1053965465221333016) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 9150485886046581620800) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 1103490773510832196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 900805696441352220) (lf 891813893100847152) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1008892084881113116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641372183) (lf 119860995244116) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 8191093033839028895752) (lf 16712130791) (lf 16712130791))) (node (node (lf 100066162565254) (lf 1053952273028038728) (lf 100066162565254) (lf 100066162565254)) (node (lf 828762948696850582) (lf 123151745466408) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332690034775) (lf 1144034160575987798) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 6051252709085342334988) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 123151745089560) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 8412724198492798189612) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1103478675124649996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 6494001592850987663380) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 6494019607249497178132) (lf 155653)) (node (lf 10805829787) (lf 94563771711512) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 9371972904725949218860) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1103469879568367636) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 7305703374689027883040) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 1144039658134208536) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 125357211287616) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 1103503967784779846) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5435957257) (lf 981870486713761803) (lf 7674737344151785357360) (lf 5435957257)) (node (lf 4228259887) (lf 8265123215508996046876) (lf 4228259887) (lf 4228259887)) (node (lf 5839167513) (lf 136353669906516) (lf 5839167513) (lf 5839167513)) (node (lf 1144050661371723958) (lf 7305658325498614562824) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143619768329) (lf 1106006) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107986125593821334) (lf 1026940568519524392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105784551419033653416149022) (lf 1144037459110920278) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 7453205258689818394636) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3293515) (lf 6125039690877872898070) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 981890277923356696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217785703672605851654) (lf 9371846809433940754486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 134702523695130) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155211) (lf 3375485) (lf 7305703376888051138596) (lf 1155211)) (node (lf 1333091880732508196) (lf 94568469331996) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502259728) (lf 8412724209487914467392) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958097) (lf 5682263782215928414216) (lf 1958097) (lf 1958097))) (node (node (lf 1543675923) (lf 126453166161960) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 35737416622121) (lf 819749693805658152) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120770585) (lf 126458870415456) (lf 8120770585) (lf 8120770585)) (node (lf 1941693) (lf 936849886690279432) (lf 1941693) (lf 1941693))) (node (node (lf 14698127515) (lf 116557292945492) (lf 14698127515) (lf 14698127515)) (node (lf 1581245) (lf 8486322023603420708908) (lf 1581245) (lf 1581245)) (node (lf 1144036915530023070) (lf 8634103167064992415834) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211553) (lf 828759097855049740) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 7305703369191469744150) (lf 4630585349)) (node (lf 2885984291) (lf 15301640216) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 9150539923744552026166) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 1103503965503078436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774704907278172292) (lf 9060024344) (lf 7674737337554715590692) (lf 774704907278172292)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 8486457146985404858440) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13651140118577370775602) (lf 7231799291609604079624) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1946361877) (lf 100064618528822) (lf 1946361877) (lf 1946361877)) (node (lf 450611) (lf 1116992771199516712) (lf 450611) (lf 450611)) (node (lf 122610379350219) (lf 1053958868151484500) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 1117012563415990362) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 119858310889516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 9150639028225121796196) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 7305586274501646270484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 7453277323980437848090) (lf 13221798021)) (node (lf 6778298403) (lf 126450683002904) (lf 6778298403) (lf 6778298403)) (node (lf 12175328513094792527882) (lf 8634085132875273601078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 1103496269324222506) (lf 1941739) (lf 1941739))) (node (node (lf 1433739) (lf 123154362794008) (lf 999900283486847014) (lf 1433739)) (node (lf 103915460059277) (lf 126454307012636) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 8486511190180933402696) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523817079) (lf 7674566185375712411656) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830433718291) (lf 13422878792) (lf 47830433718291) (lf 47830433718291)) (node (lf 65425170161703) (lf 15301640232) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 9371972926716181774420) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 6124994649384040972300) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 1008892084880637976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 1026915279752052780) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 134702523547656) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 6125057704176870785044) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 882806691967041556) (lf 548871)) (node (lf 14966579355) (lf 1053936877918584856) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404162) (lf 9371999926323713490988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504007335) (lf 134702523645972) (lf 15504007335) (lf 15504007335))) (node (node (lf 79791760605869320014209030) (lf 3359091) (lf 7674737335355692335136) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 1144042956669141016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 139650862661696) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 100059182333963) (lf 114361557975102) (lf 9731940489)) (node (lf 7449468971) (lf 8412724189696705167388) (lf 7449468971) (lf 7449468971)) (node (lf 8120885321) (lf 15301640278) (lf 8120885321) (lf 8120885321)) (node (lf 136905708437688) (lf 8781397851398063046664) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214797333) (lf 14630871130) (lf 2214797333) (lf 2214797333)) (node (lf 136352328261814) (lf 1035951066443415592) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 1144039658134208598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 828752500785184780) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3244369) (lf 6272631657866327261206) (lf 1597575)) (node (lf 106113677893777) (lf 13422362648) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 123157516910646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 1103496268653133856) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 3473789) (lf 101166076117028) (lf 1155085)) (node (lf 58826892337187) (lf 8264916049926136627228) (lf 58826892337187) (lf 58826892337187)) (node (lf 1513262256791027728) (lf 116561655005256) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1941681) (lf 6493920521460625080328) (lf 1941681) (lf 1941681))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 8781650085962545086532) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900401952093700120) (lf 126459138850916) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 69826438225983) (lf 891787497708175368) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8043492070650799079562) (lf 1144030862041055243) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 7822284272944942678060) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 9150639022727563657306) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 7674737324360576057356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 7674737329858134196246) (lf 2483200005)) (node (lf 11476967587) (lf 17046683672) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1026920777310191670) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 91267720003622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 100064618266648) (lf 8781587017975575740452) (lf 647185)) (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 981894675970048072) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8781325793804024987656) (lf 2007219) (lf 2007219))) (node (node (lf 1946329093) (lf 1144014369366392843) (lf 1946329093) (lf 1946329093)) (node (lf 12282388627) (lf 1026926274868150312) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 8412697198885266473044) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 6124985642184786214924) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 1144037459110920203) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 128654404042796) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 9372063008604333998182) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 828747003763834900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3408231) (lf 6125057710773940551712) (lf 188423)) (node (lf 6778363941) (lf 1008926169741606936) (lf 6778363941) (lf 6778363941)) (node (lf 129207314768067) (lf 9371981917422762115126) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 1103496269726875696) (lf 1941677) (lf 1941677))) (node (node (lf 1695879) (lf 128649974185991) (lf 7674737338654227218470) (lf 1695879)) (node (lf 130304007577741) (lf 954848888681562140) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098995421161226388) (lf 9150611991234194735176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800679) (lf 6493992579054663139336) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 109960223178824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 116554004594728) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853205) (lf 9371999948313946046548) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 6125012663782550487052) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 1116978477548142616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 1144008871808516140) (lf 15235326147) (lf 15235326147)) (node (lf 13134568224772871192612) (lf 1103492968507588616) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522871) (lf 738671706910261268) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 7305793440084505690132) (lf 286739)) (node (lf 35736342732825) (lf 981884780365135896) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 9150449851752004452406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1103496267847827476) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3375481) (lf 7305658340891777351716) (lf 109960357789828)) (node (lf 1035923583015338118) (lf 900805692213231644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 6051162634893771505672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 327691) (lf 1071964475802632260) (lf 10805715081)) (node (lf 11879702699) (lf 8486529180390187106332) (lf 11879702699) (lf 11879702699)) (node (lf 8120967253) (lf 17046683734) (lf 8120967253) (lf 8120967253)) (node (lf 1007725) (lf 7231916385199915925512) (lf 1007725) (lf 1007725))) (node (node (lf 10404098780955983101962) (lf 15301640203) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685041819) (lf 1144039658134208552) (lf 12685041819) (lf 12685041819)) (node (lf 140202833862815) (lf 1144042956669141078) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 8781388846397831544844) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3277139) (lf 7305649325995941199894) (lf 1335443)) (node (lf 864779649745649808) (lf 1026930672914726936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1646665) (lf 136351656640566) (lf 1646665) (lf 1646665)) (node (lf 2040009) (lf 1103478676735262756) (lf 2040009) (lf 2040009))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 999900283352629284) (lf 9887652997285959254020)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 123709085524113) (lf 125357748158536) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007735) (lf 7674512142180183867400) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 8781650087062056714310) (lf 10403111059)) (node (lf 11879702701) (lf 1035922479140667432) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 136354877866086) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 7674728314962298044424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15944730714125) (lf 125353654517846) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 7822320301741961707564) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 9150612004428334268512) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260711) (lf 8781559983183671934988) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 828750302701420570) (lf 10000343173)) (node (lf 12013854883) (lf 1026937269984591896) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 1144014369366655030) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458690218) (lf 1103492970520854566) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647215) (lf 109955994812427) (lf 7305703377987562766374) (lf 647215)) (node (lf 11068532859376786292772) (lf 8043681221830785957916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933397) (lf 1117002666804428872) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 6493947543058389352456) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 105558888153099) (lf 117108525670533) (lf 117108525670533)) (node (lf 20669939748) (lf 981894675969933352) (lf 20669939748) (lf 20669939748)) (node (lf 999920078253867210) (lf 9371927890719907987540) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 666609714825691148) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 85764591550488) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115490054304) (lf 8265096202707324796972) (lf 106115490054304) (lf 106115490054304)) (node (lf 15369789603) (lf 1103463281693196296) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8781343814799604269076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7231862355198526914592) (lf 1237127)) (node (lf 94569074278532) (lf 1144034160575987736) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 7822320312737077985344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076833839) (lf 134704134553680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 136348770959384) (lf 828759099868315690) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 9150539909450900865052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376054807) (lf 9150639012831959007304) (lf 6376054807) (lf 6376054807)) (node (lf 7986798647) (lf 7305649318299359805448) (lf 7986798647) (lf 7986798647))) (node (node (lf 819742003734659206) (lf 1008916276754251848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 1117009263874179112) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1035947767908483158) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 327704) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 15906676933) (lf 1103463281961631756) (lf 15906676933) (lf 15906676933)) (node (lf 3309887) (lf 7674584206371291693076) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 8191246162823429537812) (lf 1106053)) (node (lf 53330676293661) (lf 1053942375476805656) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 8043681236124437119030) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 134702523662358) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 3473785) (lf 828755800930730020) (lf 106507)) (node (lf 26940786663461) (lf 1026906483658653724) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 8265123235300205346880) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027071633) (lf 119852807553035) (lf 891820483057057854) (lf 14027071633)) (node (lf 16040452267) (lf 9150620974244193681436) (lf 16040452267) (lf 16040452267)) (node (lf 8120868889) (lf 128657491050586) (lf 8120868889) (lf 8120868889)) (node (lf 2007277) (lf 8781442887394336833544) (lf 2007277) (lf 2007277))) (node (node (lf 10671595675) (lf 16644104312) (lf 10671595675) (lf 10671595675)) (node (lf 12617924762) (lf 100067101294636) (lf 12617924762) (lf 12617924762)) (node (lf 1008928926708908190) (lf 8634085152666482901082) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7231871356900223533078) (lf 1089541)) (node (lf 1008911880453079184) (lf 14227767320) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436416071) (lf 8265096208204882935862) (lf 5436416071) (lf 5436416071)) (node (lf 61030076801099) (lf 1103489671851704356) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 999889283538468900) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 8486322014807327686684) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 139651399532616) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 6051207670890045292552) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 12214255656) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 981901273039814740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114710238) (lf 8191246156226359771144) (lf 17114710238) (lf 17114710238))) (node (node (lf 10478164982626875818004) (lf 136348770959446) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 96114251527134608588390430) (lf 8486403088396713525292) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709958095008) (lf 9150639026026098540640) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162411) (lf 6124994653782087483412) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 7674566195271317061658) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1144030862041055256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 9150566945342316298294) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 1103478677137915946) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 116557561364504) (lf 882806693175001126) (lf 1302673)) (node (lf 103915728511147) (lf 10469687324) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132995510293) (lf 8634058121173113978952) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040053) (lf 6493974564656153624584) (lf 2040053) (lf 2040053))) (node (node (lf 116558232961156) (lf 1035933476472012864) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 10469212184) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1103472077786349576) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 7231844334202947633172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541129293829) (lf 3539307) (lf 6494001599448057430048) (lf 22541129293829)) (node (lf 1026915284114751620) (lf 1117015860944044056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 116561118134336) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 1103492972534120516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 10469212171) (lf 1071957878195994672) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1026906483659030556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038389123694614) (lf 123159530176596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 8781388844198808289288) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986675685277862) (lf 125351037157416) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825498701915) (lf 1026943867054456918) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 6125039685380314759180) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 125351036780568) (lf 6375596059) (lf 6375596059)) (node (lf 11953868501719538221060) (lf 8486511174787770613804) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 134702523580428) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7305703368091958116372) (lf 286725)) (node (lf 10805829783) (lf 981879282806915096) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 9150620983040286703660) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012120989734) (lf 1103472078591655956) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 891813892027105312) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 1117019159478976536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 126456722931776) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 1103496271471706186) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 8781541988576371720240) (lf 3288604689)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 6510272585) (lf 139652204838996) (lf 6510272585) (lf 6510272585)) (node (lf 2039929) (lf 7453232278088559411208) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 704523) (lf 2214797335) (lf 2214797335)) (node (lf 136902151184567) (lf 1035947767908483112) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424664121374) (lf 1035953265466703958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 7674566187574735667212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3342667) (lf 6493974572352735019030) (lf 1138823)) (node (lf 106113677910173) (lf 1026926274868150296) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217821735768226848774) (lf 116560447045686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023753) (lf 1103472079396962336) (lf 15504023753) (lf 15504023753))) (node (node (lf 1269899) (lf 3391869) (lf 7453277329477995986980) (lf 1269899)) (node (lf 1333088032240467976) (lf 7822194192156302082076) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1513254010252492816) (lf 9150593972437638709312) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958065) (lf 5903624711100845686792) (lf 1958065) (lf 1958065))) (node (node (lf 1812111379) (lf 128652189450280) (lf 8191246189211708604484) (lf 1812111379)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449786155080) (lf 128657893703776) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1810621) (lf 999900281473581064) (lf 1810621) (lf 1810621))) (node (node (lf 10671579283) (lf 116554004594699) (lf 10671579283) (lf 10671579283)) (node (lf 1548461) (lf 9150404810258172526636) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7453277316283856453644) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 891813891356016662) (lf 1409392645)) (node (lf 3422855203) (lf 15435874328) (lf 3422855203) (lf 3422855203)) (node (lf 4899512329) (lf 9371900852629469298742) (lf 4899512329) (lf 4899512329)) (node (lf 109412288167125515646877738) (lf 1103478676869480486) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 2684551179) (lf 8191246171619522560036) (lf 139275)) (node (lf 26941055131685) (lf 864776896133988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 8634031099575349706824) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 7305586267904576503816) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 100061329932299) (lf 46731190542357) (lf 46731190542357)) (node (lf 417811) (lf 954868679756480552) (lf 417811) (lf 417811)) (node (lf 122610379350171) (lf 1117009263874195540) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 1144034160575987723) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 123156845821996) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 9371999957110039068772) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 8191029990041315360788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 909811792090742810) (lf 7231862348606289805445)) (node (lf 3020234789) (lf 128649974693912) (lf 3020234789) (lf 3020234789)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 134702523875376) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695883) (lf 123151744958475) (lf 1071957877524906022) (lf 1695883)) (node (lf 103915728511141) (lf 128653330300956) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 8634085142770878251080) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 8781370829800298774536) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 13422362635) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 15435874344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 8634112170965712289876) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 1026906483658555416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 1035922479141011500) (lf 13356277955) (lf 13356277955)) (node (lf 1603340847750594628) (lf 134699301715976) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3359031) (lf 6272631656766815633428) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 936849887495585812) (lf 155659)) (node (lf 14966579351) (lf 1116987273641295896) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 9372062976718496792620) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 134700107022356) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174032212100) (lf 3391859) (lf 8781541979780278698016) (lf 79174032212100)) (node (lf 100617059360931) (lf 1144050653250650136) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448523) (lf 954868679890862144) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 5534653800828964536328) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 105562176487464) (lf 891820490707484740) (lf 10805715085)) (node (lf 4228243495) (lf 8486511165991677591580) (lf 4228243495) (lf 4228243495)) (node (lf 5839069209) (lf 15435874390) (lf 5839069209) (lf 5839069209)) (node (lf 1040507) (lf 6494019600652427411464) (lf 1040507) (lf 1040507))) (node (node (lf 1677893641) (lf 15033491552) (lf 1677893641) (lf 1677893641)) (node (lf 16644513974) (lf 1117015860944044072) (lf 16644513974) (lf 16644513974)) (node (lf 140202833862875) (lf 1053968763756265558) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 7305649320498383061004) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3260753) (lf 6493992586751244533782) (lf 1204363)) (node (lf 123705863938193) (lf 954873077803057176) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035937878814244998) (lf 125356540198966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040037) (lf 1103503965234642976) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 882806693040783396) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 8412490002516081475612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085573321) (lf 13422477384) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906513073) (lf 828743704423596040) (lf 15906513073) (lf 15906513073))) (node (node (lf 10403094675) (lf 900814488306286603) (lf 8781560015069509140550) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 94563771711528) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900407449786056728) (lf 128658162139236) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 14093884496544902529118) (lf 936823494652968968) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286173) (lf 123154362794070) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8412580083304722071596) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 9371999951612480929882) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 8191246158425383026700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 8781541974282720559126) (lf 4630683653)) (node (lf 12013838499) (lf 116554004594712) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1035927976699150390) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 1103489671985922086) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 100059182202891) (lf 8781650068370359042084) (lf 253963)) (node (lf 59926672416805) (lf 109961632350236) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1008916274136924232) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 5903651732698609958920) (lf 2023651) (lf 2023651))) (node (node (lf 5704491029) (lf 900825487650652224) (lf 5704491029) (lf 5704491029)) (node (lf 1466531) (lf 1116998268757737512) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 8486484175180238897236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 1117019160754192486) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557105825) (lf 136350985551916) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 9372063010803357253738) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 7231817312605183361044) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3424615) (lf 6493992592248802672672) (lf 319495)) (node (lf 6778298373) (lf 1026940568519524376) (lf 6778298373) (lf 6778298373)) (node (lf 981897982089117834) (lf 9150639002936354357302) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676909) (lf 16443179070) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 128651921014808) (lf 8191246172719034187814) (lf 1433759)) (node (lf 103915460010125) (lf 8412670146501176623132) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 9371972920119112007752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 828752500516749320) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 981894675969933319) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 981901273039798312) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 9372062998708729348180) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1144000075715018776) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8265123224305089069100) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750348836) (lf 1103496267042521096) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162431) (lf 7231862348601457147924) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7674728321559367811092) (lf 548883)) (node (lf 53328528777241) (lf 1008906378532012056) (lf 53328528777241) (lf 53328528777241)) (node (lf 1026937276696404100) (lf 9371810780636921724982) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577781927) (lf 1103503964429336596) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576454) (lf 3408249) (lf 7453232293481722200100) (lf 109960827576454)) (node (lf 1035927981061849222) (lf 10469310492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 981890277923536960) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 6124949611188743929864) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456905) (lf 116557292929064) (lf 936857586492899398) (lf 11879456905)) (node (lf 11879702695) (lf 8634103132980131954716) (lf 11879702695) (lf 11879702695)) (node (lf 6510256153) (lf 123159932829786) (lf 6510256153) (lf 6510256153)) (node (lf 1007709) (lf 7305703361494888349704) (lf 1007709) (lf 1007709))) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684976283) (lf 1117021358502264872) (lf 12684976283) (lf 12684976283)) (node (lf 140202699612367) (lf 1144050653250650198) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3391829) (lf 8191093041535610290198) (lf 1597587)) (node (lf 1008894837821505680) (lf 1053952271081603096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453701) (lf 139650191573046) (lf 44535120453701) (lf 44535120453701)) (node (lf 136354878750920) (lf 134702523777060) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95117487743109) (lf 3408255) (lf 1071957877390688292) (lf 95117487743109)) (node (lf 129204361732267) (lf 100066027552796) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399313) (lf 126457259802696) (lf 14027399313) (lf 14027399313)) (node (lf 974947) (lf 8191020976244990836744) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1026915282100977708) (lf 8781650092559614853200) (lf 12013723795)) (node (lf 12953460911) (lf 1053936877918584872) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 8191237149027105013768) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888187405) (lf 126452897726550) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 900814489246040108) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 9371972933313251541088) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 8781650055176219508748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 7231844337501482516506) (lf 11074084997)) (node (lf 15235080355) (lf 1035944469373550616) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 8265123229802647207990) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458493610) (lf 1103496269055787046) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 1105944) (lf 7453277330577507614758) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 9150485866255372320796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6241820741) (lf 1144024264971305032) (lf 6241820741) (lf 6241820741)) (node (lf 1859763) (lf 7305604282303086018568) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 981890277923356683) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939732) (lf 1053952271081603112) (lf 20669939732) (lf 20669939732)) (node (lf 999920078253867162) (lf 8412724220483030745172) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115489988768) (lf 8412670155297269645356) (lf 106115489988768) (lf 106115489988768)) (node (lf 15772475619) (lf 1103464381204840456) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 6051252713483388846100) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3441003) (lf 7453223284083444187168) (lf 1368199)) (node (lf 125355869642914) (lf 1026943867054456856) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478159274122) (lf 8043681241621995257920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 134705074077790) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 139646432641035) (lf 1071957877793341482) (lf 1187857)) (node (lf 8707655931444491223180) (lf 9371900838335818137628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839052823) (lf 9372062992111659581512) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 7453223270889304653832) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871553228934) (lf 1026930675263766600) (lf 86871553228934) (lf 86871553228934)) (node (lf 100617327796375) (lf 1144030862041055272) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329564) (lf 1053962166686400598) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 116553870016536) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 15906676901) (lf 1103472078054785036) (lf 15906676901) (lf 15906676901)) (node (lf 3326271) (lf 8191093040436098662420) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 693636810148102166) (lf 1138821)) (node (lf 53330676293657) (lf 12885426200) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687899719) (lf 8265042165009354391606) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 3539321) (lf 7453250307880231714852) (lf 221195)) (node (lf 22542605918217) (lf 1053928081825529884) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 8412697187890150195264) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 7305541231908302716936) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 123154362794024) (lf 936856480001851454) (lf 14027202705)) (node (lf 16040452263) (lf 9150638988642703196188) (lf 16040452263) (lf 16040452263)) (node (lf 8120967241) (lf 136354072559706) (lf 8120967241) (lf 8120967241)) (node (lf 2007261) (lf 101164197068808) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 16643981323) (lf 120407194837147) (lf 120407194837147)) (node (lf 12617859226) (lf 819749695953223724) (lf 12617859226) (lf 12617859226)) (node (lf 1144037465621479582) (lf 9150593986731289870426) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3490077) (lf 765688906628022284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3408215) (lf 7305658333195195957270) (lf 872488965)) (node (lf 1008911880453062800) (lf 704536) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453641) (lf 8412670160794827784246) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 3539327) (lf 7305793448880598712356) (lf 702640716170477700)) (node (lf 15772016811) (lf 8633895967397272535068) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 954873077937373256) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 100061329932328) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357895706) (lf 1008922871206690900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271902) (lf 8781541966586139164680) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10478164982626875817996) (lf 139646433148939) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11732696719070564040734) (lf 9371846803936382615596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976714698912) (lf 9372063005305799114848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195179) (lf 6493929535256949604372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 1351717) (lf 119852807929880) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 9371927874227233570870) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742821) (lf 134702523826218) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 9060401176) (lf 891813892429758502) (lf 1433745)) (node (lf 97318390292621) (lf 119857237147676) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 9150566955237920948296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007269) (lf 828750301493461000) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 1116998269764829248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680295) (lf 704552) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 8486529211176512684116) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 954848888546885656) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 9371900847131911159852) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1103473177297993736) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 7305631310497920057364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 828753601639006240) (lf 40133852209157)) (node (lf 125355869642884) (lf 1144037459110920216) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 12885606464) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 1103496271069052996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 954848891969896476) (lf 891809487940730928) (lf 5435957261)) (node (lf 1433647) (lf 1035913683047989276) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 125358553464916) (lf 6510272597) (lf 6510272597)) (node (lf 17114783975) (lf 6494001586253917896712) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768341) (lf 1117002668079775816) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107986675685277846) (lf 126450683002920) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825498701911) (lf 1035951066443415638) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 828750301761896460) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 136347495235608) (lf 4228112407) (lf 4228112407)) (node (lf 11953940559313576148996) (lf 8634085127377715462188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65428391780423) (lf 1103489670241091596) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473729) (lf 7231871355800711905300) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e06b91df0edd1dce3b980d6a57300b407a47738ee61d6c04452b78c3210c23bcc77901ad4ad639683bea56701ac0c2816ea56318fc23352af8b5a457a956c75b10591d1e0358746a5571dbc06b52a98c4609da13fc27f0511223e454888f0d894a9e0308156a54b01ac14f804301094a8e19d83d68fab1d6c3ea52a18b4e12ea94fc18502020a8418187b6a4670f0c19852238b5a12aa902c72d0d051ede035922310b21edc1438015000e4812911c06b0ebe1e2c919428ba4460a2a94ec72d07791fce44287f2a5371e1c3c9520d8036035c90687428f8721643e15299825a4a5a0bcc07502f14a5e03a820f02ed4a4603a812d2521202e449880aa52b093417c529380ea4a46103817690371fe440d5241a482035a947c05d05c64a3612682748ee31dc406b528b87a20e4a8afc0d70956457c3b7528982220d02943c707071d4a0e03580f925054a163838392a50702bc04392818eb61d9a93fc12b02d949f62af84c30af614f293dc57b1b6d47c603b91f0855f02841575279a4c20a943dd889ca4ef0c9c1e452758c4609ea939c07300aa47aa938c8330ff21db2215c07909220f9c215526f91321ff2936c89724c149ae18b8292a4d31c24933c71b112e22a445352658fc21eee44587baa4c701d40968178a3e30c5c8f852618dca1c2292fc8b7109722a4425525d8dd61c2244cc89b1131496e3bb80d6a4b312cc2e14837915220da399c6ef0afe1cca8e9c5c7229122ce45a88b323a51df63be88a30eb1495e24a80f4a4ab12842d04ab1821a2ac23dfc0d7241a1efa3dec8a10f79494e039811908ba025a928c2490c020a323d9c8930f65493e3d3875b91261d6a0bdc07502f5491e03782a1248d493603680d7244a05ca925c0ab08e548be1aa91e1a3c21c22060c0a501811d963b2922f0659492602a8090a48f0104042524591461d928fad1f50659452e362871b229622323aac7550e65490e45187bea447488c3d9523980de48e2920c76f11421d8a90dc0fd059a0cb2558c0a500a602f23d7cab104da2c523a7c05300aa07aa3a5c81b01ae1d3c3bc47418f5e1edc3a0874b0eae206490d48158ee6035a3a3c0d70ede1dcc3a087470eae205490dd21b011148fe1ef80d7084a1dcc91ec893102948ee3db8859103148e61248288a46f0f9427d8428a46b04ac9105233810a00140b6523180ae459a917c8a30fa548b602a808ea45702ac914c48f01e9489e91280d6a443488406b478791261e1a912c7872447224c3b952218eea46240b6521f81ae1ddc90ec32f0fb31d2c3ec521b801210923c1c8a10f05486603680430202061490bc08523e7035c8f987568f2b22143ca521584d635f2909c0a5017d480690087aea42307e40b6520f91421eba3c8c8a30f2120464508810a41b228c3b8520b8f46088a904c0dd0681481e086808e8f6b04b40ba47898f1222143da520582da0214901c783240322843ab51ff8f4a47f6451877ca2f302ac8bc51fb8e961eda8fcc8b710eb22a443a427f8f6e035c3a5877684ef09dc011827ea3ef092414351f581ae1f448f9c8a10edd47c61258292812b01cc04a51ef80f20f9c21751ed804a00e413a515580b245523aac8b30eaa2296452871aa3d7045404751e9893a16928f3c49d0b751fb634787388ea71d4c3f651e584aa095c36d51d38dca474a8f1c35723c3225c3eec8a90fb91d4644c87510ffa0f128efc7411052129a8eec6fd0dba0e1c38651dba2fa00ea8ecc24d00ba09e28ebc6f10e651f9e45a87e6a3ab199439451d38e1e1cca3efc7df078e1d443fe51d1916622d43ed51cf86ae45fe38d917f0fbd224644886c49073226c41c4849909222d43cc51cd8df21ce28e5c7230b85472645a8848a38f046c1a051c58462170a8e1c7510fd60da28e0c6c5109a226c44851bf873a0e7c1a782c2a37b46c436d51bb8f3a46e644d87dea36f0f5c8dac33f066e03d28d9c6a10e5146c601a80370bc146be12d831d058546b61d68728a3570c6c16151a98de20ec41b351a7804200dc20751a580c6105a127c24f049a0e828d1c49d22e146860398117011d467e393857107a608e28cec13102ad45761f7915ca33702ac24b83ef08ed46660968156a32f055c01a827aa32b0e9c1d0519381ba03842ce47ef860a0cbc1dd87d111421fba8c8c3ab0e51463e07080f1046d463603c842a812301cc08a8090a317205c8c4c8850f11461e21686158c16185436d518581ce03b401d51838bde460638d886722ff226c455517d849e094436d517b80f2125c2155179893211da8bbc6f90b3545d609984d0a2e7124c8b84fc79f8e13dc80e5171841216728b7c47b095145b608a8207046d45ae08a916980e6023a11fc12d02b108e611f80dd0471459e039845d0125459636e86f90e19458e039811701254586039845b0125457e4508828a2bb02ac24b846ea2b716e439451598b661ca28abc209046e16d4394515381560fa48a9459f892201e422583e70859166e2cf80f10b354556039811908b202428a9c48f08dd454624884530855453e38d83c5114e22a43fd514d8e3621248a5c8b51149452638485e9228f225c432c8a910c9451616a871b0f9a222c45644b58abe14f2257c4af096a03d28a1c8b51165450609e81aca27f1324265803aa27b1ae41aa513b84a60c6c14d51398abe1c4c2bd84c30a75) (q (ReplayFast.packedGroup 6 0x4dae8c48748a6d3043c11a5367892212ea178c6ab0e51077e0ef872885df0bc4177872883c3044c0f09212a6cb18bc13b536387ce46329b0c03908214d7e43087790eae206c044800908454d7636e8728a6b713ec0b9520b90c2482a9acc4db02a14d5e3c08748a6ab0f9c2195353805609d29a8c5fd08654d3e02e9212a69b1d6c044534b893e0f9c21652b18206112495853498d8a1f6a9a3c05722d14d161ef8424a687014c90942f78cd20bd2179c2f70e4a0bca9a0c05d021e0bbc99fc1db01794cf608780c0a67700d413e533987820e2a99bc05d266b044c90953338bf209da978c11301814bbe1f38412a5b319a417c52cd823a08da962c71b10060f1a960c1db03ba1ca295ec3ed07d61b6a959c1fd10c1480e0429203242102fe02e80bea563120425352ab80aa45a294fc11d09754a0e0968176a4a31d6492280b0a48304b4953523b80b6075405f4383806e05da1bdc37b0da60e0a91bd23b084948162469204a4670274920427f80de09fa145c06f05151d563878754a30f01e48c3474b89061d2a3a0c0710e8148660f99218a45b0414966522388fe488a8ebc3052465467e05192b0a32f028c96c48b5861e4b12458c07124a122be2429236915b027494148ab8aea467a454c061232d1dd60398774914701e497848a180f24bba44dc1f32565224e0f9929e912311f495e488d813a4b02445c06104e9222638791d6811301ac044408580d60212045c06b0115021e0358086811b01ac04646498e221922322c7110c89191e38886468c871c4432146418e2219022a1c7130a8514fe389853e8a771c4c29d4195813e0652143c06f050d02ce04e80b2816b027405a42b181420ac20cbc09f032d066604f8198884b01c421240af813a02ba232c0a308c9108e0388422885301c4214442780e2109a146c06f05190a26037828882e701b40b9416f80da05ba0b8c06d02e105b6036816c88c7028c23140b1813a02c2159c0a10565119e05184668e5f1c3c39745418e26150229ec7130a7912d638984b48e631c3c398488780ea48b2442c89b112121be44d886e8fd7226c3f548679136219a43fc8a911191f2645487c88f3722a43cd474591261d12421c89310851dfe449877e90c32284955481d914221fa402c8a11039200e40288028fcb20143f247cf900a1f3a3d0c8050f41217e430885e90a32184428483b90c220ea3cfc8610f3d21e6445887890e3222c4384869911621a2362c8b50d8921ce45a88728ff31fe4444485b8ff2216a423c7f9108d20ce3fc8832901f1fe4407485990b2221a262c8850989215e4428856908b221442247a9910a1ea23a1c8a30e85202645188088f5b228c3d6471b91621c6a453c8af0e352236453871a906b22b438d474d91561c6a362c88d0d89131641a84c480371d3400d47498e92006a3a2c74500351d0e3a1801aa66307ec18583b8a3ef01bc8fb5211825601b4908532b83e24caa95bc491256d49ae03b926aa4fb1c4c93e47338e1e1cca8d7c0a9235d46ae05491aaa33b01848ce515180f24542237c0ab08dd031605280c4852701dc1494471815611c223ac0ab08e90a6e03b829a852f01dc14b429580ee0a5214cc07705310b0e05482c289d71b84275442d80f210b20bec07502f9025e0398096817b029405e40c3814a030a0bbc07502ed17ee36f85fa89e31b8427844ed8dc213b2274c6e109d113be37084ee812701cc049470d8dba1c328a0c0a7228106b605381ac885f01e4217443180f210c28bdc3ef22f54cbe02b9162a4630464918513b80ee44ea8f5c07523d54cb60c882228f6b01d43da532b813e049c0d88194a653177401d53278fc21f3644587cca64b0a8491952478206491a991c3ab05e90796103817a82eb01d4103817483c7079439381e2a6430c1408383c306554bae03a820725d54c7e14e832ca3d7014c8f5527f83f601bc1b1927ea2e716dc8b9531d87860cba05fc0a5021e02fa98dc82909514c6602d8156886701e421953178412169298ac7870fe14c4e10485a2a6231a2439e47f590b21fd2987c72707a5209e3fc8826a61b1d8c3c7c8a10f1d4c2e04e80fd059a01240575309814e0834976530784d64522982c077040e0dc40ba530384964c0618f92e580ee4b9297fc20701e94bf601c8414a5f7037407085a48f7f1efc15952f9863a1a7a97ac07325e94bde07785a4a5eb015c04945358a7214d48a547758c56024a06bc77501ad481e0298073240d4bce02b916aa343015c8d052f188aa024a977c11f092203d2976c11f092603d2047c02b0046023a920d24101654bae0ba802123d5026602c80988f0322143c052e9858a0cb2973c3c304414b963098294a5c7028492652e190221d5a3a5c06b01461d2c95d52df900a200c1e452dd8f22204a239c0ab08e54ade03b8451256d4b6e447886ca5b30f94958428b8516035a8fbc30923ed4b5e41484aa903f228c40f52d581520c5407a476f80d6035c3b788a10eae0224003827ea5a70cf407a52d1823608da912c0d7244a05ba23bc0ab08ed4b3e03b831701e94b3622284a4a597493c11252c583f6027c96252c9892616923dbc3630f6d4b1e25085a4a58b04ac1b1924ca5871bdc8a54473891e11ca95cd2b908ed4b0601f80b28eef035c3bb92bf90b2221c34152bb88f601ac1f292baa57b01ac95dc43f0849) (ReplayFast.packedGroup 6 0x54a6121952786220a22a92c57509d1548e252934da69a20b2a90c0532a09547e012802d006600e489f84ec904311ec23183fd10162082a8ed1850859546e24f842caa331864a4d551781e2038411e551587d211baa89c7010e712096232867f10b22092a88c53703314ad610183132569543e0fc812b02e554361fb86daaa1715448ae550986120a32a83c13902f954160868092aa070ac43e287f90cfd52f6a5e867e8c97126c32583f708e1540641a88790c8153fe0bb8384a9fb0e94a2a4aefa9fa279c0a58aeea9fb05140a78a54a9f700b400e9259082153e6460814f11b123fe0a2814b11fd53de7f884f71f7553d603b8295006203d2a79c89710ca179aa78c53d109321240df54ef8d424732a76c3a50e5153ae34786ff0e6d53a602a8094a9cf13ac27884c9082153962e485e6a9c715cc2df54e18e021ceaa6fc5d1056e1952a6ec55f0afa14eaa6dc3b1078d536602f80c4a9af4344870863f21cd53563a691b906a9534e2bc85b08fdb1bfc3f64f9d859a3e72a68d14d24f9533e44b8708a99b05740f554cb8b3a1cf27e6cfdb1f9a06cc7a954c9814a007c054803104f60beaa63c5e9298b21a43f054af87560294054833b295d530e1a2814506ad53061a28356a96f0eb405280a7296d52fe0a081eaa97b216492d54bb9fae06cc7a554b98ad608daa5bc573046207a2a5ac0ab014e15b4a59483d8fca20f29e0c0a5005e007c05393c103c552ce263855aa963007c01882748c13182436d54af8cda0be2a56c83510d2179aa55c8790c8552a617d94a7803e00c413d540da81a190a8e1d1c311714a0601f8087250222327bcc1b703623de2a52c72707b5528e34486b2a9430c6c1298294a93f0c5ca4d425984b2096c36d549d81420c0492d549b84960a52a4cd2f1075e484aa4bc11b07a20d02a4ac0a3090a2182a49c0fd020e3a4aa48c5ab0b5e3d02a47c103020a42a2a46c18902e1522e3768730a913046ca43c20901e9403680784452019521624f8430a907199432948b391662252a40c5c92291451e8a38708a8ff17242f653e1a7c2108aa3ec1891e89497e92f853ca8f711bc32d547987121c32a3bc11d021e3d72a3ac03f016151ce030815c832b07e40958194a6b3013c9ac54718c7e1a023bec44709b61df4043546f824a04ac7a3477d8efa0542a36c66d018151ae2da81dd047548960369224a8d307e40ca929b02dd519e03294658bf209eaa31c065007551862ec945f8e061b6aa2ec301048a0b1c158545b841604d40be544b892e512a913c1f3244e05c2a2cc64328af0aac1cd545586920e6aa29c28521b551462e385e8a89f15c439441618ae213a20adc1610042056aa26c4c709d1512e1f7842ca89319ac39454478dba105e1d7866d0e5110362068025082d51161a287e506a9510e2b684c709d5510632f9400a87f1b042f345438b06150aa1ec4c709dd191645288730c8950ee20384f0a87315e43974369868a0ec41b45437906a21e432347c790e61f1aa1ac84d2867226438454318d860d5aa17c2bd232950b62e88652a8571b34394542984620f52a13c56f284150963cf88a6a8470fe42745421834a155aa0fc57d0a7d5076404882aa7ff159c9ff541b898e1552969c33525a5506610885bca82f0e9c39453f98ac24fe2a0ac6930d2203d411484b90b7d504e34980f4a82349bc1e34229845e08a407a540f829e0702a06c8791069502e15e8654a8130af41cd540786761acaa02c6890e71500e12682c2a803028c05093faa7ff027c04e821d037d4ff624984b901e94fee2e48646a7f313042a053f780de206491e91fb102a004414453f5814a043c07a52db804209d2834d2db0c09412602f9212a043018413d501fa03e07e4824501fa042407c1009068a04307fc0fd820320414e6e08e939aa09307f40fd9048a7e710949708088a31701b427d88af231605ca9f8c1b7015d4fbe18283c307714fb636f827aa7d7175c32953e9860a0f0c9f3d25b0fea0ee29eac0fd27a94f962b981eca7c7011421d842527c34b8404353df8882111c88053dd8ad606b49edc0212425153e2a79140a71302bc9c48222a7b3045c8b0c05922c14f5e0ff836302d94f5602580b2a7a7017c06046a38d461ca2994c5df26514f4624985a28c3b00dc09881330866186e30d861d0db54f3e39585a4a79b15d439453cb87e60fc436d47bf81420c2c3df527f86c649fc3c48286a793077490953c7879e1ca29e2c49108594f0e22e8096a78305742ba81e885db0bb406053bfa2d6081c0108176a54b1a4439b520184864a949008286a77b4c9c16a53bb88fe21828bfd17f06b14ee62db823ca76f00d40ab53b587961ca29d9c35d02f54ec601f844527414ebe22480870ec220cc25553ad8d5a1ca29d5c20f02f94e0e3329382a75319943448656a74f157c3a652ff80ea4bfa9d2c45301254e8e0778234a743494404346af8d5e1ca29cfc5c70bd94e7607984baa73716dc11d539980b6484a9c9c11100ba4e4a9cbc2eb05e14e561d7866d05f54e4e17480c0a72316bc252538f87be108a9c6c68b01e94e2e0589389a48a1e929c3c49d08654e1624e8430a707174432c53818efe1d9a9bfc6650cb14df61f3937b893a46329bcc78f032d459e08c9166a6ef11448c65375892246329b9c5af04454dc6226918ca6df1844219536d82de))) (q (ReplayFast.packedGroup 6 0x1cc75a8eb2911709c42bc807300563a8477385bb1116075c48f892309e610f44d785ab1dc9247e220807921b2407414f891b0a0e247a773c579086a03b406d81d70b7a12ea766c601136d3ade2208449222d3a8621a8079275a104cad886b108823a0c2228e7a924715e403c807500e63b8ca488ec709ea26ba138c2710882248a74ec029003a0ebc0ab45ef8cc609b41ad94c50bdd248e75b827100f201d4015892321b2111c2249125209a565c0c4958f21893a16184923891170b9c4454df1853e4802491c271088e272c75b89230b6e16cc0158df11d0a565ca7d89450c5e24a4a9e891a9d0b16dc03c807700ea422482590e911260d8c88e4df18d4a1ac403c807700ea00ac9ef90d5208a42148839597031204040f98311214a0a7c3db90fe928b0c841509570924710d403c8e85088e112489391311be21eb62de81d705e109c64e58eb7086a01e4039827112463cec22187ad1e65248e0398435087a10e43d68f34916722cc93047ad9be2170c7c181d7805200740eb8156883b3c8c21e8f2484e33adc4e5894500f201d403985b704e23c8c76195a51dbd09c64e58eb7128a563421a85b300f201cc138841d2b6256ac74f84391d39107603c807700e600b400e802b08261044ad58e9f1d2e1ac435295970c463a6c75089231d2909c621a85b700f201dc03a807300d200b400e802b013a09c47828ebf1db610e435886a509ee061c0f980fb1e063bfc78684112b2e0c1c245862f1dd2489c166835d2672487a138c4350b6e01e4039802d003a00ac79c84110bc6107477180fb2b2e1ac477a8f170486012414e82cd060609c419687ad0fa5107621a801d005a10442db802b2b2e1ac435286231d9a13dc4db809d00e601a420e86011dce3c7477e81f301f60c0c14e82cd23e93ce62db807900e61ac4352949327123ccc3008f38a71301e4039843927123c5aa49c5b700f201cc35886a529263c5421c8f16a92702b404e807900ea01cc034830329264e247998ec51dc23ce427b818703e6122c912959f002e10a29c4c073015a524c03c8075005610e40258ec71dc6061c0f995b327120b14166888b1de956ce074807900e600a400e81af0366057c76b854f02c156ae06d801d2b5556c603c80731bd610e46f44741853a1d02798d1e12981104e016801d0dc21b7c2094945886a01e40398f271e7a10e479b89451be300b400e84e7081d251603980791e7a10f47a08f3100ee3c2c6f880e901b616f446f85251376251411a81d705e14c6e430931aab5f00a400e86e102b956b60d295a986920e72845d089087e422aad3c02d003a103aad0c6b906ad272eac69561139614344d750d980f201dc86c90eca03b11248624eb79d6e01e40398eb3203a406e224901aa03b01cc03c8eb71d66384c80e80751f8a036c00e95a90b6616dc0c488df0a022364a2195a72b4256aea4c82f0ab4301e47e88fdf03c656847ac55a9ab1a3adc03980791d6601dc80086b1200e0a8448f4eb788823adaad3c0e9005206b41d482f0ab4306cc4604eb780e63adc21a88e500e601d475195a11d4e56960c395a389ee237aad0c5b71d6b10f475a559f902e48f48c48815001e05baac6c5a72b1956763f087bb054d566e2e4865f0bd1566618787b6ab2f17e481055958fba0d6aaa2c43b22214e062fc9544a0b306dc9c04f83805a0074a2484109eeb3dd482c81b51f053dd60db81b11ee9564e14f8912a8931b7ca2455918dca1cbaac7c29f11895636ab0851f0a0e26eaac3c0ed005a561a767c3e508c53a963ee83549d273a447538e8d03663a92748ce911d2606d47674e91836e06c4748558b84da198c2f75589805a00742fa8410a70302c49c08150ab0f19942385585aafe3c8aac1c019000e4fcaaa9c3a92aa55606022808707fe20243ac49ab87560cec1ed49179356245aabfc43f088a443aabec27b2af719bc39455798d4e4732abbc07700ea06240c89024aaeb13dc81553e387be4f8aab9c26b12b555c603c807700e63c14ab7d0950546435286cc07900ee01cc21e84491e09426603b80731e12426415190d892eb55bc4ba8501135d55be27f851312d955b69a48354aad753141aa55698faa0cb2ab3cea903063af2ab2c2a1031e3fa2ab1cec103063ab2ab0c63511c9557e03b807500e6557c75f818f1f79557e03b80730312060c755555d80ee01d40398ee9031240aa472c8e52aba26bc290896caabb142c287897491cb2394469850711bd26ae4d5828512813b3603c807500e63b1c75e8ecd1d82248e300829d124523ae40483fc919b231447588cc9e6301e403a80731d9613dc79e4945870e3cc44a2555b936e2514142891aaab3061c7614fdb9fb606140c58fc09fb73f6c0c09028aaaf0a343c481729e6301d40398ecb06c63cc2aaac3b111120f1445fc803117d554e2b781a503cd23ae14288eaaaa30b6c1a054f9874a0f5a47fc8ff29f124de133826b126d553e2b78728aa9b0d241c2554b85420a7c8505549922224f41428978aa8f0a8487d5545803a00ac13d55438c5e09eaaa0c0ed01b612eaa9fc54b08dd54f62868509122212cc48f553ba2d2008c14955398eba205c21f84230012021a9f7c1f527dd1d06181827e85131d0414455378daa1b6412e5535858654ce1a49531874e0e72a97c20b02ed54b61ef8439084554ae57e85091619) (q (ReplayFast.packedGroup 6 0x38baab8c7110cbe1724a1b46458e221912a78c56329e155be0829522904b121c41247bf83f61efa842c105210954e60829538a65b045404b482187c2208293fc1012659462e100918a877f0c2c1df4f83861e49fa30ec49f0c391d2e082874a9e2308147c149758cd23c42024c04912e93ace0378eb2aa2307f4a88546d822651b2aa0c0ff016151ae104946aa8d304aca3453dd8ae64f729f8c04727e1150e2618542a83f157ca0f53b181fe4ec2157c30b055d488e0849222a3af041c8eb519f890e467a8cbc483232d22c618688b0915f01c445748ad807e22b29d6c56d275948e612a9238a08b0194822500788f6401a54ec20d153954f61068f0c9d93044476448d9808e2362a6fc66929bd51fe32f947eaa5f04d4a97552787622222a4cc11329314e6e104939a85db044c17653c9821e4f22a84c1171145223607c888caa0b0e941ce542d8cce50b2770c60d1dc1153e106854e83c3016c0f051af8c9a46baa7dd0a729ce0302a79c3e909dd5086925847107ea5082a73c023004a538e16180f308e10a263008288a9731c943919493834a52462ab86d90741429e06f80e1058600e42384f1989420c7407a4ef79e323bdc15090a69e330a7414f8f18a83b1b4c1cd540184da0b5a9efc14106b54f5e11894e2a75b069480d538984960a4a9c0c66b132a19b432e809d014224c4332826d13320b5c3e39400a6a70d241be490b84d6242a9a1c8670bd14d06134866328a14cfe18b8298a6730a9ca2888650f714c8601a802104f5491e087933ea4730db414b521f84960a5a900c6d90701478e1e88f38a357044c0615107858e4c82144d583051143fe1249508a1b301840af49db8ac215a456f48f593be276c28c89ec91c315c427548dd91ea237428188e09b9b1bcc37486ef1b99435686a856114814356528856313bd3f6e7ed8ec31fb6061c76f508987f62d42842c44927214166029845d2a094136121830f050d412e0869342847f015411f504585b640762fc824d04f1406e26385568bb7176c01d500787c2118a7e2c6112a353b1e12991aa955f55bc1508ec6953b12642a885a095232a44133826b155d2a46548826d15393e0e0e494b903593ce608d8235047a0d0420bc573082d0dde055807506f20ddc8f286db07ee00ea78ecf1d1926140c6534f1d89fe142464a4f11857a0bd2770c6cf0d921b548f28ecb862e0a52764c2df1d8b017c05e4e8f8886012c07f847d07be3a3ca968813247a202441683fd0a2e1292747c443009603fc282850b07fa50742524dd78a0a142c2888d5a9397025c04a80e1123700948c648c98dce171ca79870891830d148a544138b8e1c2444b8865111e1c542f342e58c02549a0ebc1d705ca3b84220807500e610d403b8ebf087a10e47648ec52b12104c3588e8f1d82272c4608ecb09e64e0475e829d1235230603a80731bae16dc8ac8ebb270206340db8ebd11820b341d788c88e83090c3a049238446248c3d54f0d8aa206b277ec1f3020e4892750c2750bf5104e2098ea09dcf134436d4ee183ae0b940c195a29daf1b4436c83849d43562407680db003a12eca4c8ea10e51251610084fb02dd0b9676b894505c93b3674f9152928b3b3421a802d003a10442fc894512253b5e17281d71d9a01e49ef807900ee01d40c78447209643a409292470eae1e0c03c8075209601dc87493d722393b36358843500f200b400e90d91d9a10442fc959320393b362248447224925164a280792ae23b1e14f90a4911700749a942e583ae0b9444548d9836e2362759c0a104921d0a46cc0fb0161222e039807900ea3b1c0c188de85cb075c039807900ea3b1c0a08435005a00744e588d91e76060c28084431e663a842e18eb31e5a0b9476b888b1d3f510c20742e580e601e403a8ec7024a01dc78293d70f0a47f47669243061e036c00e8ee11d3e4d0405e82e51dea0b147888243055d3b8602381b502a13b36039807900ea3b1c09281af03b605440238e9e9d6b1dfc3c94eb39d4201e40398deb0282007439495a70bea539a750c02d003a15c42074e1f808e03ec82c48d983ae01cc03c80751d8e272c70f8ee302fe0504039807900ea3b1c21a801d09ea14342808f3d11e623642d9862f29cd387e039807900ea3b1c2db84f51e7926be7708ee5086e3b8a449c363112525d616680b2924720cc254491f84860a1a472c1c72425222e07480290f5b0ea40d642718fca0d6a0ecc1d91e46111c88741d9888210e479041d783ae10d4016801d03b215cc2b8840f005200740af807900e609c47598447202909c622084391d61076675081d704e2247c3d681d91116248c21a807900ea25d42238449224a413427384f51349222e3d6843500e625d4220843d09e610e44d284e71e69076607480db03b208da3d6c029003a15cc2b8815883af09c40eb8579086a16ec47241d7935e11041388ea10af201e403b81d7200239443d641d784e23a842bc807900ea075c70f87ad1f89075e138888b135e3a842bc843500f23ad480393df03ae3e0a75ac9af05423ad41384eb9a3c61c2275ac4f5123526be4d78ea1886a55024d7c271135e15e40eb95af05e1075e0eb85bc935f09c421a807900ea01cc7598ea309f610e4758807300ee3aac03c8eb3005a007435284111d72188c766488b91161ac448fc079123e110480d491f80f2) (ReplayFast.packedGroup 6 0x57c6e88e0f2bda053c1d28d371a5e4d742a58e0b1c272f3469c8c3304da1c3c1a2917e9c1f0aac2308711029e55c4a7195bc9ba31184ad595ed029e53ec76396331ba215acafc4e0b874a56a26e8c3c129da1b2c6e88e131c16385c6fa85570e3601c4244809d03261e843f281bd1c1e53040fb80fb061e4f9aaf6cd2f0cc62f32ad5c2ab2ae2146428e85152c0e15ac2dd84b31469538e3308bc88c8b21f48c2825b1d8e0aacb1984612c6a56aca718d372c9255c4a1b8645163217142e586710ade0694b178dc0a99b0ea40d294cca9c756ac43e918504b60aaca7196632bd9538e2b781a529c5598e230965985565956ab88ae2ac5f18843688556ab5721f4b179635230a096cad58d36ac6b429cb1a847100720fd41618315063a1acc31a84bb0ad64d741cb8556ac6b03ccb18c3412b8956ae0d782ab08c258d4b18856b2b5558c60d790a705561184b23935d072e155cb1883f508e203c4b11c48f2c45591eab88d30ac6b169c155963188c255c4b1a562f88c221f4155918504b614540d796310ad658bab18c5190a060aac23096312ae256ac2dd84b319a156aeb2695aaa9c711842ab83f52c5e5066a0c8470a30b00d401b94e284b7539c12d80391d430fdc1f48ea084b711c48c2825b049a57262fd8631081d404e0eb893c90fb21f42ae83a72b92404aaf4d5e915b6159c67e55e98aca15a45705013a02621f4af4965515b60e9c2b3965919f957a6809887d08c20aac1d3855d26ba59546818d0515b6159c67e8d072c8e1b7c67f95e927f559561d3855d26ba15a4b20d64115d121f61d3887d2caa4d74b30c54b073d59561d3887d283a595468196551a0a597cb2386df0e22341c67f865f2b61597e67e965d8a1233e2b2dd4c506b1506624785ba9e3b50641e34c999e3a3262b2ac3a710fa5954b2cd6470d9a0e6ab2ad6551a52595e2818d0aacab1454b29c4ff1a251f7e1d887deaca30e9c1cd564d8cbe348ab24c65f1a6157ee32f8ae2ab9f3214643958d8ce6540296fc2b9056a54d24bdc3f70bc121f64bd86df10fa505c2a595ce9fc71b9c384487d92f61b7cb23862f10fa18bc6828cfd0c62147c656487d90fa34dc4bd887d0dbe591c7eac6312bf521f64bd86df2c8e404ca0b854b05720ad41d3887d06765714ac68631097604741eb487d88c23f54190862310fa5924574487d85563f8c6458d3b1a5234d410e864925be21f27f1cfe3029e0aacb27864910ee46e4a6095350a2a30b27ead5c508e2563401b802507ee0fa4311815f0bf64be431882e3097604747ea964d15d13f560a78fd52ca234ec3398d34aca3593c3398fe38a2a34927eacfd51fc606cc7b0564f8a2a34aab26cae12c97147c56756498a2a2b82b23c56b282d571624795c4ac8b133c0d58556ac8709aca2856418a3a2772b1fd5c90e76152cb1ec6d32a0958ee2478470ac73140c6865637a862137a4bdc2ab08c225ec67f95711a0525ee15583a708c225ec9ae856b2c6a55c468884ff1a4d58d669184ff1a1925ee155846112f655c469b9631ac5e560e28185190ad616ec2598cd292f70aac05584612c6a15acb1885bd0b76047424784b312f6560ab1ac2ab2c5e362e6c58db4a8c30d24a30563387de125c23856318aae1b64a98562f8a2a140c6c095711af9404e2b781a520255076a0e873aac5b30ec1d88d54ac571b7ca0b562984d6589e38885c90cbe58968c085e8aa031c442e4865f2a01588e11a85beac43087410a8a76ac3f02ac89f84e909d60fa40a9803aac3b1b84a0b55e18ce65782a79c0ab0076055ca794a27944e2b22b0dc57f1ae558662848d8cac2700941f49612ac2f0eac9ae561590ee219ca72561389de584609781569303075c4c0497d83ae25f24a7c1d7129d25ee4bd957103ae25da4bdc1d712f5583e01b802502b9583625f8884ac170d141ac5601805a5802b04c2ab2ae1581e2818d7ca7f7197c9fd4d8b89fe362ab02c3931c6d580e37883b10e6158060768476abff214445e872ea99f1c442e586e7111e533aadfd5bf117157f6281851919a557ee28a851919cd57e628a95f78a063602afac34526925302af3c4c10e22172c376864910ee21ec44288510686579c9fc55f386fe57c6105813503591f7e3ef94c0abdf1c3cad855ed8a062c02af5cdcf1b5a1c3caf155e98dca50cea198876ab4321fc3a688972372568438455e7832654c2af2c14f06b5578e8a695d4abc3160c20f9134a01b403475755dfa3720d6aaeec7db06a9576e2be857f1a7957660a7814b13dd563e28b958eabaf565444b55d589825372a1ac4c129ba1b94a1a55d38b065552ae8c6f92549571eae392a49aff160c6bf55cf8e761b4ca9855cd879249bc38455cb804a09eaae4c73b2b8f1b1c39455c589361acaae1c41f0c0519262e586730c91570612685faa027155c3659416a0231f941ab500ba016404c3969010ab7f226493055bd8e3650dc3f286c106ad56ee1a2888510ed56e61028234ab6f081407a55b58e9a56ce8dc94c0ab6321fc93655ab8e2255c43a694371aae2c348dc86c1029e0d5a913c06d244d50de3889436ab4f1b948a44a27842e289aad2c1d711f5568e10e81bca4f30a1493c55978df21ceaac9c5130a2a13fc66a558f8a2613fc518558d8d660c74311869eab131424527423b840a08eaac1c2b5035203d2717c5a90b5e)))) (q (q (ReplayFast.packedGroup 6 0x42e63368bc09c2f385cacb90b92b0634da85cc25b1c2e5084acb93fb21722ba4a7094eb2b0e197405591850b9209b4a0a54218e465084a48c49b0e79505657294cd156d4616335918515c542e63368bcf0e22561c05594e129d619b432e8aa517962e74a0a90b90aca2f1a8c2d185282b1c8cb3794150e79429eac3866d0e4a02ac39e941d09361a4c85380f4a7f715a4388825b1c2e5384335866d0e4a1974230814f0e9a46e49fd8ea12b754fee0a7856929c258fcab882ab2839385e12d866d162e385c573866b0cda19742b48d2f029e56ac5e64e17a922096c3368b171c2e11849fd96730c522ba2b39c66b15c609b457586e50cd62b8c2e4865d22914fee3358ae30cba2b94b03887710ce4d0454b4e17a922096c33587230cba59cc70b826d029e15a438882709c2f15a43888461106a21e43228e1727f559ce335866d029e15a48bf5491ace6096c3368b172cea561c39287230e3a1974552814f0ad21c44b2284612ae2229c3a682ab0f3e46e4a488193037a59e412c94c1173959e65d58215140159ceb39825aaceb1184b3a9672acef0d24a7e86fd070e3b1c1be56758cda2f2c5e88aa50ce615a4a8056738cd619b45e442598e0602ac70594fd0aa6539c12c9461007552e62bf872e962f1c8c58b94b8ace31c8c9a1566f8352155c368873aacdb0d1437a86c4ab87172c33995c2acd7200c3e787e507920b640db835aacd353141ad5667900649dab32c5030a32333a704c11b27460d026e8c193074521f636e94ec8c831be439b425b90fa096c6e88e0f1c125384a75864117b6359c62195ed1ac209b42e394c72c5d598e1a29661acc61f841aa46419642538423096610c8233fab31c5c910d217a2320c5c91782309c3208d04acc32c84b2ad4eb19fe17245e08d01184e571e13694cd8dea452285cc6f524d1383e55f94cc9c1321f412d90b91c122b9c23094e1217253ac7078b2115c617245528ab715d2190613683450df219041aa4e0f95c6571c70786e715c9571e59087110e9a46e4b2a8aa4a17315bc1d495c72841382612d8dd129c221f485c814f0ad234bcaf681af18662f34a60826d15661f94238871b007200dc012827d02be3822ac1d5832bf142e643e825b29c2118485c96608c8319043f0566196421c440a785690e361f94b3095010ce21cdc37c94c1186959860a795baac7f53045d155bba98230ba85ccb210e22053c2b4871b0fca53045ce8ea11fab140c6264dd1874a58fa320c8790e6e19c432043958b92569a12dc87d1ba21574add8dd110fa096c7ea8d071782340c2ae963319fe09b4b308d050dba4d74a768c7d156611c401c802507ea0fdc13e855719f20e5436d86fd184e516c1d89033217a13ec85c566199fe09b42e487192b4d3f562ae8fd52b771b7c55f94ed29993f567ea856915d62b9c2ae87170e32118457185c92cc22ba436e935d29da2acc23883f507ee155c56e8395097e1bbc36d86fd0df62adcadd9606acc315a457186e51c1f15a4552826d0b921c648a44dd19c1e340c707887d08c21c446e886230c5e341c5e0866110fe20d444b88790c8a49846b44dd19c1e21f46e88bdf08c22c84388883510f21914b3094931ac618a46af566197ba18a45ec4dd19ba22f7e5ef8d65292709b4b134e0f84b63f547078ae710fa096ca498abf08e21b7c55983a52cc253b2b03caeb0c8a2b92a49c87d04b6383c7ea9607292559565718ab72c6b09b4b17c34506a9581e38895fb0e9a219c38d87e515c656f61368ea109b651faa49caa51fab15bc1d494929c1f21f470795bd157e11c43178d370dbe2acca76856b1fa956f643e8e0f2b7954361fa950cab7b053cad8cbcd2bda34bcad5cd39288b09b4387827184e21c6a707c25b10fa383c55f84710c5e188c23094452b55303e6078645180d56ae3888bcf1a7634d4a7dc66129c720d443c8644a88b188c0a7871129c6198438d88350fca21e4a60846129f61914a228c30a9f7511461b54e38dbe2acca76856b0a2a2f1aa22d4fd1565383e12d887d1c1d4d0e25985ba9c1f383c9a1814f288953365598470a88b1c44590883510f21c6c3f2846122fe191475093fb9a6218a4696517f8e222c8438d87e522fd4d0e3888b21106a21e42308bd1179e19143148bca9c1f1c44590871b0fca053ca608e0f0e4e152c1d08349173a3a846174e0f9642383c3888e16a30b140c28a8d7c9c2f1c6c3f2814f1c2e0d6c28c826d0b7612cc65a517f9a663a86136835a9c2f053c28a835b04da348a707cbd11ba31c44ad88b218cbe538a55fc039004a3a82559c0f301c258c2322c5cb0ce6190212dc87d08c20aac8c2825b0c8a2acc55f4b17a30a539ca7d94cc957f1c646818bc119fe17249fd826d268621da559c6450aba15a45598ae7075206942ab86cb0e512ace23082ab10fa53eca73918504b619142ae856915664fec43b94fb29ce46142ae94cd237215a4552826d09b20d6a559d4cd15c51916322887d230a096c68182ab08c255c467f464590fa461412d82ab08c219141d28dd11c2e383c8bf8b1f2bda2c845598b1726ba1c3c136854b1c162afc9f3d4450e3545fe70b96549c1f191470b8dd110fa461412d8e0f15cd385e2b781a529da1b2c2ab4e0f85561184707856b0ade55c428a8b0c9c1f53b43658557034a59526e8c64510fa461412d94e7035e) (q (ReplayFast.packedGroup 6 0x11d41fa83f72bc6126c8cd8629006e2c542309609156630ecb388d07230232446a7962d1a7a3304339841f224546066808cad2bc233e261dcc3b1acb460467d4c3babd630ec3888d650e9a581c8dc88672c5e0b1ca7d5609abd6578c31495d101e21b74230866d074e505cae2855d064235942b98b170556581a6b2d5eb0e2230ec63e874d229e46e41d8962f1aca09ac5bb5607aae250dc2e58d5eabd7197c67f55e38dba0d2437e86daab6346e4b17514da29a0b0a96fc66125bd501e335924b08ea123c24d9407157d53ee5eb8b2d2903197ca7d4c4184da2dca61dcc47188230ec61e92df8afa44aa936c66d280d35fe6bf926c8ea31d44384526d84b649b458a866b08c211d41fb83e9157e17eca40825f1a0a341c93088970fba212c1aa86c319f6537467e526dab62096c96f8b1524d957561358e36a4db11ccb1f926ca8671b9432f94330c89570619095c4ab632c5467f558386920e8a8a3c65f228e539296fc25b162a4b7c67f54358986351a96fccfb230249b6b13826b16b946062af8cfca25719148fc9674a24f21a49a04f37897e35e26bfc25b1afd2c9e136826b164d36761d2873d283a126c34995b108ed2c5612d8b151aff52449254c07ac120bea58ac25b162a1c8c925848f0b76301a6b0c5611a31310e8c094e4980f2c5412d865d08c2301c69c870f2b76349caf18d1c980f096c58a84752496301c314866d01e600e4161866b0e4a19742308d61188656ec93695d50e2256ecaf18d249ac319ac39295bb08c23582603c25b162a56ec32e8461180e34e46ce8d7f1a4d301e12d8b150e4a19b4925849b08ea03cc96f95bb0e3a301a6b3c5c90e2223045d04c0780720b0c1fb83f52336301ca30839b0da62c6e1498620962b096c79b8473162a359c58d958327ae2b9a58dcf3716361b7458a8d67282e15cc5734f37963618bc12d8b151636466c925847501c2123c01c802507d209ec31a80931a72347469794351e6e160c2be8d809e6f430c89591271e6e09ac21f8b56a86b0fec65c4b1b9ace2c5458d825b08e656aca1a8b1eab57147452454358ae616ea8a6c5d52b8136766d685151b3944f63f2913c9aff50d4af54b1b84b62c542308d1d1a4e34e4a1a8d36962b35fc6b3825b08c24534ad5964f08e6560c1d293d7249611d459080f3007218a41618a91162a17242f4886310e6581a58acb1b160e575458a564f88c2492c23a8b212b7603cc55980390c520e94161964f29262f445e295d51795593e1d28c431a65575626087110b961bb432288772c9e22128a6cd7f0dba359c12d8461074e505c2ae924b08ea03c401b862f229a15ccb2c8b16a29b1b74a0b855d074e11843148d61188649b48a695d52b1a3492936d58d1a35310e68c8d231a5a15f43768c43116e59d26b0cd611a4135fe12d8d7f24da56aca40c6df074e505c2b9924b08ea03c4ae2803707ee0fa458b82db0bf549b612d8d7f08e649b4a40567b956a524c58c5481a49611d407980f1007200dc1619480ac7f15742dd54818b761c9c2b98b16a4db096ca40926cabcf219c3fe54fb8b9209ac2f4548188c253ec38c85611a3e2d8468c86e504d65202a7dc3a72bce347cb248711114e53ecb2355e7abde197cb1c526d84b649b42b08d20a4db35fc12d924b091e126cae29407064249b4388887f0ff632341e482110b81358693687111ac2229ca7dc2ab10a2474c9fc526d8cbe34ca6bfc25b2c7e579cad54c0788c21c446bf926d180e3004a7d8dba980f1c44aea857d10a222f4b3a8c072cf31984453526d8e222fdca7d8daa9aff118438885152cf213049368661106a229c43c88510c8a35fc29d526d8dca2ff49368c438b961304388884b10ea223c9fc8c430c9159e63888bef29f6366aaf3d63f25be579c694825b08c2188c68f95d50afa214445e8d352ceb19cc376872eabcf145412d84610c46345c26083a71a4a579ca6794578686515a8a6c65f0e224532b39c50317c559ae2c18d7cacab09a48a44bf9a9262fe2b1fc25b2c7e4b7ab27c343073558fe23095bb2c7e34a4b2487112bc6347ab1fd5bb0a2a574eb2695eeab7715842b28d169b4315842b28da0a5bf593c69d4d6784b64b7c6b395ab957e11d26b3d2df1ace56aaad8c039058556ae0a785692b61560e559924aa84317ec16d95c4a5bf096c0d783a708ea00dc92580f1091e126ca038b171ace06b469c95c506424b7c9fdcc3319123474ae98d1098870aac62151d383260e7a85cd62704d62ce43148b349c2f043c05e4d67835e096c055924b08ea03cc0788037035a359c55983a5237d359e12d847507d20fdc01b924b01e215a40d78461074e2c5c15595711ace571416d85fb2c8e18a46b08d192bce34b26b3c4610ad206bc9258475006e03c41d38b1705560fa41fb95c505b617ec6b085692ae2346428c95e7196a18ac6964d61aae234ca621c19306860e8258bc1ad073d096e12d865d0cda19ac70b8b1729d65384acb90b917b635846b38c431ad609b437a91d2a17359546824b179c2e340c12d866d162e385c56d93fb04b6385c3358cff217209b42e4866d0cba3414a108c7d2cee309c1a28a3d028a5336a638356a84317245ae826d0cba0c9cb35886b0bd12dce1338b72a7f7385c12d866b0cba42e467f8d070dca4feaa0ac87710ce51429fdc26d2901461644b81452b29) (ReplayFast.packedGroup 6 0x17242b684c70e22159c3a695011afe561c339814504da282a6e4c56d289935fe38891ce961335fc5848c8299232bfc3888d5f0e9a219c64883f928fe369e1368bd09923357c263856d09de05048bf8bd095ff1c44a71883510f234cc3228d2c956753b4a0b8ab28f5f324457f87af0afe42f2587c26d04d62cca584c3b119222c3c53c87df828a08543ef4abd957a2c2455c4d7f98c6312c8a78c1e961315fc895425984b61b8405582592c022c24607c57108e616fc925847501e600e401b802507ea0fa4b0f94f296130964925949104b211d401280392c02096ca1b8b089637347c2af8d28961309649258c0f074e11d401b80f1163611845848b170556591c12c924b0936123c60780f108ea00dc1d38b170cda0fa41fb9414981f096412d95fb04b22c6c23a8037249603c40d68b09157e59241fb849b2336118489183a51afe369c388883510f2524c6074dc184da4f9a6d3cda71b9236d460192df1b812ce6136826b167150662c1857d1b052c265848d9f0ac62c42584c55f0ace2c22a0ac5fb05b61aca6cecec7073535fe1ce86d30c423b1c1cf4b1b84b2580412d8d7f249611d4247849b007200dc01283f524da50546ce8b1aa82b15c49eb94f2963711d401c80252c0250dc58d4d9b9a56157c6904b3598c2157c62c4b1ba80e492c247849b24da11d401c80f305860fdc01b80f1074a466c23081ad1c160e843698b1b1b36123c24d926d16421c44230941529265064b13943304d62cd2a0ac74d1132498438486e71b85366e59094e31abe17246cd94149aff096423a83e907ea492c24780f304b61b840558d7f0ae216fca10961f89de07141d487290cda46faa1bc5752c3d35fe12c8d7f04b650dcafdc4750aea00e4b0080252c3d50de23a83e907ea00dc92580f10e22096c2309123074e2c5c155965915c257eca1b86b724d157eeafd86312c9559662ae84e8ac471b94b11563f84da2cc2b11c6e91af558663619586a99b588c1cf4d7f84b211840d78d7f0cbe1724925847501e2586401b94cd074e2c5cb11c2ab286d533612c94ccab8f1c9c2744d9b8ac6159c5f78c572b8e366aae9c0f1035935fe0d7825904b6492c23a849b299a508439e8d7ea84303c42b896229aff06bc0788037074e2c5cb0c866d07d20fdca1095c5064235fc37295d3190a573610e95cca84319b4a10561981e206bc2ae85630ace588c68b54cd835e448e23a8039249603cc161803701e2038458b87252c61429e36b839a9aff58646db42599afe096c12c93ad15d109666bf825b098e15b42ab81a922461b84a7690a70cda197438884611a760964a6685c92c7e1d34ab882ab29fa2e9c1a28b3904d6561ab1fc25b224635fc2b686e129da131c2ab81a9214e34eca668259292558763a69587a372219c1ac963f0bd953362b686e129da19ac69842598dc215b4a76866b2b0e19b432e9645275a1184b0396711a622f3c65d85c904da292c6898145229e34d412c8c35068a53328a7c6ef0b9219cc322841f10ee21bc3014d7fa246453c12d961d0dc215b4a76866b2b0e19b432e84c72c8a1c4423086e51afe596412c8c2f0b92524c9838b24acb31c4437094ed0cba35fc41a88790c8a19ac3368d2d2ae20aaca7e9493174935fe3a691b91afe5302b0ec4c70ada155c0d486e129da429c33595870cda1974b228d332c3a09642e4949317521bac9838b3aac3b1b84a76866d0cba5066388874d1132524c7f18c08a29f096ca0c914ea9f7018c208514fa9f6096c263856d0aae06a437094ed214e19ac32e93ad29c6357c372914ea82b2b94552826d282953ee12d84c70ada155c0d486e129da429c33595870cda1974b2293ad283253eab04c141298157ae2b684c709d20fa4208806309d550662b684c709d20fa4a0c54fb8ace34aca718567178e09b43708461282a349412c8c2d068a0d543f088692cb15056a0a8644a247096c2b694fb2245383ea0b866b1c1d53ee3358e0f0cd65872891c25b098e15b42ab81a92c8a4eb489194fb2c9e581aa7dc25b275a5824891967b2246322c12d84c70ada4eb4b2285570352593c8918d29098e15b42ab81932bd5448e12d84c70ada155c0d49645275a448ca7d567d977614345f14b8b84ce2e2a891c4c70ada593cb3e9122acff59a4a3f5123a9c6172438c8add0dd2448ab3ec5672a57290c2888d0aa9f7096c9d69609098e15b42ab81a92c8a593ca7d8b210e221d3443396592a5553eeb04825b0e22131c2b68557275a2c84b2281a92c9e53ec642874d10ce13a41fc8b2728fd53ee590825b0e221d3445388670f3e53ecb2ccb210ada131c27483f929c953ee69184c70ada155c0c994faac9f588c2388039005a0094a79562381c2588ab1fc3f9028213bab16d4c706b55826336825b0ada5872b03cae90ace34a2af5d6490e22229c3cf94fb9afe568aa71cd230ace2b8aa45c141288546062b38ac4a29f1724891d307152d35fe0a084ea9abf34ac2b38aea987715b4263806500c213ba5efc84d283e2c560c9839c957f19ac55f425b962a096c68145338762453a12dcd7f162a096c3178c3b249611d424d862901e600e4247926d05860e9431795eb2ba21c442308d0717be34042e586ed0c8a44ac43b839b068622142998cfa97bf1c445ef94e31abe524c5ec4c918ce619148fc948a9877096c9258d7f2ba2))) (q (ReplayFast.packedGroup 6 0x34245e2857f04da5b2c6978c2a97f3366c5fc8daeadaf599c2858b5eadab48d468a51d3a3a649f2b69cd2f18655b462b2814b04e15b3e37786f118995b361368caaad97549c8e8d1d12c5d5b262be857f14bd1f2e2e4864285af09b43e582d6acc709acb31569da86e5a74afdc56f034a0ea4a13855b1b8e57ea621c71118855b1e3e7886a9b4b1c4c3888da4ad8b04540f654ab906a1724a554605850a1812b3cd27d10a259e2b61d1cd0942565ab60c4990b3950de1d49436ad7f0d1413694c706a952ce2ba81a529655af6b1a8bc0ad7715e4acb56b98df251e2961c34509864b0aaf6cb212bd95ade5228a012c6a2842b5ad3cb08655ace02d815cad435a8465f850b145d5a8eb518ccf0a0a28cab3cc7112cf15ac62908cc8ad5f03c425d56ad81e60c74a6556ab827205e2b54c6712399599e10f96670e355a9e24c924aa3fb47f440956a5a39214f2b51c5010a362982b50c5070a42293ab4fc7130e223472b4ec1a507525a42b4dc05f03d55a666a2850b14b12d865e28c2b2c5e099c5b056979a8a145c5335695abf6156ab49c03500721342a1bd433034a50dab48c6d9073944d63179134ad1f03842d14dcf8e1e1c446e7568d893211c2b45c89d10e2181289ac63122695a161d49684ad070ea4b4155bb8da61ce26b2d5bb1ac95a263759268ad0b56a40ce81a12d094cf60f3933d03d55a1e0118039081d44d689a961cad0b53f476387011c255a0ead4819d29c2544ca2fc6910b39173e36f85cf28bd33be3888ceead03349c3308bc692cb075c4b2567bacf6591ab32c5152cc959ee28b851b19d159c66ae851f1995596663385131845324e2b285611b3d31d663a8c92ac9f0c9c1e24c758a3e31d2b25cc3d0a32307ab23ca7d1472144c52d4dc781c6371a469c1d711a5009e05380272bbd58f6a73839aac3b5874ac995cf14b6375c6a3561dac7a5994b0e56458abe354ab1ecd3f1ab61434661561f814e0e72b0ecce90a02360ab0dc6e50dd61b9c636561382ee0deaa1bc6f90e764734250859d01c650dab00d24b0932126c32055fb8932168aaf0c3a90739577e1ce839f0152539aae8c0a701520e7aae7c5230a12147c51855a3868a30d2ac6c0d901c608f49e0550183420e729fdc3a92b5206849fd54ffa9fe14442928ccea9ff28cc2868a60a7f70ea4ad493fb033a05daa79cbf724fa2faaa73c34f06a200eaa19c39f073a02a43699432a97f58f439d54938e2622948e4927d18fd52462af8a40a91749f450a54598e261c446d654578abe30aaa26c315058550de1068dc6a86746fc1cf9421863a1ce2a0ac6e90dd6312a9fdc3490e0236741c253df81e616728d7c39b235e1b6a9d6c15123fe088a96fc3e908e148d62858a4ca33701b491a5181a86214f28bfc5cb0ce651628a7cd370cc22f3a89bc2ab23a544d62ba912d87525122891c22d07ad42e6335935c9c270d24a7f4e0f84ce0d526e3c0ef237d191e2af8711114a472441a8879283e53740c986bf0c8e0aac1cf4d7f84be48ba6afc1930a8134be37e8349181b0ea460647cbabbe1f2a677c70f0e2636ba655c74d106a46e43e6835905ae02b4a5f4c0f84ce58ba606c39d073606740d08ec729fd301e13b903697bf0fa423a4abda4c22a368a488970d823a9212dc6b92ad50966055825b0dc22a34b008c0f151a11d41fb83f52496126c2478259157a19b49368bdf1a6e5744af195c506424fec69c4bdf951a492c24d8abd04b2349c39e8259151a347412c8d39151a492c24d848f04b2118493683a7191215f493088b311320ec45ef834918652bfe3899268957b2a3423a924b01e600dc078825b01562af41d295fb035a46fa55eca8d04b657ec8914a8d84b61b842b68a8d157a53b4b3886e10ada53b433595ea957b096c2b68a8d098e155c0d49645275a593a546c25b0ada4eb412c86e119de565c5848a8d074a59dc9ae865d0cd62b9c69385671a5e29240a28e12951b096c370856d19de2c24acb93ad04b22bfc2b684c70aae064caf68d2715ce159c546870f114e1e7c603948b1579301e60381451451301e2b381bd042e28a2546c567195630346e3826d151a301c55e4a8d828a2a32677c2591a4e324469b4ce3a7be510a648c5091a21301e3ce87a123721c6c35e8358961319b4a0b4aff8cd6383a55ec5672b451ebe284851f19a5096612d82590ae216ec247847308e2131c1f4816084b3096412d87af2336492c23a80e1007200941f4862f0c522bfc39187270aba15d4909827b091e126c31a862f2ba2118455e8b0908c2301ca49870708c2563485c4b09a926301c5e84abd96122af45058d2d0ce644b489a9137086e32d2584cd8d19de141c6db4aff8f5e096c23a83f507d213a255ecce31afa36ccaf08d98956709b4b0e4a0b8afa586a4bdc55f1a311ebe12c959704b615b49d68259098e155cb0986e108e22acc314865d04b6131c2b6855704b24eb4b0984710c5e18d43708ab30cda1c9423087af2cee4eb457f85c9098e15b49d6871112f62af45848a0b2b1a2b92505ca0b28ae55c2584c567159e2b748a78ae4957b342c692914f196525ee6af8bd104da1d34ac38345186d1ebe12c863504b609649d684c70ada155c6e484612c2611c431786e1156619b46488aff0e4a104401194e7187625ecaf18b0907360d0c50587af157a0ec48c095ce9417) (q (ReplayFast.packedGroup 6 0x148c20088ef11e2539a4e8c9d313a22a2c01d8521080233d23aad2b90969176e2ed84b506920d0c36c8755174e31bc2ba85c90cbe1c44559855f29a22c6c2848c48974f12d436c87550bb60d0c5d3865f0e2209b45ed8bf08eab0ea40d287548bb7176c31e8bce8bb712d41a1826d0cbe598225ac4b50bb6349a12dc25b0bd1176e62f85db0dca197c2e49307096a2d8a2edcc5f096a197c2e485db17c61ba49838b328bb712d4695826d18be172432f84b527f650548a445d98bb2176a62fc4b50c7a34a262dc65f0e2209b43a691b910ce366a605d30716e12fa66a58bef04da36ba43bc51114fd12d61d484b510ee157c2848c0b18be15f45f487130cc6316a62fcc0b096a142443b855f0e262fa43318dc11b2a4fec6284c0b896a21dc2af83a9181615f462f8c6f8a122f0a62fc65f0e26316e136874d114e46e4428839d06aa064c361853c981712d4291850910ee157c38994570aea281432f826d0e9a46e4433835b28fe27160a089c4962b130444b884b162a14f25fbc5c90cbe59525f8c5090a2a34f2459c57f11652e9e284851517a52c6e136866318be12f42f6c26d068a0d543f08869284617b243bc4b529aa5242321c26d068a2fc225ac6430abe1c4c298914b0aea18f491a874d114a472443b857d2bc2064ca7984b504da12f435f961890ef190c43b95e1032618f42af87130a6248d445291c924fa5a0c6cb49c587f213c243bc6430c7a27140c98876938b157c3898531246a2c6c4e2826d17d6130c6b64b1ba46a1afc2e48d7b1b2527162af87130a6248d43a695b11a1521de31e86430abe1c4c8a58575246a0ea41d082ab138a172443b826d174e4b0c5f549c5a46a302c6558c6e90ef157c389914b0aea18f491a874d237221dcb178ba690ef0ea4ad196cc8c87328c8a5863d246a301c1d494d528b22fdc6d68d790b92190c136857f073a067443b8c5d29fa0aac7638e130e0636ac33991f92ce921de2e4857518b62c6c3a646438c7a452ca6a8dad0b9235e44e28bf728b215d491a83a92c3e36c413695052d0a0674a2d839b18ba0aac76396ad068a316c161934910ee0934116864314e603d4338816b0e7a1ce4815849d0dfe40d43008daa994757840d28ca2aa03020c77754d5834a5782a68c6e90dd63122a48c5090a46297a651c63d17ee328ca2c9235171229cc58d9666a8af452c26e94378a2a341a9decec7033a384a8a5c63d229634a2442c3450de222129a4c2ab07ae0c849de8354a573137436c95faa29718f4b29914aa46b198c32f8c0aa3f347e4321514b8c7a341226ec4dd2296474e89a8d22a297452c89a84dd0a2a33fa8a5c4dd0c7a44d46b191350c7a362a89cc10b094d3686b0a87ca9af751646b685c929a236b26b6c74d114e35ec428927d18b92f6e2af94d489bb357431e83a917b613746b695f70e22197c6d08daf04da59ca6d7c4d709b259fa6d0c74d0a0646e45f196351895137631e83a91b7a30046c1826d09ba319c6b6d5a9034a5a0a26ec4bf0b92197c38883450dee13744604bdb9ab2356c5ea8d3f17b6172413686e92291357689a95ed1aba14546ae85650c7a35b4a2c874d2372219c27f8d932b7a2faa6cdd47f09b60d6a6b6c63d1a6e18f46ae83a9034a56a42b287110b921d348dc8d6d04da2fac8a58ba69adb18f41d481a52b5258bc61a4d5d8c7a59746824bdb8cc6197c5ed4d2f85560b52685cc6f174e314cb3c8c5c907b20f426f4cef8d2646d489180f48eab50ccafd463d8c7a44d4691863d0eaa349a644c0d710ae161262fc3452ad913762e48711097e1b1443187db28fe13741ac4c479b4235723aacd2f0c7a2f1c31e969d0ea9301e1d495008eab17243888c2d04da0d14b1787db1a2e1d546854bf18dee4d24b174b61ab2e5b0c2ce4b359af61d323aac4c30dee1b12323c0ab257118f689a8b610c7a36242858a828c7b0ea489a87552cee2d84b4e9437180e282c2cd8cef1642322431e855f166a35cc5f88a6f02d609dc5c28267206d18f6b678a0b0c7a35cc2858a6e8c7b0ea4323887f116e1cbc31e8daf1a19301e6c6850b15092d8689a8755188e5a74a1b859b16c2157c68483a92cee32245b0855f0afe515ca488bc502d609b46034c5b868a35ec25e958696c31c3cb3b86dd18be15d4a76865d0e9a46e45b08c5b1ada2fa4b1a8c509adb1c3c45291c9075249f489c91d3032636bc15586c12d9a142c5064d5584d658fa62fcb612d2e13fcb4c4c5b98b658d45fa4b618e1e59dc1d4865f0b921d345b086471b5e2f0c62f8c2896c3197c387874d23722d82655c26d068a32aa623c7552cee50dc36e91352d3a33bc623857529da19746cd874d246a2fb462a8c5f84da56c2623ccef2cee57b46b68d550e9a172462f8c4709fe34526b6cd9509fe35b2623cd49188e524e2618d7b868a1bdc4424d558aca157c6aa4c5f9af6317c6aa914b868a1bdcb064c89a8b605e45fcc35107391d56b4e913517f225eca1b8c851a66282caf68d0d0dde1d541d88d2f185d2fe689a94372d3a32245fc4c8d84da0c9c16a4c89abda32242af8cef075221fc45b96d50afa549cb6985c90c8e36bc5e18cef2bda1c6c3f296d7191936be2af88a523921bbc93e8daf0a69323669796b6991333bc1d48c8d0abe322463f85c90dde130ca49914b1b5f064c1a1839c97f350dcb4e8c8117f2) (ReplayFast.packedGroup 6 0x17a2951c3ab25455c4e032960cae2319b4a76570f857e0ad425a5229840a029c08e92288ee701ac3b9570da3ca0a5ab85c61926a95c260208127036204040cb9685010d5ad691c84332d6a00e41b98296ae0f080427a95bcae0b1224a96570388fa13dca965701822a170ab7fc0a9063603d2b7ec48307ca108ab7dc44b26f95be609381f1032d4e8622393a0adef16ac0fb927eadeb04d4a9e477d80821df29adc20126b55bce1ef84392de3136c1fe56ef8226123c909802508dd5bb62e88654add71a2432a501b8ada406ab74c2850c0d5b7e2b7935c91d318cc474556182060222aadc635129d470e2eb940a937718b4aad498f8dde470c39948f3aac25b7c4dd898f0a1623cab73c6d329a95b96245824305c95b7eb6f898eadc71a9c1eb56e1829e5302b6fc5090a46237ab6ec7f307750e0603b80750dae1b3c1c056db9e02180479156d98f96097c15582f4a8130e9ca0456d7a8160af4853540b8cd2502ab6ac61f261954e623e9538877f07ec1df56cf82fe5b3ab39c6652ce51f2e32f87caa9cb197ca724975874e25d2024c0fd009151ae087946aa7e303ec9f841a38ade068ab69c7130a6948161899204a44301b491053e983ea4fa2acfc06d2b3d559614f956485cb180491b82e4ad9f07ccade53e1888a0114043489b830a54e421f91891136005c00293e0ad9b59dc25a433986720ccc07a56c980c6469c0ac56c780aa024a34ec6ff0d3a1ce22dfc5950b7d495e08e9256ad6f1ce418e88ef073e04ec0d65411a8221c22a09c69128255ac62c992a4ad5f0c64a4456ad84660f5ab52c3a507a95a86a7e82db07ad5a7605380ab0ab5009e1d48026ad33043406056979b2e33dc2808d6ead0b1e443ac56838a3a1464518567f875a08c49f2556d8982137a603d4e7180d31d6ab68c74980f301c01d566583da07a40979472acbf5994b2f562b8cd658aab3dc5d521e93c762bc8f1cacf31b9c8f056778752364ab39c6870ca959c639690acabef34142b28d28a1eb19acafb509dac7e1aca7ced0f51f3a427288ad10922261cb488a560d81565832b30c057012959762b28c7c9b5f036407283408347068c6d75659957e11c2b1fc0f32c7d595618a83190ca9594e02c8094ac970374b57520981de4822b23c6a7285958fe0708340ac3315d4a76554180965502b0ac0df01e64b0a96dc03525b558361f4803aabfb0fa4ae2846eabf711d42e983e90bf557de01180392b91576e34087f90fed56fe0b7800f10c156f6092816eab630cec17e55ab9c160e3aad1c6a50b85506631f82b09b3f0fd42374d79a83235e42bf8d9eaadb592c28f956cab23062c516558f893a10b20cdc19b03ce081c09f43698de20da2ac3c46d2859441665586612bdd3cde78d9103087644126a9d68d0ab523c64788f371aa5067e0cf8556aa9719ac36f83a9279a552aab6cc1b183e1454611554b8cd61b7c1d48d932c39540638194210db553fe0208086904b18fc41254f384ce540264dcc9b1dde552c84954d1ab9e53faa48c2670549515e09c86daa86b3c4c3595427977614545da542186965082a11c05f25e13c4e06f80e10d3d326e64d8f12a8430d3401d53fb892612ea9a4c1d712214c3618f82949a97576c6a55307acf6591cb588d5aa58712ec3594c9b85460a747804a219442326a95cc575227e00ec0a984ea98f34b0c95c967098eb5964622451398ea31ec64a8513194d31d663a85190a2a31e2961ccf71ade144c6df52b98a3214546754d4b9a7e160c6a5525fad9229b42c18a60a46b563cb504a7594ea47e62bd8a6a9e27434caa58f12a3a7018c0ae51d18fd622e28a5c57326b944d609881330db540d61a6837c9b8f4744b014dc1850a46a26dec2490f7d36ee5c782851b7536be26785569b5b0e4cb094d9b8cd21b7c6cd862f0c62505c2ba961c9b371b7c6cac669075e364e2b987289af756fcac84d5d8f7a1e8a503cbe11772143c5034c9b99363252510ca210a06288428e8a2294a32944281851d14bd00b600e802d00e601e420a845e9a7b09b4b164c8fab563572510cc8f0a222882528ca510a2234f2632cc6517d72fac28d850519a9326e64d8505145535b628c8525149d359e6b38a058a0614745024d6797a614445014d5d9a8a144452c4d0b9a1614642818bb69a172f4c2868bb4995757f4663850d1a89229626085611149328e547851b19ed31966a38a5b0a1e33225f5ca390a0229a2507cbdd17d614145074abd84da2af2496c1d71259317e939845e98b716ec2e185930451311e2b08d02987b15846154c0b8ac234725ffd30d03292fc62c7942697d312c42e14bdb875206746e348a5ad4a22925d3d6c705b12c6e37785830986497c3974ab39a3e15846824a8b87f632ea4e9c6930e7127462c9873c91e31304a1a48efa8420e6a3aac57509d5137653b85111af912d625a84dd23a518f62b28cfe89bb137425a91350bb7148c52244dda26a12d431e8d30896b18f425a83430692176c26e8dbd17fe319413683550bdb1f9444f925c89bb13742e4865f0bb612d41a486d9178e15d42f68c2c89bb452c26e85db096a0d243aa88ef188e23c45f4826d0ac22f52478c6e50b92197c6d78c0a91df197c4778bd517422fbc37584c11acd23be32f871118b6370461e45db896a0d441a786d90c7a176c6ae857509d613a40aa89d10f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d41c98e2b031638325a5c1052eb24f8471e4af1861a51c254dd2252b3e2a4e00b842293f727a40a58af093e727cc4fd821f042e2a4a4fdcb4b042a2a6a4f9c9fb13e608744ea57bd852a0e12568cad115da146c5694ad18a1e14145684b4d964e2d32bddc11701315ee608b8096af6f1514ba557b5825a0572bd9c5691a015dee05580a9014e0e7c1d187270db2156aa1dc14f2ef5264e2b8943a931b264c2af898ca72b02940549394917f22fca9357b185960b247f457af874a587aa5dd4bb1f913dee7bd9051036a3f5abd6c215028a3f5a7e5c4c30a793df61a4961e9eeb06d47be4e9b9eea3f2a74cc0a5015219bcbd64e959d325ebc74a82c71d355ebe16482cb1dd95eb61d382f8af5715ac2ad57a98152029cac157a78366088abd2c033003e1042bd1d23d08495e8640d975cab3b09ac77852dd8152029c7754f0f8152029c1d3839e9dd70e941cf48af915e4b74a884e999d323bac1668f0e86b356741ac579f84d6575eaeb9260af3b19b49ae579b875a5122b31c65f2cc54046a72914710d61ae480857998e325dc2bcbc03b0356577abcac0a901564e0abc5c2bd074e25d4b98c2fb2bab04449094347868e050c1ab5307a9423b8432a4c418dbe310290ac11525e947864328ea59d4a1b042f54e278aa245c26f0c105020639b25fdcd6304d62dd25c5c6eb23c258ba587cb0f17162fea6ecd21516f531061748276965b1b041aa441398821b7c37084131659310636f86e118812c0e4088840882709ac5eb41498e3e1c8436e8413031a063c0a4851d0a462c0c7158ddb07260f5c8d081171c4e025c90e845d0b852c0e20981490a3a148c0c7818d028237646f0921d1606045404b92070dba08c4bcc83931bfa117422a92fd9cea3a3c739521d8dbe1b846ab826b16e1378608a80972f3637826ecc41302921474291818f031a050436e86e11bca0e4c58197971a7d1dae0d28e0a8293063c0c6818302821b7c36e86e12f1657540a5930716ea358c13581492e623764116876b1bc237a46ee913780ca4bf413d4de1a2d24bcc02c8e3c9bb31c7c390979503d91dae1e086e10dba1b7c6b18b7504d61c84bcd8de51bba0f446f3876b038e4a3c6ec91371bc11dae6f183050dbe1b8436e8d6316ea09ac6ee8277058a06bc6e980fd015e48743b5579ba40e4bcc6fb845d08aa390c7478e3eae631b741c98e1d1c565cc46f255d582821b7c36e86e12f2e5e641c984db1c5637945ba8d6325e65752bc5c14b2f155e6636e9797072639c47158de5045e4582bcbc2312cfe5e569038dda88271b742098a68ad0749b425a44138dc2293cbca84db09aa5a0c315841314c95e5636f8a62a5c34b84b7e57758cc65dd2bc9c2310b795bce15e94fc8827171c37387090826225c1a988650bd52c0e37096f3160614740a28aec9d13111c2248e7e9c5f491446c4e2d9c5e3a2471657919022201a744c5ab0b5e3a22bc7c1ff2b795e3608293e09887197c6214b038dba1b846a3814f160550463759410a5df1b7c37092eeaf171b743708a5b028a2bd2bc4c14b15e95e1e28e8a62ade71b844f0814f149d5a7602796f2a4bf1c7c36580e72d3a167253ad25f14ea29fabc2c6690bae1952a48c2bd058209e2302c6f50c0949969329490af07082410294beaf030e642a791aeaeff04bca9e577d81720bf2bbdc569239d5de637083af27995dde1fa854d08ed5dd6136825aaee73be422090c4a6c3008c9b0577184d6096abb7c115046d5abe25096aeaedb08341ce576b8dbe4b0433793d2aed300e4018802b00460ea4b1e432bae860a8c1954abd8dca198c55e57678dc215b439453ad824a07cc9d657658ad615cc0d6571b8e461c9c17c56998aea5c6ab39c0532d31467603184e8a0ab01848ce815703560e727b8c5d72ce536466c890551ee15d8e09781330aad5d862ba84eeaebf1a1c9f54f6d8e421c7c0f34d91836e3dc26b4c1b703623db2543cd91150e14146b4428989160a22baec1f502121de2badc491086122fe45f94daa0af16ec08e85bc9f0315a443f4f739ee606d40d88f809ee73dcc0db90569f973f2c7ac4f7f9efe3d327ecc02501253f467e781b31fb93f2e7ef81b31fa13dfe7e581b31fb13dc67bf81b11ee141560da9054974709ac1338ba2ae87010cba157598086021aaacc1912ab15d5e0c881871d815d560c881871d795d4e14c829506e64792ba8c12b02dd5d3e89a8156ae9b45f4810574b89325452ba4c25325c95d1e29881ac86571f541955745882200dc0ab574385460212ba0c4f70a5110ae225842aae7f0f942418424ae7b00fc043573b891e4b7ab9cc4610aa95cd60109734ae6f083c0bd4fad8902122c7d65735806e1042b2dd65b2b155cce407876cae630454103823ca6e704249b9572f84a60c6c149570dae1a0a6409c80ef02f95cb602a815cae57125c1f78432958f004c00c827e9447288c10f821d13c1288e5118217158d5ca6770949f0bf54e4621e9390ae4f0fa4b4656ed8cce5bb2b92c48d0d095c7e036806f06d54c8e3369322a6d70dacb8f806d26d52a3618f829884b72a3435b825a951b2a343845723820655a4044572188f6129a13ec06504f94d0e2b89342ae3f0d9c1b581ff02dd5c7624c846e941f359c507571ba27e13a2b8cd5c50d16194ab8bc72709d55c5643888baadb3172443488792db2) (q (ReplayFast.packedGroup 6 0x3d42a38d3d91eae122c98f952d103247ec08a91a1012e45a47a5802328e20c5c3158294a8e33d34188860104860a349e1c3631ea944e608a91611eae4c7c2458097086a1174a9691391eb9129e41684a69dbf045476f93c31eb93b7e7b08115040e37d4a388f5122d6007c76f80f31e72540e1e88f529dbf01cc96792d51e9a3b7c7a754719ec2122c98f811522c23d5c1ef843d084644e691e882d22714c7e27b93bf1e89024601080909d6704140444af1821612aa440c31d0936193c238924b0072152c58482c28fa70b1c98f417582ea3d34125810b103a20a4440923d10b2122c038843f095616042fe94a11e9e52747aa81ff1e8a0a5c3e2c3711ea5160621f848b11224aec2138eb31eb616047c18f5e865f18fc18080a128ba0b1c3e292430ff21f4c3b88af1076a0cba9d7c30d2a054d3618a8341057a096424c9776a53703c42375293889e026291bc29d05423d2c746817524623d720bac3110c02122c08592371d1a4bcc7a48335087a20b4418923d10b21094213867f07ba0f942798174a46f042c18882a121eb10fc1445029840607ec7af85511e8d3f367a48fb983ea3d527d6d17b1eb51ede7a2947d0f6d3e0e23e8fad110248f421283df1f063d5a7d6c307021611f433f86830c721cac7d68425247a20b425585a7153a3da27d6c3dd2d193e0eba585511ed33d1c0fd8f549d67004c183810b08fa01c48ef48b1a9423d3a172c3c31ea905d631c8f5b2d1a3d7a03ec48b0c020924050831100de0b942128813103248f48fd88b106ba01f47b1881480fb040403e8f491d66048c0ba4f6383de05ea76fd7b9086a4f647ab845508ba3d647d6860107be48dc9ec8f57022e0284188806f0c0222c424583df06ba4bac7a48f55012e10d422e84252f423d72307d50f25360652304c60f0c113a2e2268fc49d0716bc2d490789cf3277c4f2851513d939de3318bd09aaf14742918d569b2336447e64e2b9dbe06248144e058312063c0c88fb89bcf379c16582c71ed1379e7b182c9205d37666f183c31bcd325664a814f1595280eaec8a5c93af275c0a2814b154d275e501814f13ad067e2b7819e93ab04149a69720904b00e412b90f5082902be19d80af2f860cec36e8dd90716209471592eb1c3a27547068073029213dc27a8e731cee08247024dd98dba0cec1c988251c56376494986c70d9a0dfa702c49d1c092fee70c8e3f1d06381a4eacdd913a920961088dd9067a0cec41286e12e5a2fea70ac49f2daa187c01c843297f71c7c36e8393012e468470a925917f638da712c1f309ee05c24eac6e12e592096057833b2f850cd623e9390815f1b7419d8393015d0ba6240921c815f02bc05282e91bb21b8419a833b104a275470a92931c3a2fec71286b10b4e0604021871f1cea16ec90e948908fa01e47394e258b4e060402184790962487473a49d583aa5812412c825015e0ba46ec871f0dc20cd419d96b31c5638540c589d50b8649642de88d32611209605782e91bb21b8419d96b317f63852057c33b2f9e2094057833d06760b1445681af0dba1b841c9815b1c4a3852057ce8b020a2094336872105d2010c36e833d06760b141c997cf1f0602bc3b3923d0eb6022414f8e490d4e5f1c30c8e790bfa18ac7398481275e14442134f838dba0e4c37081af28e2056c70a81b7030238ac1038e1c9d171b7419d83931f053a1e24688609d0713dc0a44e25836e06d471595b91c49209617486df0dba1b8416284350d621a9c31b85fd0892380c74588251cae1864727ce8308765f12412c29f2a521ec4922888c85d31b7c36e866d05d23a1c41284a32f9610d422286a71c9e18dabe5c2e906765f44be74e658dba5f2a412d7d31d0e0b6c17486df0dba19b421a86370d621a9c2fe8f711c9e3994745843b061a209474157d385d25f443588e02afa30cec6ec8e872fa20b14940c0f925015f463709473031e3852be7c6dd072637f2be5c3931ce15efe1f08e80ac0b016c0af54199cfa129a740d7210c7e39f6415881f08c9393e21a86c9058a0b6cbe086551cfe3984740843f061a39ecbdf86192c661d8c7278e7d0f7a0924a0c54a980ca10527b6c35d11613a1e19d8e6e85d30cec1748e6f8dba5812412d6331d0e0f844124e058dbe1c8419e866d25a64b5405294a89bb31b7419d83931c0a1b7c9908e37008637640968e1d006a1b1c36686e1066a0b147b6818502b638ac0d781d506fe39bc6fe829301f202bc7248767053e0d8c3d9904c9edb3764096812f1c4a1b7c9908e371c0a00d419a8f6c9f071ac473a4f6d9c3a1b1c366837f1cde0a4c724829f04863e0a4eace250dbe1b847158f6d03622bbc13589d4a75f1b7c36e8ced04d62d6270ac6dd072638326ecce05067a0cec3588123006e008438f8dd90b8616ec1048e14a43b04149d74e158dbe1b743708393046a39d470681af020a063c3be84151ce1376638f86cd0e421b2c6ec823d033608e25fdcbfb0291376636f93210dba37645fd96049c0b008419e833b2f952fee36f86dd17f648742818db504d62e3a5fdc6df0dba1b8427f850917f5376636f81491c0e385470285af1bb15f3624f84329bcb1b741c58de4af9745a4be157c9a4e2129abe3d4a1293e0beabe2c40d1cfd5f0e36e83931bc937fe2068dfea5df017c97757c18dbe1b8420657bf911a37faa38c6e102b6) (ReplayFast.packedGroup 6 0x3d1c7aa8105116938967438f5d021251940c3808f1e9a4f0c712504d86c64132743ce871d1a117498fc0dd012d3a1e7aa9807263e3d141038f490202082c7a3809f041e3d7c0478f4d0542023c7a6830f00de07bc35291d71ec23a1c3e8531fb00a023c7a6931f0542601a98fc08f1e9a07bcacc92278206601a90cd805011e3d3403781ef242e027c7a3820b0f6e3d52902c1070206480e7a48edf1d19441e0819742811f023c077931f1ea5023e0478f45220e3d849138e8d2406601490c9204a44f3d1476f8f49030e54ec8838f611e8a51c49138f58a8e303bca3892118c320a52901cf45011e07bc0778e8d300a48140809203291a46243ae808d010a11040218f592a323d2a883d7f901ba008c8b496b51d1a3d140c29106a40b3d247aa82091ebe08147a380ef2d6a0a5414997f90bfa0d747b092110f16216490256b59e92081412a82530745480e746808f01de601427a84f71ebe3d6410682091c2a3d1c7a48f610202546490c920300863d2a48dc91b012554ee06e80ef2a75023e06e80ef2fe25ad4a9d808f2fa15fc60478f4501ba03bcc028e8d22d2008c3e28292811f5fc40478e8d300a5ad2bf8c0dd01de0a4c01197f122d2601474657f181de0a4c01180dd22d25ad2047c08f1dbe3d2430986191ec23d640c3922786ba3b7c7a497f11eba3d54913980b820e601e3588f50afe304249138f54811f0374077808f05295ad60f780ef1d1a602ca4d94a105323d2cc038f4f06ba0a8cbec8f6101420c347a88f450d625ad47ae8f492fe20414102946f2441602e746806b03de17f430986191ec23d64245980b1e8a082c10782071eaa3d1c7af8f4906261cb404f81010eed602e3098f610c323d642458e8d301e602c7af82093019603e077829304963d2c7a9980f0c520e2ac07ce8d1ea60a8c7a883d1301b5ad47a4580b9eb213ec7b085fd03de0d740b8878d1036109c21480810026005c910980986263d52bfcc0ef25c9441e7aa825304aa441c7a482050745441e1298f4f1d1a092cc038f4b00860404042875f0fb2441cbfc58079e960a8cbfc5805a8fa06441038f48a63f0dc498f442789f6109a90cc35d2e5e3d3c18680a101de0a4c1258f4b00460a6406e91691d1a486424586191eb15ad674681011eaa07bc077806b2d6a0d749c4972f05323d2c7a786190c260a8c7ac8f611ea2122cbf0875b2eb210fcc00c6b11eb95ad674681011eaa03c46fa98011e960a8c7a88f530d4e3d849138f590c325ad2913c1ef0626122c91384fb1ebe08347a3946f013e4882913d59f244e0284c01c0131e9e10a42fe94a0b0033a3408080ef04965464a4d8f590bfa184c7b0848b27c6519c7ab57ffae863d2abfed72f01423d3abfdc6a91ea15fde1ae8292aeef1534a3d9776aed345a4746552d860a0c4c7a88f61023e12549675465866a20cc3c643799dc211f418b8105087e0de4a96803d008601147a58f57049651921bcc0711bea1d5c3ad8811084a17f4a50829505323d3c12a83790db63d54bf0820303f63d7c7a397690a9d54b621f810508fa01c4759952f1e8e027c97585fd0c2610947b0923d1eaa0c4c0fd8814a63f0a4c01a8178a5d70c5ca4f82992fb23d2a8b5c11b25fd44e623d83e108c93ee61ef810908fa01c44168833247a10942fe94a11e9e02841868fb90ef13b7ebfd8f591dbe3d84bfc8edf1ec244e423e86a51eb944e608a91611eae44e47a68edf1ec25d2498f952d22d620647a291fb25d60d74bfb57fb88aa4cb2bfbd7f704860a1c14e97f98d4e3d42bfbd2f31e9552762fe97f71eba0c6c7a780a1062e3d4418f8f6100da0bfca4e886110b21e8c34180f301de1cac3968f5f0b46169c2db8f490786061c11257f786363d3c05083171ea20c7c7b0806d05fe03cc077810b09021de43b887f90f2219fc341863f0e561cb47ad8f5f0b4a14c42a88f4728de0662bfac1ff00da0d8caab8815249a1ecc00a828caaaf003c0089556aa1f0bfc18b8f4d1eaa09241b1828d0f12543a594c2f3058e0a8c59457f386020b1c1965457826e515abf6c11f1eba5fc407b81171d1a046c7a497ed1e9a037cbfa8f592fe60a52bfac11b1e92045c746818503e601ac08f8f5d01ee10fcbac875b2fc23d52bf9c03901c210cabf8c47b08fa5fbe7ad972b1eb15fb60c281f3053e56647aa57eb830a56e2957c47f255d5fa62288f5cab7f20b441487872b7d5f9e00f80ab01b23d6c049845d1eba11549c88f58afcb01cc08b80f4afc707d41828860afc302841858814afbf51dc23e97dd88f612047ac8f5b1ec21844b9557db87de4542becc29f1ea60dc47a65463a57a518abebc1ff2fa33d4c1b88f44a7235f149c897d11ea14e46beb8f5f27b23d5c08b810908f645a40109391105a48f4b8192971e895f5e084847b0b5a5f56252882d247a13ccb7e57d19f725f42be9d52f1e8d5f46ba48071014611ec084886110525f2e0848334ae930bfc1808303060e3d3c7a697491ec15f1621b8f5700b210d404a57a19ea20a8c085830729420cb4b6ac2c71e9d16062c084aaad670454a3b8e8d087a0a8c0218eb2ab7305f47a2552989023d82a38c08f01c2115401c918ca2d744e47a68303022a45847ab92f3012e3d2c22e8243053a3d74b81881923f64f0c14351399dbe3d8418f8613052a008c8b54edf8ce23b7c7a294712272))) (q (ReplayFast.packedGroup 6 0xdc0178029011e03d430d85870f2a048c7af95611e8e11c46dec06f0c72193c411cdbd1e9d186e30d8f5f09121f5ebe68f588c37023cbe68f5908fa3d7430d84831eb5186e25c968d0d12168a2c3c21b06ea04d47a381fb0f8a3d34037809f027204dc9728df501ae161c23e847b1eb23d6c30d972a8b0f00dc09b8139043604d47a381fb013e4b943e28f4d00de0dd406b802f0052023c23c80f50b0e3d7c3eb8f5d28ee4bb408c8f491ea24c9474645879bea11fc2448f590c365fa4a8d4375805200bc04780f7240603d424a8f5c843704d47a381fb0f8a3d3409b92e5024600a40178035011e3d841ba80f7240603d47ae84910926123c7ac8f5f1eb6180439685370436220c4119725232e18e4acf8f4e8437480c7ae84931ebe123c7ad8537019a1e5442b81970b0e06bc2d3821b231e3d221bacf612e8604d47a3809f25ca07ec3e28f4d00de5d743bc882724b621648fd803706ea3d7ca4886011eb25cac21788a11eb611347ae8537200e3d5aa48c72d0f8a3d3409b813525ca00d404797250c72567c7a793b321fd0dd6bae8037270e3d647a997370f8a3d34300806f026a3d1c04f92e503f6496c8fd8139026e008401a8df506ba0dd487f828d0db63d3c12195351e961744a48575d8916121cbf75743811e5d0c381817aae8704d409c8137006a37d436d85d70746567ea9882c28f8b1f14acf56b5811e05eaacfc03505255586a888f5aa5cb4b94c048f60aa7710fcbe28e8ca5cb486417f803525c951bea988ec70745322603580790b5211fc901808f1bea2054430875b10524f84a37947d01560fbc24b915d0a6210cc644817b0c1600842679500991301ac2d49203011e322427a81771e8939f62408f5b28de18fc1f08e7ca8e300e4219972b2f9a10bc23c849d1eb63d847af94711e9a094c7a7863f08aa11347468f570b520f8473e922ca8e312747af847928e154260fb92aea8e310d422a844d1d1a3d5c2d483e1008a48b4ab7882b053e207c7a58465049a18fc7a748a188a24dd23f8c4810916121c7ae8f591eb602ac45043bd8e563d240f9835d01ee03647a8831f011e01ec0c281211eaa54b41e183bd0fe2184c3ad949b2ffd22c60ff806d24060614a38948d0eae1d6c408878302da003c00b8fcd1ec238547ac847d11225f842fe88b0a91b480c6fa93e11eae4af40438435087e3d6430c842ea8e307fc036920300060024002804302da3d2c3c68787293e206c2fe88911eb2187c7b08fcd89020c4c40a4fb980de3d3c050875710c20de67aa81ff1e8a07ecbe94377811e05da174c2a12ac10b967ac843505ca18047a68fb924450b967ac83df08fa10d4212923d105a488a033cf571eb20f7c23e8071015610d4901808f09321a9c7b082e51e92019c0398117259e4b547a68f4f1eaa18040fa97a32fc1019e05584990d4e3d841728f491eb23d5c21a808f1bea3a3417485fd0c023d34a4f8317259e3b847a5806729424cfc14a8f4f006a00e4bf6977706ee3d12174c3df08fa01c490193e3084a061440d8f4506f254bc7a68f4706223d5404f975c85cb128c76f845e844b480c11283351eb108967ab85af08aa08947468f61008a064417442258b5e0844901849f08aa18449aa8e8d1eae06449f0875d0f523f341728224a8df480c7ad931f88f612928f1c49f011e0c64bf2801f2a113eb60518fac9ec73d8c7a686b1246e3d427b1c04507be122c21c85fd084a206c3b0923d00e2478c7a88103010e51f41b88f552e5e3d8cbf08f4ea3c710e402292eb1e92023c6fa831723c54bae0808191010d109e2138f6d84063d52213c43f2406122c038830d0142035c430877923121d5c40d931f084e18047a6949f267e3d2c1ae804301124bac7a284fb15264d6a213c0a1061a122c98f80712406496c8fd8779103610fc0478747084e3d149758f4d1eda05ea98fc07124061de440d843f011e17f43a384271e8a05dc0bd834d02725f642e793211e9548fe21b923ea3eb52847a6516781420b1c8fa4e87ab3e108a712c119012d246e9bd802522ce0094a848f512e923b7c7a4810707de3d6c05183e71eae0fc401b808f1bea3d7423d85af088612944b1882910c207cc7a2938528c205f245ad1fb21fd023e7128e8d011e10d445a8f5901e2037448d4e25811e3a1c2248f5c81a34f847ab408f9d0e3d7404788b52fb9023e7aa8e871eba480c71280d1263e3d240478f4d00de07bc187946f1e8a083c9578f5ea8df023c7a6806f1d0e3d7490180d103de0c3c40a87b306c60a3400a8187244103467438f5d2406023c7a6809f01a23d1c105820d1e8a3d547af84f52fe94dc61f39370a63f3a1c7ae9203011e3d340f78edf040e08147468f451e8e51bc7aa809f061e0d8cc029220a407041408492029c4b17f445a8f591c4a3a3422a88b51eb203c42184e259c4a023c90ccf4d061e3d52712c5fd116a3d640788e2526aa3d5a712d8051d0e3d740478f4d00de07bc02293e124321d5c142878310c2027c0078f4702da082c7a248b59d0e3d740478f4d00de07bc45a8f450416083c1038f551e8e3d7c7a4830f013e04247128e8d087e4aba712ce25263d519621b938e9c4b3a1c7ae88b51e8a082c7a3809f03de023c7a6806f040e3d240848f55061e083c7af8435255d22d67438f5d08fa023c7a684f71c4a3d2476f82051d1a) (q (ReplayFast.packedGroup 6 0x11ba10dc029005e023c07b920301ea124c7ae419983323d3401a8f5504360dd49028f51062e08942fe829486eb3d541ba80d11eb2048c0378f4504364d6c3c6881b0f0e06647a6820109f604fc7a3813b00da4b9401a924d2fc2004c7a78429063617f4157829b1ec20dfc380872d137d0dd60688f59024601bc7a2821b26b61e3440d878703323d3410084fb00da4b941ba924d2fc2600a1bac13f1e8e04f46fa92051ea20c5cba985fd0449086e0cc8f4d0c363d44902835d00de3d141008035052e5274149419980de3d149e181991ea203447ac821b1ec218041ba806f1e8a080427d92e502460894aab924c86eb03447ac806f1e8a048c18a8f4f1eaa0d8c3c4935a843706647a8806f1e8a08040688f5909f64b94091831906ea086c157c13f1e8e00dc157421ba78649320ccc1991d1a3b7c10d8f4886bf061c912421b81a23d640378f4502463d541b1935b262a4fba0ccd20500de3d1410080d11eb213ec09f8f4725ca00dc15081990c023d8410d82af8142028c7a78f5b0936193c0d58476843701bc7a292e5040203447ac84fb024651f49124199a7ee2b1c214413f9eaa086c7a8813f1e9a01bc7a283630331086e1578f61027e3d340378f4503f2027c0688f5925ca048c014802f011e0c641ba821b01ea5f9408d811f1d1a3d247ae818508fa4f0c910421b855e3d840378f4503f2027c0688f5900da4b9423c849b094212543bc8f5b1ebe3d7440d83e509f654ec21141998332481409f8f4d0f2e03447ac806f1e8a00a4017808f08f211f407a8f5d023251dc74688931e91066690282af1ec204fc7a6806f1e8a07e40688f5925ca048c01b808f01e60c747aa8f4f06c6086c3cb81990912120c2988f5f1eb611dc34c85a4855f04fc7a6806f1e8a0d7c7a89205055d0d7e1af80d11eb204fc7a6860100de3d1418a8f4f09ee543a1afc0d11eb204fc7a6860100de3d140918029005e023c1af80f7240603d47ae8493091e3d7c4578f5a86bf01bc7a2813f1e9a0abe9e180d10d0a3d62112c0d11eb201bc7a28123005200bc04780f7240603d47ae8493091e3d7c8c58f5a827f00d4112813f240a3b2c7a8413f8326089409f8035055e1e5a09fc0d11eb201bc7a28029005e00d404784790916122423e8f611ebe3d7418f925725da0a6c07a834d023204fc74684cf077a4bea112c35f0bfa1834309822501a23d647b0868589161a123cbc0d11eb21a160378f45013e07e409192e509ee4932112c0d11eb23d84245806f1e8a07e404f806d25ca048c01b8035011e0d7430d8f51240a0a4cb97877124b603cc7a7879110b20664298947b08ee3d6c31f95110d0a4f3c7af40d181a201bc7a2822527863d32112c61904491dbe070918c8c3f01bc7a2802f011e187a112c037044a10ca30fc11f1eaa4b3c1b18f4c844b01bc7a292e5024611e424e849709223d7c7ad8f5d0402028c9018225244a18263b78f44844b01bc7a2849d09ea3d7a068c0d1093a3d7c0378f4508f208042488f5d2406048c97284971eb6028c27a924c81a300dc8c6806f0f2e46243ae82251d1a03447a686091ea211447ae947d240a4f84b858f568c1300d40478609062e187a068c2251d1a1e5c8c4875d0f1647ec21a92e5000e03447a880cd0c1108963cb878d10663b7c229844f1e923d741128f510c12478ca9440d180de1144226947d01a23d72003c2a105d2001c14347979eaa01bc7a2812303fe05b43b7c76f28fa3a323b7cedf030e3d22304c06f1e8a01b497280370ede0c5c18a8f4d1eaa3d3c0ff80a10c12205490193771eb91e263c490fe8edf01bc7a292e5024600dc014802f011e37d407a97e501ee046c7468f49030a07cc0b692212312027c001875d1e8e021c09d813d086a461a30fc7f11ec2187c14a461b862e00d4bfb46098f664d4487f4587a49a0abe1ae829684371e5c3fa87c30f261ecc1248363055e0a1c193933080df00dc30d8f610c121f5c10d861b1ec20c7c7a6806f063a3d3c01080df06323d442c391f706ba5ad2326c23d1e91161e150976880df086c30d8f61063e3d3403781351e8e0c747a7824906323d44902858701e6027c9728123006e1ec43d992430f2220541598199090618e432646098c363d8409c81371bea182230dc21b0c363d4409a8315026e0e8a326c53108ee3d6a30dc61b1e9a3d4c1b896b48c37086c06f80210c360a8491b8e8d11463d6230dc0370c3612042458f5d11423d6230dc06f240a161c09a8f47013e4b9492d87d91eaa186c7468edf23ae3d2230dc587026a3d1c04f92e5043603cc01b808f0c363d6430093b30515186e219918d0bfa10d43b74587826a3da21dfc5fd2e550d9624c8f5a86bf480c7ae835f244e3a321afd2031eba3b7cc058f4884373d5409a8f470246086c2c3879506be128424d95611ebd0d7e10d8139026e37d4304802f0052023c07a85870f2a086c1ba81351e8e07ec3e28f4d024600dc30d919706be3d6c6de91790a6206621afc0370436465cbe68f5906ea04d47a3809f25ca07ec3e28f4d00de04dc09c802f0052023c07a861b0ef2209c92d87c30b0e1fcc3ca8123006a37d41f2864d2b3e1a7c7a7872b0e6a09241df82af0db61efc0cc836506be171433096d28c9b01bc0478df50c72119c29893250db6193441153258e6a16928cbc21b06ea04d47a387c51e9a) (ReplayFast.packedGroup 6 0x2841848e850f6647ec1b2835f01ea11e424e925b1eda3d7a1afcf4f015624941af8f5a86cb3d3c050920300263a3403583191ec23d541bc8fcc86bf182c308865b1ec218fc49342e5b00e3d747a8807d00f2004c746808f25aa411424b8f571eb60b7602282e480fb1ac47ac816700263a347ae9203087e11f403e8f5b257648f4253417386c656e203ec173011e02ac9678f4d1eba3d640098e8d0d4e3d8418887bf053e3d2c03e833b111646d203ec0131d1a1a9c7b08f5d06221efc14f8f4b0d5a37d41248f4f084e3d7c03e872905ce09dc8f696ed2d1901f60098e8d06221efc14f8f4b04923d3c2138f5f08fa10fc90181672f6e3d5c1ef93e300fa51f2124c3152aa105ce7ac816700263a346fa82dd0e461c9c1af87b70d4e1ac47b08f5d04923d3477097c70f62185c1b28f5b09323d7c2138f4f269a05cc36d436580263a3421f9203257648f4416972084930b1423c80131d1a0c443df829f1e960b6c7a7842704920d923dfc0131d1a480c87a47b786760d7a3d8d72f23e20bea342c3771e910d7e0b386a71ec2004c74686b11eba10fc901963f08f201ac037808f0f623d343428f4b1ea60f447a48f5506be07d4b9797eb1e9e5d643ad97e08f63004c746843f08f20c447a983d11e923d540fa874b1eb612647af92230e5a4afc4184685a552527a16ecf591bea0b74b1f86ad0d090b7635682c502ce11e40098e8d1bea1a9c3588f611eba1ca416e82e71e9e3d2c122842706cb4ebc7af863f06c91a169da8f52866b10fc75942e5888a27520b3d80102ce1a9c7b082e51e9a18047ac85fd066a512c7ad848700f2004c746808f24061a1418a92d50682127416d8f5f1e960a7c02187888f2f5fac7a44789889216a4a914685a4061a9c7b082e51e9a18047ac85fd066a512c7ad80131d1a3d3c32691ef1ead193624384452f7d0cd621a82e51e9a059c3538f61062211442268f5d1eae1a14047807925aa3d3c2fe972b1eba023c73e85a70b5e19320b3c2e51e9a17f40098e8d011e1a9c35883371ec23d7418886011eb201e419a844d1eae011434292d502cd1a1624e84971ebe3d6c051861e866b480c04787f10782004c746806b066a512c24e8f5b1ebe028c7aa872d04065b7406b416780263a3421a84511eba480c2408fb925d6059a30fc44d1eae10d40098e8d1eda322219ac07901ea00cc21642e58bfa023c18b94f50d5a0b94b1f83a72f8d0b9699f94a129f9019e8f2829480270b947b080131eb211547e280250129004e0338f512e92494c7ae92031dbe3d2409f8f4508fa07cc0c3843d09ee187c0098a9a85cb019c7a8974924a63d749018edf1e9204fc7a281f300da12041728f59030e0cd427b95be8c3f061c21e861e85cb11547d6845505ca246c7af42e5a4a63d749018481027e3d1403680671ea25d2476f8f4903e616b498d40679dbe3d24bf382e500ce3d82172d2531eba3b7c7a4808f23c61a147ac93911eb5019ebdc93d91eae494c7ae8edf1e9211547ac82e527223d7c0338f5a8d0b126c18c97e48c3f07cc27b8e868c3711f421b934484a73d842508f5f00e2480c23c824b04a63d2c7a783011eda459a2c3d47124210fce24e84330892480c01c83dd07de3d6c23d94a1261a3d3c7408f60877b4cfc08d8f49023e3d741bbcf5306bf0d741b8837306da3d144588f5485133d140ff87b68437122c18392050882086c7a780a106563d3491b82888657110490f8f5506e23d14a3e84f703fe2a6a10dc307240a086ca5092371e990abe228944b278a0fcc3558652844b17442fd421b88820a248fa419987ce3a2a0b3d5031e9104fe0378376827b07dca4a40d19e923a34068813d2ff5034609f808f01a20c64976413f80de00c400f803301563d6c2418f590c221144a8e413d80ee04f2068cf491d1a3d4409f8479011e03d40688f4d02ce0ef49fe8479011e168a0b9c36d1ea5059e7aa83c31d1a04fc0c280cd01aa4e247a58613065644ecb6a413f863e04f67a680d191263d52037c03701a23d6409f8f4700de11e42448483044a3d7a037c13f1e8e01bc7a292e5024600a4017808f03323d7c2c381730c363d8415784a101ea04f47ae9477261204647a48f511d1a061477e413d827a0d7c7a4413d8c3e05cc30d8f61055e06647af821b0b0e04f47a680d11eb201bc7a2806d25ca00a40178edf2d5e10f47468f5126be1a1440c881b23f61d84003816701191a160688f59087a186c7b081991ebe161c250813f1e8e00dcb7e8225844a3d6a30fc61b1ec204f47a681991ebe00a4017835f1e923b7cb578e8d05423d421afc1730c363d8415781991ebe086c2c3806f1e8a4b9409181f306bd186e0b981991ebe161c0378f45027a3d3410d92e501a2186c7ac41738b0e04f47a680d11eb201bc7a292e502e61a1430d8f6082e703cc2c3813d1e9a03447ac806f1e8a048c0649203240a3d747a8861f06320c540b98f611e9e1e2c30088b48d0b161c09e8f4d00de3d149728123063a3d547a781ff06c64b8a30dc6012fea3d522c3c0d11eb201bc27b8f44827b04f42c383171ea248140378f451eaa07fca4e458780de3d140688f5909ee04f418b8f51240a01bc7a28f5503fe0c6c7a780a125ca048c01a8586827b04fc7a3813d006e0084014802f006a37d414982950c1a540223bc4991c4d0dd624c82258aa2)))) (q (q (ReplayFast.packedGroup 6 0x23c90b97eb1e924e2410d8f4a802b004c746804502cd00460078f55027e3d1400c80df01b601bc05080a3000600447a78f5b002a3d2c12697131eae090c0b38757241e094c9c48f4c84a70d8c14342438032037c0098e8d05420a4c7a64167803203dc0098e8d00de023c0b3808528ee1e5a00ac00f027e3d147aa80131d1a0a8c00a8f4d06c6243200ad7fd001f3d5400780151e99086e00c80e10485005600a809f1e8e028c7ad80a11e9e00640708df529423d4c306870306da1b6c2a98d9e802b0d7409f8f4503fe006407b80df00263a340358861102a1d5c91e8249002a086c7a88f5702ce0a8c7a5951929363d642fe861a8493006407b80131d1a01ac7ae9477023e3d249f48f50843704fc7a281ff00263a34035801901ee21843ab80e101b603640378df5094600547a881211ea60db41b9821b1e96090eb59970b1eb1086e1259462802b00640098e8d02361a12007c35d027e3d147aa81ff003203dc07080131d1a01ac10d95991be20a847a58f51023e3d74002c00f10c2205491087570f66001400a93e1010e0a347ab843f0bfa05b69aa8f58801f006408f8f5d027e3d1407b80131d1a02840078f4f02da41148c48f570eba4f8210dc13f0c1105d62d6858882e710d48bd4167808a1114759408d9eb201f6228917a803301f400c8f4d060648140098e8d054204fc1448f54807b1844a42401980fa48140098e8d00d6059c17f831f06363d847a78f55014200647ae8481007a3d6421f827f1e96092c0ba808d0bfa1a0c33f872d0c7e3d7c7ad94671f0648fc7ab408d80263a3403e920502ce0bfc18f8f6106363d3c00c8f5d007a3d6421f827f1e961204050832b1ea500f601e80191eba059c18d8f4f063e3d84079807d240a004c746970b0c323d5ca25864d1eb500f60b3831f1ec201f400c8f5d06363d3c0508f5505fe039490280131d1a10d413f8f4b011a00f40b98f58807b10d4240920500263a3410d85fd243e094c125807700263a34037803d008a00ec7ab840304f5086e1218248811b01f40b382ff06363d3c00c8f5d014205cc7ac8291011905ce0098e8d0c32187c1f98f5e811b004c00c841908bd00660b3831b1e9e0c7c7b0807d240a004c7468173086a09fc7a580191ea6114422b8f591eae3d8c10d401985fe0c7c7b0831b1e9e3d54172843501e648140098e8d00de0c2400c87570fa202348eb8f531e924c14a3e4019814248140098e8d00d6023c3de8805103a2184bf18681040607ec7a4872b1ebe3d1c2db85a105662a742988019233e3d6a184c31f1ec2122c2288f5885cb004c7469205086a0284035806f0c7218fc7ad973b1eae011404487570ebe1f648eb8f531e924c147a281ff10c2122cb198f5884ff010c15180890ebe1f64bf9417382e64adc7ac417382ce0c6c7a780a11eaa0c7c7b082ff00fa48140098e8d00d6122c0b9827f1eb65cec1f491530c725bb4208902900ca496c7a587c328b909fe0b3831b1e9e0c7c7b0817309163d5403e920500263a34035827f065e3d2a148c0131d1a0a8c7a5827f8496519a0b9c0131d1a3d5c21d817302ce0c6c7a7807d064209fc90f8b291e9509fe0098e8d1eae10ec022817302ce0c7c7b0848b06363d3c0508f5505fe01f413f82a31e96086c7a9427fa40a004c7468253afae1dca0b9c167063e3d84245831b1e9e02847aa82ff00fa48140098e8d0bfa183414882531eb609fc7ab804507be10ec0b993f284ff3dc4b9d42539ec23d3c050832100263a34230863f07ca196c0b98b5708763d5ca338f4b05e60b1c59b41738bfa122c90280131d1a01ac037808f05463d2ca338f570876109491e8177102a07fc7a2416780ee01f490280131d1a01ac04781671eba48ac7ad80a304a63d640b9848307ca0a8c3528f4b1ea63d84a4d938906e20c1c2fe8f551e8a07fc40a923d08821092129c1671eba01dc047849101ea00cc30c8451278905ce0b38f5d00ee023c23081731ebe124cb7f80f51e9e1a947b0863f0d4a1aac32b892682e7004c74684410906028c0b38f5d00fa48140098e8d0d4a3d841838f6d0e8e1dcc2fe804329363d2a0b3c07d00263a340478df502e63d6423e81670bfa184c30b860d1ec20c1c121824905463d2c7a9817527120dc4341867f1eaa0db47a286390e5a1b6c0ff8f5f0e963d6c24c854d0c8d092690280131d1a0cd401e8009008a010c4488f571e9620642fc824b0fb24ba413c424388fa004c746843f240a1d5c3b08811106616020b3c1731eb201f419080131d1a023ca4d8f4b00860a8c19a875f0fb25e8414a825329e901f67a8807d300e3d740b38f4d062e05ce30c858682cf601c7ae8f5100fa01e4047824902ce120423d8f611eb60c6405580f482cf3d440b382431e9e0c24c038f5d2406004c746806b06f2028440a87b321fe0d74037808f02e63d52124c2431e9e0c240098e8d300e3d749018f5100fa059c0358479093a125c24f8f5f1eb63d847b6863f014252f2121c0131d1a090c7a9829f1e96601c7ae92031ea201f403c806b011e4b541249045093a125c24f83d11eae3d7c7ad8f611e923d5422280a3062207d49574243b00e3d749018f5100fa01e40b3808f06be4b541728479093a125c24f8f4b1ebe3d6c7b0824301460c447b6827e86bf601c7ae92031ea201f403c816700263a34035808f1e9e) (q (ReplayFast.packedGroup 6 0x1ce4b57873aa0df0104080818b010941b60508301102933a6a688ce90a1628e2822c2bd2dd90dce331832704d20dca66ad4d114d233542908d82a08734c43318bcea05b0ebc574502981c203c411a4fdb8d121cda7e6c5d10db53ee624d846e9f5b38140c68ea3830e3a8a7c1c0a505e53db6181810b2f1a0a84ab44f698e4e12448f34f67878e49bc9304ad995ee146456c4a03abb2280c0a28af69ec708547028ea69ec300dc012815e9ebf16f41038f589ebb1e9c3c38d469eb7158c0de879d0f3246e48e491809eb3415c11a85bc9eaf3d5c0a297889eaf296c0a789ec94b3295432f8a589eab197c69c4f53a86e34aa277d5b30f390c3eb9a84ee86170c3c18590d09ea335e46d84d6daba246fa65fc1f11ad905a62b681688407080c65f432b869a0caa3cbc1f10f2d1836022860c9e9f1bbca5c4f4d875a448a7a5c20927713d263329718910b1c3c4424f478ad2503a767c4831d9d3d1623e94649e770b8c8ec4f3581f25cf2799c33b26453b86071925e9dbf060cb834ecb89e65c12759c1b12df13a3633296ea804f00cc0134e2b8cda38aa201c1c508053a2e332975e9d0f044c8244e858cd65722740c3ab2d4139f6331940085af198c16b4027803e009a715c3ab2b61389e4488c649b43197c6d04df5874a50ca6f8c5992cdd33861f383f109dd33366668ce10afe33626f3c3a52bbd375e13b827b049a5c6a6dfc10f209136f6225936691cb043c472427f8aa209fa6bac06123b535b607d97a69ab7055c0ad80631b91351e0fc97509987017c1f48410997f0c4c94e4c93863a193ca014c898da248023bbc2030e5a1dda5d3cba7088210f421c8f34974f2e9c22384431e752e9e89284491e652d5eac29116965b15c42dd4b298cda5de23f5c7eb06cd2b1e34795129537165c9524a318cda0cec3e195b0945f4d04af3927693f71bdc20f96e893ab05dc096813911c11ed6a8387b509d5249e38095a9069257ca492c5732389246e2b9979282d33724b9d941a82cb05a40b2920c916b1b7cabd48b18e7a1aa41eb48af8dc2513a452c54f2ea505b61d5816c914743dc7d482c921f9226e32f86631761224e6a4851d14d52246448850d1ad9224644885110a3a32fa448ca2f0a0628c2445d2352d46330c529850f1a7d1d1e3a38de71ecd21be0b5836a84bb0b0412e4843a0fe40ec0c28f008e971d2c39d42258cce0892413c7b9054d208e13587d090330e941e9481390de18123f8c04b07fa5ccc05847d1906a1c6c43487e50fa11f5e331826d10ca1f743e8cb2d0bd11f168da800e8f8709dc13d866d25291efe994937e8f7b14444b647b788fa226a3d9c1f304451ec60c693728f5b06349ac479783165c223bec61315191a6e37f85930d361cda3b9c6e7245d1d2e1ea83d32d5e1ce2326c64d16c91d1e0568de7205a0b3482146bb815a0b247ce4685a796463232dc0df274519368448b5c8c8f27ec0a7814514ad18fe08780c281a71a24a8940cd8a52210442188110f4e108c06980cd0445187e24485ab09e6108c58185288c37204c3ac8423019a021a30bc48f08dd161624285ab0b09183622396f7249e4baa305c18d26e647fc9ac4609824e1df22c4c1e900b6079a2c3c06100ba07aa2c0c74d0d76179a28bd2f90735129e3349616884f04bc0d6442580b64cd2201c12f040a06b21fbd3cb085d0fce135962c877b126ca8a43799af236fa172c26b05ca0d6a1bbc37706f23b7414f907c86f30a8c14e8eda86ef41bc76c82a120d90dce5d385e886cb1fb42cd435f8cd20af41d382fa866b0fdc23a432f8cbe52aa195ce0b29fa04d4a50838486371a1c8e143118d1a4e32184c6bb22910a46b1182910dc61ce2172d4c50bd50a46148962285671eb41cd42918dd21b9c3478d74851b00dc0128156850f375c143851d0a4634fa145c0ab0932521a144c72507a50a1e6eb8d831bae145c6a3427f841a5b02129c2531f82063c76142538312060c75742498492595c52942498a2a5622121ca3d14861454525421b875a50a20b6c33b07a5059ea97837e827f556471540d585a64c9c1aa40d18efe0542047c669057a1962046cc932c8a356a03fc3a90dc24f32037c7131149006636b86cf06f9005623f820310c1004e0ad8fda802346b41a0400f875a0f5a003c109277500160029219000e3d2400280d5003203640098e8d011e3d54182952d1ea23d741bb8010800f001400c811b2e923d42002c019000a5f7c0028013002a006409080071eb6003c0464007827e3d140098487090a001a00ac005001e3d6400c80e101be023c08f87f11eba3d8423d8f5b07de4dba007c13f1e8a0064009847d091612247ae9477000f3d840688f5e800b04fc7a2801901ee03840098e8d00d63d540ff80071ea2047c08d8f5d1e9206140078f4d06c637c40028f4a801f001c7a8800f1eaa00460098e8d23e23d2c0218019077a04fc7a2811b1e92061408f8f5d03fe03dc035926b2e5e09547a786172fc21d6ca464007801e004c746800705460a841218f4b04963d32003c01901ee004c746806b027e3d147aa81ff002220543d988610eae003c07080151eae01bc7a683632b320a2c00382490bfa01fc19a816c80df003c0098e8d00de010c7a5824b0032037c149406f801e04fc7a28f5503fe004c746806b003203dc00888610eae00547ab80df00de) (ReplayFast.packedGroup 6 0x1dc03a8279070e007446f88d3118a18b4466807309ee00a481540738056004403c8077212a00a613588e8803b23cc016801d005200440398157075a452c194857104621aac2e1407384f2075c0168011070e01cc47f955e80e7004413c955f00e618d40eb802d00220e1caa44073aabe075c0168011070e00ac03a80730c4a18b4488893d12ee24b40b5826b1d790ca613c81d7005a00441c388f3005200740ae955f11fe1414194862d12d123fe00889bb12d909e6008922704f223ca015c0110056007413d863312c9235e21d90ea916b0f7c1fe40ed87be5b92008c913002203b44be47bd875622d2076c0ed00221ef2076c01111a503ae14e8dde81d31ab49da40dba3aa12d2008c8f3005a01dc03a8011067619b406d8929232224ec36686c7070a0e3a06dc02d0c620eac06d801d0ae6484c5184011802212cc2b888d6802303ac06d801d005603a41c78275127618c407686ad126e38dc00840e9928203a4076c01d0052055c0158275005a18c4356893701da23fc70393b51fd503b601686e1278e4842074c01d005225040ab802b04ea12cc01680ed01d2036c49d8631126e243c47f86e12422510c59683cd0b4a455c3509512928300b406d8029003a08c4908815d018259fa494c02d0756007401593ed2af9245e0a28eb8921f01dc0398fe51d520a847f448fb9ff63ab414f8fe88c1f3bdc84b90d705463c1a0a3c1471f7909e6016801d00ea01cc129802904f204fa1c8c43b21190e0620b80c08653245c4d28941005a00a400e955f04f201dc03a807302d655dc75f42798462055a11ec56b23a901a62b6943c805b322449480eb01d200b413c88fb2b5e3ce4034923705420a8caae406981d600b449480e904f223ecad78f3900ee01d403980691d8204ae75f829d1d7901a6075802d125203a413c88fb2b5e3ce406d823503aa07140d788f31912243c03c807700e601a40958eff1e0a3b4c74b955d06520c9404f81f926161d8c430847d1e1616dc84c412b81d600b449480e904f223ecad78f3901b608d40e281af047a0e0403c807302560a7478b8ed509ee183c1ae8285072218b44db412b81d600b449480e904f223ecad78f390702036c11a81c511e608f4487807900e63bd47768ed109ee0ca4192809f03f204ac31a839106ba4934244847d1df616dc77c48fb991224a407580e900ea01ccaaf892d2f863ce447d829d2acd24b60c78189053e3eea47dc07500e6558a13cc02b047a007413d8279070100b611e8c89070201d4039802b005a23ec7d68f62805b00b4644892900ee01d4039818786ee5d5c0c881872eaa0a7475f48fba04209e63198392805b23cc11e86b10c624844016423d91e632240eb890f01d603a4014801d04f208f405786b1082e3ce447d85c3042a15c40ac8f62847b01cc11e97c304f2105c4c2423d84f2322449480e901b601dc03a8189047a0a84abb955f1c3619b411a8e9d1b2508f664481890322063c1c08075005648dc7df9027204208f41c94279991224a448780eb01b601d40398341125a0c9cbab82791dba0624813427992f209e291bcc891252062403b8075205e40e614f903884f324a4487892d064e036c07583411912075c03a8073003a00ac13c897704d23bb40c4902e92f303a406d8235075215cc1c090b9072508f607480db047a25e411a52278c6a234a644c8d30c6a3222910c3a92b590ba6907875705d1486623e8422a3e314c423750138a62065a785c07900ee01cc78584891e092446316891099130e4c1c0499d8dbe19bc8ad4929933a32244944f6380ea01cc7028ebb03063a9a644c63526912616469890f01d2036c03a8073005200744c2499da50a0e024c2c2352b4a055c0a28f629303171c1724979875e19bc8a5495d8192021a46bc63100590e0646b8381133a14444c247bd83ae1ef21c0c07700ea257464483812bc52576487863522ca25743148979076226024bcc1d700ee25e4a29891092bb18d4809495b8df61c324a7c3b128a524ee03b80731935243e4a7890f0c562572487d21900f201dc49d895b121e42c48498601216d243e4a786312ae6243a4afc4b30d65256e00e802b23e2253a49dc95f00ea486403b837b127619c4373894f0c62243c4ad82851fc6171cb45495f929e18d44af50aba1563bec150909aa433556c1c952118ae249621d0c2c107414836031969aa40b19a4a15942ea407131c8a0520187321b6a8ffc3a52ba21d2a8fdd4a126a53f862ba84f09ef73deca5d4f879f0e06d40d98fe09f0f00140d88f8696272c1457d8583162547de05395b69ef73dec0db81b11ed513462b5857109a147d638f85ba9f1b0b1c7c6476f87ce113c3b74f77813a028c7bb519b813e466a2a6c54d0932367a8f8c63104f5479e23d84a524e202ca8f2c57109e10a1e1438242899f133c266803aa3c71ce42d24adbac822b6a8edc5030a2a2dea897c47d090211ec89751d9890212aa8ebc5c3041216ea8bac4e522e9317e92c84b318bd4716047849b2815470e02e827aa37f12e4359519f9d665a1483751978cd2177c15d8654a3170e9c15e92d8a30315a40a7827085670acc1d14f1981523c628bcc09f2565459e27a8d46a293171c13585ea9b6f59ac6db51258afa15ec66b5123874a0e6a87fd297070943de28c8515177543d6682856915d14226bd88004a0fb))) (q (ReplayFast.packedGroup 6 0x29dc28a8a54a38710044dd51b78ad61ca28dad4a129360bd26dbcdb71b31384e7638e12a36315945b151af81ba5a3a709ce0b0352384a518c3ab1461467637086daa32b1b8426386daa27f2db42848b70a1af0f9c7e250a78b4608342ad416786924d4c0b3946ea1330bd48e182f8a12b02bc90448ff91fe32d26c2d19d09d5335e8e385c29227149466b48939126140c2888a5c90ef21dc6c2852314d521de2848876895f12bc489507d8d361a74815c2291f99409ea7084a12a25408e1a495f31c1540561a494e1070a1654a978177074600d4a9a4ffb8a22140c52a4fcd8ae6244c2de8595095d3f0e1a483a91f7f56a4a97838482a7054c01d4fad874e5b5a72cce59159d23ce4798cac9aff0d146bf4ccb82fe4eb2194c32919953d8e32f96d8999f33342be8583199d3b563508cbc931f05ac4c7493d8462003a488c91127d51a8649e8e9d1daa0e948e68f630d425d9a7b1c6f92d863ce4a02873b128245c410692a31be93ce62b891651e0e0f3478cd5a323993c1ea77935c9dab3a7437c893d13a63b54a7087ed280a3c1c4528f0b06921be43708b61098e578c8d88177070a5d4c1bf4f0b8692083c106946f070922961a486f90dc216548b289d5070a2294a374f07a9de01fa77fc3490cda2ca41d396512a625d9ca508eddabe20e1276ad6b91d393b4e26188e89da30e9438094e11da2544a1c3c6890cca501498886d30d9e0e1c1ce4ed1af0253f2187d141035a109c1874ead8dc2586206dcb290dc215d406d436586ca53aa74ece9d14592126424854081b70ea406d4e9d9c3632ea74bc86310e61f2a6f8cdf10b1e3d6272dd7631ab539662b18cb09ca72b3c2b38cb29c9b08b41139171002206947754e29aeaa38a40c490229c535d5476c4ced8b2a1cea668c9850db528d66768a350a22334270dc511195d379eb3e8509176d33a62ca89d12d5a2d525edd2dd074a269411392a317b5165e2cb873c93a30cfc674432b867e0cdc1158b5513a203d2016c02d0e02382ca70832b0b2a06b26c9c6a90e7933be96e800f1e9a33bc11396e71aeb2d5439c4cefa5ba003c7a6822716aa2504a65873d0d9e124c7a4968299d325b45aa89d09283250439d4ce78a9e06b41a891ae92df246c489859512dd00b62c7802c922715cc4894cdd8dd249a249ec93d1959336e3148cb68023004478c4cd9802247da267c011099d335600891fe999300446ba4cc7802241f2660c0111bcd1d2e008874a8f7f00443df428b80220a2a2ecc0110bb11f1600887c4862300441884cab802248aa644c0112a0131de008979698b70044b4c4c07802258f219cc01106712fc6008922896ab0044a094ad580225aba545c011180d28de008960c9377004495c49b7802250824d2c01119dd261600894e692fb004496a4979802252224bbc01125a525ce00893f484530044114497180224ff24b7c01125d925b600891b481eb004407a44af802212ba01dc011007525a6008913e926f1a2415e893692cb1a24a0582bd0dae1b3c9d4919504fe1cda4a0d45f0e7124f65168505195d24ee80a901909f63f0a49bc1d70e6d24b62c794e0907b130441e4929842a0f22489c01118b524468bd8620921f198c5d948ff8cbe32e2479c569159d23a613588df8b8e234e1a2966d2bb923362308e8a83af4ea40eb8e8c918b0e9c902407380e61c3c65e4881857a429c04740c5818a536402e82248653140c66b407380e61c441948cc719a6141451b432986521be4a02432980e61c441948cab19e90ca603983292c3921766648a8b19d90ca619487fd8b1e4c42039c32900e6510a03cc5d11d1901ce194856d098e13a4031807307520694a5983e9094501ce194856d098e13a4031807310ba1be403c87fd002215b426384e9296a1b841f494e71f9a57aa42ec6f9068101ce194856d098e01cc13c858f17e237c47ac47fd8ab61ebe0d58d5a8e2f004499444a38022577a1a0c58f0e750ca6389871119ba19941a0832919b201cc63b871711021ff442e87af06421acc25188c50786534c98848c591021ff4389871119ba19941a0832919b201cc63b83c7043a2b5403f8cc1239a564a440c71306821ad444c8709239a337a3d7c7130e2233743328341065233640398c7707920874a02931115aa1b4c36795e1070f09fc32943418e261c443448cdc86531c4c3888cdd0d120ca436786d30e261c4466e834101de03cc15f947b006e0aca1a0c01106821c4c4b9873d0b2a03d407b83290dfe10c43888cdd0d9e336c3808c1d0d8e169c0398c7712e225bc33296771d1a4ff48df8ad5227652245aa82851cb6394c7148e4d1cb2122c109831326350d06389871119ba0ca4367940b00e603841a08f4886531c4c19441d78bba5c72039c7110e2601cc0eb858f19ba5014008807303ae163c389871119ba164c2ca92dd074a1b4c89182bf01ea08cc8db41d78e26075c3888cdd00e60e1c36986cf0e6a541413f9482870f1c4c0eb83298e22501466e41d780e64b741d285970b32075c03c427999d233520ebc011236a1a2433283d7253e1aca03cc71119ce1c44669850b146d01de6568075829e2b3a039c073005a1cf4acb87110d12339c3d78cf480e71c44389931119b900b639d86c70da21cf41d2941d297e15ac44085548057163c2de40298cd21ca200ed45702ed00460158011005a) (q (ReplayFast.packedGroup 6 0x55147924b0196022d1e290850714d12c0653e850f1b05107675b841c95c34e14a42864095a755fc21b8f20950b1ee415448999132342252cd1d726d128862b884f109664d0c62f91d723d128766c685111509283e292850d14c526366868511148923d65528563178922662b18adc85b31c6493b832705b1223e6a0856915f90996263826507d2156a407c56315c11e266e4814107f250fc75c474988fe1e2235fcc3d184d198618f87388b031c2444b889910ca1602015c56b0055137e35f84de85f702a405282fa8c4f548478045db8b9619cc30244d58cda5322262d39512ee5df407a436ba96a2632132c4c71aa6406a00dc01b04ca28742888c5084cb006c52485230a3a1494288801b0dd61c1c6c08d4519a647dc38488970fba0994a618b0084cb0e34a6081411fc2116c129401b84ca006c5084265803614446144249a88637240a083f92021006e3758709112e1f7400d82490e221c1c50786612d12099426c94c084cb006c1248707141e09943758709112e1f7460789f684cb006c12484c506d61bac384889f1006147429185110e222f4c69f8aed0cc2085493494db0aba158c13244c5898a1b7c124801b096a147428886eb0e12225c3ee92ec898b1bac124801b0a2214745e98a6517ee2db21b5c51d003609243758bad0e12225c3ee8b4680370dac00d8631143d0f8e4ee85631481006e1b5801b14890dae12485110a4a148c1b583e30dd61c2444b87dd098a2b4c2b8912c898b18c41b543e38dd61c445f194d10cc2101c25a92691b922bec2b18d7086d735f42888d0d0dd60d14994434793be140c4f0426594a237c4449424984920dac2ed8a210dd61c2444b87dd068a530400d8aef04ca5b8451e42658e0e23d44ef862709aa533c4f4401b8dd61c2444b87dd29822e2c02688950fce0d14b8f88750e22197c2e49441228e09949848f812d12223c1a3856307c61d2400d84c5101e14341fe4a218dd61c2444b88650ae20d1475c814109e20fe4a728a451326287e51f850d1459176e1b5870704921bac38488970fba176cb2f8e792dc21c4452985672d1218c452c45db8dd608e4383838d143e176c391872713ba290c5c5821d2b9a27d412f9070922f197c522436b8492245c288851d0dd60dac5764917922e149428882490dd61c2444b87dd144218c4569d4c315a528862b886eb0e12225c3ee8ca5228e0fe4b0484f0922f148c12486eb0e12225c3ee94c315c10dae1a2891684930dac51086eb0e12225c3ee94c1035e0d14b1788950fce5c7c9848a450dbe105c1245309809a1c2444b88750e221724a20914704ca223c09483e326ae4d62510c5752612176e3758709112e1f7443287112982050427894d10bb6101c26e436b94422ca428e85110dd61c2444f8803112a1f9c44b87dd068a58bca608183031a0dac1e4829d16d935f629185110dd61c2444b87dd10ca1c446be94c10282176a510c70716522882994c709112e1c442e49147111e0fe499453458fba4cd6135962e85b306e413382d8a4df15c49374b47981e2d1a994c4bd02c14c9e04b952129d25b12992c571282d41c68388321053a0bd4b97907ea6474cfc54686b2a62b4cfc14c8a8d2c2936de1508db6a61715c45845309875e348a982c65b12e54bb65e994c32eea2bb46a0866b2ced3dfe2b489dc994b2bf4a618a62833705e40bd813703352b267bf8ade944f2b24b108a2719494b661f884e8a3b303e496c41a7805e069a8bac10b23b10c2635a830882eb11fc0ba4825849620923dbc1010f6d22061d3888087d70fac8ba4f4b823a3d2a7bbc09f1eed05960368164a5d31c44a06521780d6485a4d2c3ad13494b9603695be8f1304143c452e381de5ada96cc04b27410cbe388832e86131c5418446bb86421aea2c2c1f70b0918260c78608a5ab041cbf1400783ee001a0bac1f702e9209601188248fa70c043e94c77aef631da543c6692f15295e52b8a86a5a7043cbb54c8d8cc63232603d5d1180d43de102897295932b244f3821f1619176e32f94e50bb60fe42ae84f097ab509c87b851f17a94b3e292850d14cd348e33688ae92f725ec6914d4987f628f2194c3290a1a14646a445dba4d21ba437594150a46284a26ec5db09b946c68d88b5ca49b28f42888cf8a3ef05e493184cb11c1414e9268ae293b7276c56d856319f53dfe2af8ae095cb5ecc5724f7595ce15a468147ef87861fba6dbc3032e45282e5058db698d31bac3738c6889470eac33691f71e65069e1d380370042301c25182b5034e03d26b4cf7f1ad23dd482952a99ac233fa8e3d2a919fd18f631e8d229aaf355c8e352bf985a159461352bb871e0f4a95ccab70ace30b2959caeb0ad2341a562cc7d0ad22b12957cb630ace2a5a954c56915c51dde2468776a54b309c2b48ab6a53b2d742b48a96a50b087493b4cef867633ba938d1f705e949be3708b08a4bf043c17c52579766198465c4ce7841a339a926c5631a31490e49294232cfd48fe292851914a948de11884b4a45703bc9ef5229a05217020acd13502b10ce619c823307560f5a913c05d00c207b2902c6932a2546b62b991aca3b70d248bf46458c8a15e4b9c513fa3b644fa8ffc0df242547de9a782f89ff70c5cba94d438e025154763901499db1c046764a659ff65e1c6a04a5794ca350c2888a5694cb14742818a64a38f) (ReplayFast.packedGroup 6 0xe9c8fd9454925b24b44ed4ba18c6232ba56cc41f14fb2abc78b8ef4912b53f470594a11129287e383828693f718c41984895abe20dea448d7ab2e4e155a303d035252e0dea20dd15525d90cc650f85251c350b46383814c854b49347958503147d05363188e2680eb01d4383932880eb18c4448863100e9031608b82fc80eb031403a8707029a38ac799833b2a425cbc1c78c9a829b05342848b5e829b30845b140c598f203141908623029a147c28482a504ce2eda152c2a51fc632da0a6c0c50c464cfc03a833f0cd631e4610814d0e12225c3ee82d12d0217441128a7d01321ac46168c0f177644045fe40c5984231e431180c505a3333416886b50dce1bac95c8ad885a31c2444b87dd181e383c95c86bd24d1053637386eb18c5050e1d28386818b188c63c8c21018a379c311866b1842147c2929681155a2e8449a8bfd0ba2089437583451e623f8c0a0814d0286225ca2187dd2bfa58bc32982610ce2106a062c2670c0e147c92b83311602031484882d11f11181e6168d252cf2303a20dc285112a1f9c44e88710c0e27ec20d936a999b2f1c28f80731ca65a245cd4c7998422d4428f8b628b7f27442df85951b2531d636f94ec984301d433586df0ae253b25eac22b19992dde35985c323ae2bae119831095b35a24631851f18411cbe0a28a00880b097411242cf8e4e0bf203ac01b044a01d412eca8700be0d7a03ac6230036199c2e882250c622c04383838b07f25e5436f825d2cf6469c16784052c3601d43978bd518ea2b161338b8a8e5f08f42b585131fbe016464d4075a53a1c2444b87dd106e01d4af78b510a322dda289c6b12caa335a202c7fd2c390b3e12e8707003618c411284052c361cbc63c95e917aa144c63a95ef17160ec4167472f84ba006c3188225080a4d0c8d396c929b2199c2e88b010e0e0e2c36f95fd27061cbc5758c9b01320454773834307322b146c88ad895d74a74af78b6a8e5f006c3338225268657f49c1825d0ba24b3433884052c364a9431891a72d925364580870707160fe436f8709112e22543ee8837228601d464d8099022a3b9c2e083990af236443978aea80eb1c645ae851900ea58da12ec25d16b718c4a6844058d124b3212ec01b044a102c20286670ba218c453e8b010e0e0e2cbca86df130a09744b486db2ca61b8c384889522862d6c3fe8cd096b718c411292a526864b3420e8b2d193619c4344943916b53f7e7ef8a37099e0e5c2ad53438d4e4b32668c4c70e0a33423a8c7131a410b3e16787509dbb3b74a9853298c62552a12ecb0104b93b9e3828ee6a61352841cd52eda7b250d404c52cda85a199c95286b32c7e5452952c6a522a650b26e0c66317392b963318b2a958b4984af7889515ca4a749528ac50fce3702961c6a5174d49ee8df80f4a25b481c89651e98e4a1acc2598636a25b468417c5101850a1f52845c49509261cf22cbc96d0d46165a78bcaaf1e0a0a7478b4e978d121bfc31589118bae244249bce972b351a6615e908b126d1a5e34c869701e915962b28bc0a1db4cfc00744c58cda1312875c68f0c564b0a859c66529453f4657485631a3d362e6c58d629e6f1b543294e8d8cc6343212bc2972e5e095c7464eb7a27e2e3c5c084ff16e9051e142816b028d29ee6c0851114f52d5e79b8eb716ad1916322967490bb3e0442e4f738e020dfc94b873a8cc33dcc7e880048537198414d508b8d9e3a32838ca8700b60d7a7f3d0891fcd3b9e95e8ee6a0230c4432a4e779cee34ca7efc03b08da1efa51ac6631549283e3838a0f14693da622d84e89d2b1ba43738d86994f1adcb124b11842a06f24d7c663178d087e65389af043e2c426d8cf13237d2eaeb248d3695971c3c3898db09457198c5d549af9456329c5654391935e422c222839094fb512c9a586528e8f03cc14d41818e8e060474a49ed94fa27b23dac2070f693d0e7b484308fd705e412947318de21cc43f588b89e7f3d0c21e84491e7d3d0e7a1844122653f7667f86631781243e4878cb49f9f5cc417a4f819f02358c1fd8d309f030fec6824f518cc62912653c217042a329a53eca7d043a28aa797d03f08823afa796c5671a2d285e2838a169b5349ec6d44f2b8a3a49326bcd6950aad0de66bc83791ea215ec6cb443b8876431278aca11050a291a784c6af0b853c0e2208e9a854b22743dd83310549354e6a98e9299a73c0c669843b088a4482781d11f1e5610fc88e43318662306277cc28513d139e674d8e9308763dcc0028e7903663f3a75bc445087e440273ccfdd08763f7a6f8cea9053a3aaa6c1c4e90e4617ea6bec5750819175633585d50bf5354e7bd829f1ad1334e79684371e5d2c06b97877d2dd92a3e6698f0094e729a45398583151d09e613c94d1160135162b891909a83062481d4d3f9e0a10e47814d099a123c2422390ea9a1311242218f0299d700942174cd3a1be10fc87147178caa195c055871685870cdc1619122999f49ac1eb415980c60562666c23316a932962068ba698bf17e45d34c3da2b64b325d6d0b1087e42ca3eac7d51e1210f478247d5888211248764331850a32da042c3310faa021246bc8d717592fde06f80ef046d2f8e77a8ef9086e3bca5d6cbad1e112f4e6678ccd224a33aa5d6cf03086e3c1246bc8d7088a10fc87448d791ae43b25abcf15086e3c5a569cb5715a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x589c6198309245e37042f6c343281117962f280b304be2e2c00d86650166097c12d8dc10bda1cbe18d8c308bdb02cc12f8fe3112e1f741d3835b115e1ad22f2c5e50166097c12d865f171630ca2f2c0b30cca17947b88e8b0d0e09dc19d926d056e46fc655822b25451796059825f04b602cc12f8b8b0166097c6188dc11fc6281444b86b52b29165e0308581a676055a1a0c46129b902ce4fd80b3131906ae2b58b08816706ac05985972ee2179495797710b0233a41fc814100d25a7c1a045e581665dd42cb81ab150e36945e385670b0233a41fc814100d21cba2cbc0b30cbe29ec0d5866301662a1c63789ae868349a43748b5e816706ac2b886e10b2e27ec05985ed0bca5dd43b2870106821e2458488f48ecb34542888a4c8bdb02cc0d585970bda2a1c3b247898b0227146744765aeea2f4438083410e5f2f0c3748afe8bdb165c4fd8a870bd902ce0d585710dc227ec05985e52eea49bcaf797991655179658495ec81671b940d580b3150e1e22059c1ab005a1c6433185e5150e28ac930889f1006225c3ee879b14021cbc10a979f06b6070c7b383c904de03f405983b30ec917965438da483571794af481ab106e197c621977119d2136c5ae4837abf2340a2f2c5970e0e179441b892d256520de0d5870715b620dcbb88ce9029e2d7241bc65f191d17960d585e50e32329a2f2d261112e20dc3ee95ef0cbe340c2f28ae68357165c0d597751ab21ade1a494088357165c4fd81ab069250242f68da52eea33a40a78bc08bdb034c73b41ab8b2e27ecaf78663069250240d58ae48bcb053c1ad85e52c6d165e35b8597005a1c1c1c5801b04d65dc42f68a8720e21ad47f54e138a6245725e2c6651ee25cbc74b46b7967a1bac0168a9700361c2444b87dd2eea5b845958a8716b91ad655b814f184d16062c086b70d6a52b257fd77511ea2bfc5e24e0f8e1e1d326d2d7751549357e825904908bd32467bf8a3c8f13498444b886519221e24a214d59978215a45524ce9ab421ad435e8eb899234984af788970fae23d2634c4eb1b0a5d142744bdb8bc62eaa132c56d04c9203e2af880e962b158458a4b718942393259dc3972f010ce606c83389093158c424477786261dda55ec1092a11128e19d84a293a33b4470549a58e023f0a4b7d4b712dd0e1e0fc919a834315b472d9442805b068401683870d23409ca8980d317b50e1e0168707070e0cec7954387805a1a441c384b491635dc4bba8b2a870f1a440d0802d075a0e1a348c1a1005a52dc3489513204e33b44d2469193f6068401687070d2252dc1d68ce911611a46a5b8690916308c41d688b127ad1a463f689d08b2f09ac5c5402d834200b47998e2b056a4a8cbc189730d22422c936402d805a165c0d089fb074a0e1caf697712eea2ccc2848b2e93a31cf42c9859512da47a495d45ed9dce17b46e04597834227ec016859729c2544c38083a529fa382cbc086e11aad165e4fd802d03420e94a718707070e1fb4af68df513a2165c6ab49d198d2369493445978dc24b741d281a90ada5d9c2cb838f051100b638381a1074a1fb496e802d157a2744078838f1ca52af61c7881883432cec0d08b6b13f634cc7aa977084871b848f341a19abe06846488abd0676498444b870701b625d45b8852304852dc643296571ab252045b84d5f9922068455e89fb01b6355a543c2bd150e0974838802500d2338c36b965099c7023c8e2846e992332440d087071e6638ac0b6838f056a382c951918f21ed32460d08f33192238aa653d771253a57ba648c33b0cda1c1c15a816d071e382c95188e5040a08cc4b9802127ba57140d68b090b1a1b2c2aa4a058dc2281259dc1a1067625d253dcc9114f5168ebb685a2957b0cec49e4a058cd235120d0c9fb0342281473b97752ee22cea184c309194e49a2502c1a113f628146718abd18de2f1a671c571157a1b8459583a51f7e5dc2502c1a113f62af4848977113f628147ee41ab9fba5e7c0a78aa4834327ec6998f5113f6338c38181ab13f64d0c2ba86e1075a47540d041ab97921c0c930889710961f74372870f206a357c9348b6520a6383c1a1919529fa382c0d585d71c25357e38187192bda2b942eb8e8b08c2383c3618343232a382c6af8d18a06b4bb45b241a1a9fa382c0d093bc99c73d444fd8bc92692338c9a6903501b5338e7a889fb17924d2493088970fba1b94387935124d22d94829826719c54d465728ae304ce0d6c0a28a44a69b27ec7ef534993f62d949769343a68657bc3b592a8a68758e47ee52eda4c2225c3ee86e50e1e471c9348fdd15c6099caf25035846248427efc7070c6d3d464fd8f319ea23cc481a8fde9e6327ec7a88f3117a1479e2ba91d49e6327ec7988f5196ca3d448f352cda98a562a8fdc6ad1d59479e6358ac518092f46bba8bd0a203008c667509196ca40d655e8b2a9fbf2cecbba8b949f7f4754af64f31a4c2225c3ee8f309ea3498444b87dd1792303c6174f319dce5dc2510cdc914413cae1d692ba9dcf4cd46e04e53a5ba0f54115896c95cb2b945b24e1b806a06b26f3cf511401364e68c866317893226a5a84c7191136461d494549a4b464c0084cd7a5224a5c2de4cd186923efa666c0ff23cd31e68c98b54984315b45ddc1ab04c9244e48985110a1a28ea489c91314d52ede2e886670cb20ef4b7649db8e02) (q (ReplayFast.packedGroup 6 0xe9415e833b1e66462c84c9321125a0174128824f0f7e4714a9f4ad7925a338a569d773089210f477a499d9dda1104852494fae96454c2dd48d7822a4582382c62f0c6227ec65d46178e1249843738cf28be70e4c569443f887e18bc318954b0cd62afc237861720e217ca30bc43f157e11d423780f10c5e18c4aa5866b044a42242f981ad234e22bc13c45f3a11256a221fc0790c5e18c4311866b176e097c2fc843f0be647b430b846f01c24bd41c7944b15a657045a88c19196e49e465e45f38c5e0e3c21f8bb70c5e18c4aa5816d003617cc9a7904485b71a9c16d96ec8be710fc0b6801b0c5e18c4aa580dd01c211bc01b83a7057a2c5a21fcbb70bf201e43118631289618bc21f80e108de492c55f833d071e17cc3528fac8be718bc0b682c50c62552c2f9904b208917ce5698c2319ee31ec56b87df07623db221fcbb70be617e403c87050c5e18c4aa58623289602ac33592f5269e253c8f6861708ea11bc07980f1093640449468061133a1acca4b8cbb087e235c5608b1d050a2a824cecad31975253e5db863125ea17e403c8623289618bc4ce838b21ee2b4c6118cf716b231ec4a78cf0a1ef18c4317954b269e1ac48c58472933b18bc318954b0cd6501c251833b07564a8c32795c50d66267494f4bb78c5e18c4aa5866b2bf6089412e8bb6a13b107465d4bb78cd657ec11280790c5e5454070916101e20fa44fd8705176e0084031817d071e094c525508981c203cc1d29630976f03840798cc12c611c1631786312a96188c33586df211257ec2e882252a2a2edc07891410e0a4802848cc9b13fd42262f99071211200dc0d680dd269e4114a9e8258a08b0e9c3359045057a1a9c17c508999c611d2838d1ed25b6574c237505d8c6209e2829c3890dfa0e4a51cc98507451676b55855680f3414ca0286f900f24c44344866b0c6228e4126859d0d660b6c8f682752e3a30ec2c7961c8b3b414c51c85f90c62501437c931109321b442ce85b309d2389a2ced64b0b3a3724b0e4a39a0a61744344905d0c62501437c80790fda1c0498884992e5602ac33586df0bf627eca8a97b70b32163c838896d12fa1ac41c5811b083a05ec09f8a38a0e3501437c87ed0e0244ec83894ed071541c664d9070a1073aec689507196b22e042838b8ea0bb18c4335905d0bf645549ec86b2a0bb48c499786b2a0a71b7c12c84992d4e59642a28b089edb3c7c884910d21f23db486d4cf599e233dc3398cf4a0730c7c3099752975f01c405184831029247e181829d123d2d360f681e9025e5cb2593cb27169a099c5d750339fda05fc81950358c6a53a25ebc45b2ca52dce5b98bd691632ca46c685e32bda22c26d5cb2904ed36a641b801a9b1b1b8462ec3a923cd2e266d58c5d050a2e22505cda9141636323e5c2770c624d94aa582768f8f1f1c3e5502fa85e1b5c047502384da4e7a802d36128cd0ca619496969fb311ec9164fbd900a401a549c783102213ec2448a9312893b9e02280872f1a04048414ec1ad2645f26d4ca0b1b513af60bc817b004203748b44ebb9d823aec75e829d1e2e13dc75f4ebd9dea13dc75e4ebb955e0a8c15095749d4f0824acb4ea3831e55940c48fbc9c0b38147518183031a3aea751ce051d463a9a760cee709ee40bc81c8ec09fa7288c5304fc382f25aac010803715913efe3428ba695a308545684f878d5247327c1d19327f53be677c89d89eff4e14218975b24513de63368f669ee75cbc99f82f29ecf481c06280969eab025c7a8c1192e013cee06f939c9e5b2e9c38583f69e3710f478d4ee79e2e4292768ca8d2399051e60c8b51159e32b465b8147195d3936142816b1f7910fe7498e4d087e3a6a75cc431085e03847ec4e978dfa1c32741caff085d1cde9c294850e6d0d361a691bc9af315bc6bc48ab915652921bec6d106f939de86f848921c9396e10d82869ca75d6c2189485213910de3308e9b086e39367c3905d1f0e3de47e94da5a61a47326cfc66108723a6a670cce107a935fe146951e9ab3497c93848258cd65ca441282948ddf1bbcb3a97152b852bee10a8afa97bb0a54b49806693b71fb44ed41c3a376070a44ac8950e06408a55acbdd029e2ad2653c6650ae21b846534ce1a5a20f4a653c4b324224f1c5bb4c6f8cc65112618c26d2da125be1358c3086971b641a5834d1b0a13ac4b78156986309b459b4bd1800a4224166900493e309b413589f095ff0a346704aeb806a0d2c7b94ae7aa1a11d256dc57502aa4834bb0437d8db20df2564c41109d92ab6331826d2c4915962b28bc6955742fc860843f17c528c638093529457344c20f8d34940b3a0c865480f9592203c79649c58e02059a45ad79111691a56bc286590d2a367a34fc0ef01e21a7a4d7c0a91f0525be8e18c5a927b46349ba849d27ad0cce49e833312dd24b601c95ca85830b0454542ef85de599241bc515106e0cec3838f2a906f178c3c4c27700591dce331826d22890b061608c068ecb0e3c0b6472f900a4b5a375c6eb0abe158c55646eb97de159c555425b9aaa096a28ac5e30a2917b61158aea8a2b14542f646878a1228fa2f6c0b304be2e2c059825f2eea006c5ce872f0bda1dca28ac5150bcb1bac6bf80b28a2b1794059825f185a4ae4b138c330eca3dc4745868704ee3cec93685151462309c0128c3b0c2d1d9612f8c310dce) (ReplayFast.packedGroup 6 0x7dc430448b8232044c7cb811d20fe2a5486e8f01007e111c9758191091641840d991d8956b11448c3448b8eae047c86981191e0201ac0898f97013a047483f848b15334b5486d448b8916121c86f950b21c12a5608f90d3060e0464780806b02263e5c01f809d023a41fc07b842b21be122c22092eb0eae25cc4304a73908626969418ffc92e707c40f9896da0c254bc81d493b905242123b5d5e7268118f638090ff2b2d15962b291b104ce3594af4863d24424afa31ec5650c7a25b48d883271aca57a438c8c0f0fc21f341d481a51a5e0e7a31ec63d0aba57a41d6876b26ba57da3b5c6650aca0b1425a95e88acb24ec2b2855d2bd2511cafb863d9aca57a43b5883713f618f249dd5e91aca48846b2893b2bee1594af4855d003623160d288c492db5974641493b8aca57a42ae9446912b0e3c6704883953205144fb483d8022478a41dc3af23a91306260814f2be91fe63808d91134a501476341a7834e03d40d682b51dd5070e2b381452986085c0e144df9076137a3fbc9731c551dce25a92a303925c42299c70f0a651d26080920a85df0bbc13b4681994a1a821dec6f50dda31c217dc6310c46185c92b926684df09bc38382fb165a389a137c2fb0b7615cc59685c104de4854340807705f609bc2e08b2d242a1a041de8cac8d031fcc3a443bd8b8216ec39182fb04de48541de856b0ae615743938b2d0d021dcc3f9c5f908191dce3a4862f19691d2601e92c28d03097c2f1868107f601cc567918104ee23fc35382bd1ab11a062f1840d04be056c90a90171d621124658883d06b51226560814f18890ef65968d0505f62faa137c489077a34c459682fb09120ef442e840d04de2da41358393215d09be2dd8573165a1704119815b1eae025c7f79019202e3ac4135826f0e910ef617d83bd195e0bec35391f50b8216ec01e83bd0d0218a4596840d0ad615cc39387230ee6056c3f9868d0fee3aec3268a9516a6053c49d47f7a6461bf45ee47f38d421a7c7898b51046a47745468eba8ee7081caf88bf902ed1a0699685c0877b170417d803d165a10341de44898c5e2cb4b3d8623261a0bec2dd85730e4e1c8c2e086a7197612246df96c92696235c17e8b6915a63c5c13387d5087a2ad414e90088ba72da41338bce891317042dd872305f632ec2fd85d31f8a0ef69968ba685f7170459685bb0ae61a041de877302b602cc2b587270e4612243f982fb0d4e0bf46ac86350c561154087831d294225cc97f822b0726094c84847f38b7615ac2e08b2d0ae61a041de848922ba1a9c31f863102b602cc2d3863508aa3d5c59c80051fd23fd47fb8ea91fe63fbc04e8b6913362f3c0818fd906463fb400a882889131dcc318815b01661c9c391863508be3d5c08a904b22d21a9c010802505fa3c442378b391f923fdc2448ff28ee718c40ad80b30ce2038424f868b205218d46af8e2b1eae1a9c0028b391a622f3c69b8fe9059224da244c5371a3d0ef62dd856b077a17042b98dbf165a056c34080b3086a1c9c39185a70d4e18c417e863517ae06647ab8b391fe23fa47fa8ff71d523fcc24481032fa91a0635385bb0ae61c9c3918b2d0b8218c449682770c5652a46ac824d04f6015cbe6845e8ca347c40cb4181830211e65e88fe68773008c9db437986f2110421e8ee486f342342248ee2867f14c42cd4203811a12d20c2d0b721fa0b347d4408dade6173c13b802d030a53f415f8e0b074a199419f864f07720d24bd7896d0352034c23c808d2de6173c13b91dd07822ce43288203219e1a0445783788d03056c7ab8ff88ca338ec85687290a9657c41e89073217a11bc146903314e50ee63598bf107ad080e31c835d0772080a23cd7af074a5db454e896d24f50ee6189848d256a1cb4aed4203862618e41ae8e450e52152caf8903703fe0ee43fb87f90406122c8ae90c684070c4c1a4867f077e1a020c2c08d29fa0cfc32786512de6173c13b80d30cca382c1d2834923ba18e41e0835d01c203c423c8f49092e1264235802d112a57c40d68b3907a200848b4818506f2433c10190bc811b53f419f864f0ca25bcc2e7827701a6199415f82ab06925ebc70583a523ba18e41e0835d0ed6067475687c508f23d2424b8499091e0c8401693d715962ce40468b170fe6080c86790cd0ee641ea3f9d073217a42ec3b9c5ad18021dcc6da420386261a0444187f30772080c0fa90788d030c4c340867f0e5a17f486393090c02426a58bd497039238dca7647c58f8a08b611680f4867f0d24bd78e0b067e067458b868b062225b47a64b179d16199458b8652867f3a2c19f8b178d9e2c5a19fc3a529fa0d2474593092de6173c13b8665057e5ebc70591dd0ca61a2c19f81a92ece25b407a83d7022a056c0168b391eae3f947548fe905422da219fc3a506923a2c98496f30b9e034cbd791dd067e0e9434594fd057e382c66c96e2830b09dc457815b005a292c7ab8b391f763f5c0c28ea8867f09dc19f92fb07ae17b408a802d06f22da459c90aa8b9f19941a497af074a47742e893290b9e194c35383d70bda41722e7c3a52892382c2a596f3157e4a6c1a491410b9e4c2421f4b3996722eda601c5470b352ede5c982671805222615c84b48de31c6c89e9268880b366c20243678de20d9c8e88888963b0a14607832724c92c5e1d287bf86924c24668424f8cca))) (q (ReplayFast.packedGroup 6 0x6442d48b53a6f643924d2cb531e02139c8718191116a437c86e8dc9152a0024bc6876110663f644d24b5383220004b634b038002110c22490dd1e02018c0494007801254e4003918920fe351c2019060916b139c871843d03222a64657419189ce438c2698435032243746e48b5321be2a6445a8b031f2d2d4e00484551e025e343b08833152a3f648ae90e0960706446e490dd086a139c87184d300122c0c86f84551e025e343ae8845152a14a2581c19121ba10d427390e309a6002420c8f4508be205c42285290b5e16a483f90e504120754bb74191886a139c87184d30012100422d844d1e02437c0c88f97247641fc2d78a9914c106460048f350ec220cc0c884f720764a44be5907e8323002479a875d108a1d5c3c188430a5243842d785a920fe43949488375032240ea45acf45009622d2578c47f0b52487254cc4f309ee439494c903a952b16bc2d4907f23464392539d2ab1e0126968bd90e092f3000495548ebaf1a0f84475875889cf139c6e4800912da459451f8a430a12292a4b6c0090b3629d4872493ba52e4392273c45709cd223691d8f968a5b2c0c29644e7800236f486f84e700c60024724964b1e764fec65590e521c213cc17894991f2e210c0498f009087110408f41919a8e418208fd2e11e690026004907f023e0642415c6a921a51f2eb2582368f6f10ac86f476f858a0b343e59092823f047c871872f88ba0032256d27320fd122e0ad8157026613a208fc11f240e047c004907f091648ec7fe448b831e3c0208fc11f21ba002483f800122c206460c88f00836703fcbe480b0823f047c780800920fe06460c78ffd2522350208fcf970002025c22a8e8f21bd043e240847f21ce2b548724009800206447808009207605fc9558ffc801300240c68ffc801b000404b400983223c040008886800f13dc3db40038b5e064496592ea8003047c871800121be11f40038f9700123c04087907f0222434c5f8800d25d6000c86d806b25aa24ea006c11f21c6000486f847d000e3e5c0048f01021e41fc3b088332109000600090dd01c24dc2000c0091e02001c7cb810f20fe064408f90e30b5e0444869800117e200347738761106645d47ec90e721c20fbc3089386800f002478080dd095a001c86e80d901c2000406f81b320fe25e486980091e022fc408f90e31e6a4a043ab8761058a0b3416488051066424c86892b12806439c31c864f22724382003c0d901c2000406f81b320fe25e486980091e022fc42458007250112b66a0818f1349122e0048f011a82063c7fe80dd250506ce0048f01007e00045f8811f21c616bc97587590ec249144198bf1023e438c07b80dd11b202c42528ffd08f62f72004c00117e2047c87180f701ba043408a8f9720fe16bc00490dd091606bc0db81b31ffa41845a9842721c214c423d872f200d122e0868f97023e438c00490dd022a41fc2d78bf101ee55043b68323906612b2004c0090ede437a004c11f21c611f408a907f021a3e5c0008bf101ba5f2c416882b247a207c92288d91ffa0c8c004842309ee122a191c10d1f2e045483f88d91ffa03dc06e80b1064606bc414c1b30a62109c830432381ee037446c80b11d9e2faa00ac5f9193500360868f0121be2fc407b8045010e1d5c3b08833023e438c087907f0222434c23e807117e203dcb9084ab21c2169c13f9061013e2a62000c11f21c643942d48000800f0b1416682c921264344032901c8003047c87190e508fe2fc400090df000e3e5c00a907f022a046c78090d3007e20a4870800d199a0c8cab74829822a3c0401f811b21a620a408f90e308fe2fc407b84a52ade20ac64d9245111a0b141648a9483174a4481d4015813a01c408f90e317e22af40c58f01022e00520c5c11f21c611fc5f880f7031620b4252418b80f608445f880dd031520a6873882921a6045c780811b20fe2fc408f90e301ba488c416818b8eb6062a414c09d00e2047c871847f17e203dc1839175105221848bc820112d9001e00090df21ca047c871847f17e203dc255810f20fe04347808071023e438c23f8bf101ee20a40038111002b210c8694001a1ca000408f90e308fe2fc406e8015105a20ac3ad92451086434c088811b022e3e5c83f8f0111b229cc79a4843860a436a00acbf1023e438c07b84a48003047c87190e508fe00047cb810d0222043c8698af11e0201ac83f811f21c611fc5f880f71052001e0039179002a210a003c06b105a20a43ad80070006021a578cbf1023e2bc48714001823e438c872847f17e203dc04e8001207601b4100915e8003047c87190e508fe03dc000907f022a3c040358bf922f20056a979060801b3c04035809d023e438c23f8bf101ee1294414801521b5000604e811f21c6439423f8bf101be2fe4402800700d600040068f01022e434c60090e1199a119416282cd059218e4849940321a130060358f0108aa45ea5fccbf1023e438c07b92d697e3047c87180e1086a110c21e90dd26c6437a5f5cffd17bb2d4c8704bd1886a00f25dbc447088243740cc90de96a706bc0d99061025e3c3208fc11f162f1a948734acbaa7a4182024d28100920b141649093152b324c868448ba50640ea0c5cf351086062c4d2411f952a437408f90d3060e0464780806b02263e5c01f809d023a41fc07b844725d61d5c24590e5091a) (q (ReplayFast.packedGroup 6 0x11c004818b21ca16a423f921d1e02457402c844f1d3d062e240817307ce00040c584ad80123cd48ae83750a6207ec8304481a1c601247fe804721be10f423e81b2883302740248ffd001200040928201244a56f417f878519b2491446c907e83f701247fe81b5024e1d5c3c78197832e07ec86d41df80923ff40d881270012077c9ac8f0103f243721c0c0491ffa1e4c9954323a2ba437a11fc0090632434c0af90da83f30fa402c84591d99077e0248ffd03e21ec487181012dee182487290dd2df6454c86f853108821e5a0eac53122a505d6bed90de82bf041c97341339d9647f49ac410f80923ff4004820f0412083481d907f20c206c43d9404baf1a4ab47ec4049800e012c099903b025a043c871815f047e3c0402481de82bf15c494885c2821f057c86f849102ea46340af90df021e012c00383f102c23d820bac4b3000d04ce0af90df1c92075401b8131026605d48718491156905d64bc8f0103aa057c86f810f21ba39240ba84810c3a439a0eac10f21ba00040ea8435088e22d20eac04b03aa41840fc83231e0201540ab4323a0fe043c86e804b000e169c004816f0eba1ea465f93191f2d07e60258007000207e487285b721c649cc7808049146507e60ea9061000e169c004800109ea459c3c69189108e1d7429484d314e6012c0048f3503bf58147cb41d5821e012c0ea84031b92056a0eac1d521ca13d40af90df021e437402580070b4e0024000907f0b82077c780816f0eba211429484d302b5077e02a93a483ab043c02580070a9e05840ad416f808a4baa0afc10f21ba012c00385a7001210e40af84d30ae213a4099816f207613dcba0884110221e0c54996fd1a8e439456590e082df001c0af8571021e13a409984d321ba0f7c21c8009252241fc30f893a82bf043c86e84390096002400093991f2e057c870816f207608fc78091d91e6a210c3ab84f3100a4a448728ecf20fe083c414416f82be4384000804b27323e5c08790dd0872002427b811f14e5057e000804b27323e5c0af90e30832001c2d3800903aa40ec27b816f1cee16dc83f81df2efe41820efcf5d197d075608790dd0872012c004823f1e023cd43ab88111d964394b7a832282df012c08790dd0872001c2d3800909ee4e3c40b9189108a351c2979061016604bc86c415f821e437421c80070b4e000423e80ff02ea1294780882d110e48f4b81903a821f012c004810f21be05bc8718e871f2e057c87081d51e022a6442141d582de07520afc16f21c6043c86f91551e0211040b790e322aa3c040258e871f2e043c86f806300123cd43ab875d0f061ea442281df09a6057c096812f2076418427b8d4683bf012c00385a700125d04294903b09e604b494890e52a7a077a0b7c10f21be012c0048001087a05bc416875b27323e5c79a8a7282df043c86f843d08fa25e40b78f0083bf418465f907e82df001c2d381050949048e22d8cae821f018c000810f1e02113c049410f821e10ac871410f83be3e5c09180498012112479a876110661d743d48759248a03e402580070b4e129423f848108f6439487390e12a7a02ac024906121a632fc087907e8247012c0008a3307ce1134096903b025e41840fc81330262048c00385a7001239244d2816f0f0e46243d3875d197e41fc9248f011e6a11248718491230d078635890d283bf0004025939882eb001c2d3800902e9012e724800700963e5c000805b070106568aa8f0083174a4c780404b800e062c0ca818b20fe0784780804b21ba001c07c81af0b4e002421590df08823cd40ef875c832b15cc2e1418b83c206bc0e290610316065478080f90ec651d20f0c4ad0ed2438c003804b21ba078400081af0b4e002410885c10ede437c21e847d076e221c81d43b783e61ecc27b83b70f451dbe227937c8ed3012c273d15521b9108e873830721a5078607f81d5a2aa438a025c04b01f203ec2568f00809700040ea903b00960784191d061000e169c00484471e6a1d743d48cbf252241fa0f0c8871e01012e0e2907f009606bc00385a7001202c43b481df8f5225cc11141d5809606bc00385a7001207540e2907f27161eca0ead061009606bc5ff80b0832b1e3c0ca4191896645ea0b8cf3501f24942003cb03035e001c2738435001205c47cb845d0d623c04869876f115905c6581800700b651b40f08e4903bd001e0c8817121ba018cbda903b21c60c8c2d7907f03aa43940b890dd09ce10d4004842321be13dc22d8f01000e54e48c48d4720c21544870811f111920be25080f4884705c486e844d09cd0ede40887830846005c0b743238012290a0eac19103aa40ec096817123a643720eac4f516a6438a0b8d0e309ce10d40048001064643942d4847f03aa41fc0b8903b110e3c040bad78d0ec220cc916417183ee042423f85a909ea20bc0ba8009094a20b497290db0f0e0edc0b8482f8212215c41784a483ab0c8c87290e303aa40ec27a8b538b52002453041d58002081c44381d486470c8c83f927300020c8c83f820921c6075678081d5046d0c8e19189791e010c8e87185af0212139c21a80092f1a0c8c3b04a33a7323e5a0eac009035e07545194b038322056a519d3b11f2d22d6b638f0089cf064444540158c6e1ac400a41918012139c8718191160622d451949a589ea2d4a45ac8b521be26941f384e721c6) (ReplayFast.packedGroup 6 0x3e5c06480491ffa06dc07d812321ba436c18981f521ca01f487080a32df6437c0388771248a48c425493f082a3048c86e90e5000239240a8843501a2438c249942302de3a1a0a8d0db062607d403e90e1014601247fe81511e0201ac020810102e747cc97541518246437486d831321ca0004724876f21be01c40a890e30926508c743845902df0ebc3369159097505460fa807d21c2028c0048001021216bc9058133835e4122091d0db062607d403e90e1014601247fe800909b603fc780812300da002c81d8e1f1f2e04cc09ac07d21c20f840248ffd009e00241fe8807101a20143c0846302a214c40d781b12be24182091c07d21c2028c86d81f5062603fc78080491ffa048c0998f9701f638bc3b84133886a5482091c07d21c2028c86d81f5062603fc7808123021203ec87190591f2d048e03e90e1014607d418983e100923ff426d804f102a202c1fe40ff80d6111c08091f302dd034621a8443087a4374066d37d21bd03260248ffd036e005a060c809103e401c1ff85310bc61a842cd40ada14e166a03ec049015a3e5c03e80530192030486e844f0315030606881af01920fbc24b80cd20c2030487281fd00923ff4093800926b21dec3c7865081a302b47cb807d00a6000490940c9815a3e5c03e80530002484c06090e521be13cc03e80491ffa03348308127001206bc09990dd03f2438c068812280fb030487280ad1f2e11847248f01032203fc081810121c6434c83f807d2726437c22080c903ba076c35740c989e601247fe80091d0e02cc86e84db0a5a3b2a060c49900923ff40669061024e02b47cb8009000204d486e817301860304b3981af004a3c049ac860908de1dec064853126f105ce0248ffd026a43740278499019a4184093809f015a3e5c0048001058a05cc012805300ba11bcb468f01212614c431c806b088e1e5c83f828b05fe0adc868824505621f043ad87452f1a0f7c19690e282e704d486e849900923ff40669061024e02b47cb80090002484c0d793590ef61e3c0cf907f03ba05cc9258531032d067e0248ffd019a4184093800926b21dfc1c04173875e39240144135815a3e5c0008e4927a65edcb93883b209103360568f97000205cc87280cd035e4f6ca9e40cd819a438c0b990e509321544a8a90dd00923ff40048135207604949ac877b10225c0c191413582e6439410681352c264eaa0b9c0cd21c602b47cb80090b5205cc0cf81c720fe07dc08482230f5620cc0689222833f02b47cb8461019a438c82580fe82e702b47cb8461019a438c07f81af209503fe7808105032103360568f9708c20004724848f01fe43940b9854b019a06bc825921323563c040c880250206040423890d320fe19a49e382eb22b608ea066c1730aa6392400080ad1f2e03fc87280cd033e08148258e8720fe3c0430690dc819b05cc2a58049288600040568f971ffa32ac06691ab1d0e4d3c86e80b309b62bd40bac3a72f3903360b98e49000202b47cb80ff21ca123c0558461038e068c83f81f7019a11c40ba8f01020206420bac63905fe014cb39803b058a0adc120919721a20ac46ae823e819b16ac0248ffd00120f741f483ef21ba437c26d843909e603320b9ce49000202b47cb80ff21ca123c0248ffd00125bbca8a915d08de071c86e90df07ba41fc26d84390c3d03fe0558551041a0dd423996ef004a17740e880c10cd2502c8ac869724a902b60248ffd000202b402380ff20fe03ec0db8175002e43940b990610aa208348a98cab21ba136c0da903b1996169c13f41b58aa2123cb7a924b07520afc9f281d7153905ce07f907f00923ff40db8017024e07c41c0877f0f5a077c86e87a522a61e4480940ff80923ff400480ff1e0203e40b990df08823cd41df9061036a18240fd801703aa43721dfc0ff08c20efc872855122e6118407f83bf21ca1544780817321be110424c80f921c6005c0d796f522e219fc81d417388c203fc1df90e51e020fbc0b984ac81ff11dc1f7915108ee125c0248ffd21c6005c0d781b520c214bc81d80ff2a16439207fc0ff08fe13d420c461d80024a4a23bc00d086a117486f80491ffa0024871801701fe06bc0da90610a5e40ec33f847721ca16a430e467f8012169c30e90e50aa254f401b971c8c3b11f454992d68a5f0814b7a916d026a5d942dd417588c20efc0248ffd001203ec0fb81b70b56005c11181f90f4e437491e8ecb02e90efe78080f9032343840248ffd1e020104004819115e2438a0c8c0491ffa3c0402080090002123c0c884bb086a021c3ab88110f06207476f903b08ae123c0248ffd0012437426d8ecb21be58cc8ae9443077e41fc2d58a52877f18e4055800125fe0bfc34690e7091a0efc33f432d80fa437a0c8cf01065a01247fe80410012437422380870eae2044765819121bd0cb6780852f2126002400086b10d4a434c64d90e702060c1c883875f0fb2486c1968f97058a4f4a297c4570092000403285f90962120420697a526c225a427544a9a1260b3486986b1002d120625d81b38ae210320c5c3e91d3e4572068c43d02e6437a00bd0e301fe01247fe80470012062c86e844309b655043f88767002e03420c5d0e301fe01247fe8047000212041f3818b21c211ec05881b30eda10d422488331e0212a402c87750b52563c872418b89020f9c87180491ffa)))) (q (q (ReplayFast.packedGroup 6 0x5bf4005907f00020824026801121a2032406590db019a41840d68021006e0e9460340cd878219c403e90e11c9614e499886f506c241a2064c1af019a032483040cd835e002c83f80491ffa029c0e38ad51f2e434c02380fd016103260049468809b437c03e90e107ca120c81d80bd085201b43c2881f08ca172c767878b0fea5bf421a805300923ff409280710146000472590e70cea17fc31d867325ea424c0268743048e032429a90608197002c066907e819301c403e90e1014601247fe812507ca01343a1800b20fe436c0ff80c9019603369cd843d21c5032e0248ffd009a4914005907f035e071c7cb8263016903261e083ba80db40ec0248ffd001201b205ec0491ffa002440b918900db5e3c86d4053a076437c03e90e100923ff40048f01008202f4029806d2df9014e05e80491ffa3c04020903b024a01f487090df07ca120c03880a3001210d454786a521ce014c8728201128a4db43c2878d0482207c40d8465085218e4a6b8675244a040c07c90d31f2e0b7ca264053801641fc0008052817b40ec27b90de80db205c40d91890ec22574ade40538b6e4fea005c05301923e5c036800b00d6189a005c00b00a6438c2d6810900fa438424281f701464c6c02980c91f2e02f486e806d0016438c2d6810900fa438424281f70012032c06690d721ce0c1c18690d321a23b240d78922819b01b402980c91f2e437c0669521151d033603e90e107ca48f402990e301a24862065c0530016438c2d6810900fa4384416916e817b01b402980c91f2e002c87185ad00fa4384004804b0c4d01b6005805321c616b4084807d21c212140248ffd086a01b486e804f07c21294416880b2de101b603690df086a014c0648f970016438c2d681f700923ff4000844f1e0204cc05e406d886a01f487083e50016014c87185ad02121214252882d01a248f490c4053819601f4870806d21ba002c24281f7014601247fe800101fe3c0406b9061014e03ec029820b021e32bc21c90df092203d479d806d21ba01f487080491ffa002c06b906101f6028c24281f7019603fc7808053019a14c4af883a9042241649f240fb80fa4384051806d21ba002c24281f7019603fc78080491ffa136c1f08009086a114c30f90de819b01f487080a300da4374005848503ee032c07f8f0100923ff426d85ab001203ec4208123086a0334294412380923ff403e90e1001601b486e80d720c2028c24281f7019603fc78083e100a6043c2c28855103e118a087ce4909e6516c86f849126ea10c41f8946081f701f4870806d21ba002c24283e1100a118a06bc127036214dc3d68eb51d650346279800a819b114c27990de81971ac4352842280db002c0fb80491ffa002403680d7207603ecb67878723121e9c3ae80cd019608848aa8f0101a241ba066c00b01ae40ec07d80491ffa0494066843500fa438424281f7014600249128efd0202434cbdd8f0081f713ec3db40d7819a10d4036807d21c2002c24281f7014601247fe80091c924554780806b0082040406b9061041610ac08790df0a620f94af883a901f6485c3a48baf0af648f421485fd002a0bc43178d7c821f03348aa8f0101ae4184080806b00da01f4870800b090a07dc05180090856437c091841f021e1d2492d857f10b21a9434190e68247455406b9061021e01f487083e522aa3c04080806b001612140fb80a3175e1dc43bc923d103e216c21484670b1619cc58b410f841603ee053800105fe03d424a90e7060e078206bcf01020201247fe806b00da01f4870800b090a07dc05180090a6e467c75987950f1e035c3d1822101a30c940f040cd80da033483080a701a2082c0ca807d21c2002c24281f700923ff4004800100d6010408080870eae1d744088805027a1ea417f822301ea125424890e721be0f94b7e973f0af619d423340d1801601247fe80092076455478080410202021c3ab8a930f6d0336005807d21c201247fe85370f2e065205ec04125d6493c93f406d80923ff40d781b71d0e3e5a005c07d21c24394005848308f6437c871806d2df64372036c07d21c2002c24190df090e439c5e880491ffa01b4780804125d61d6440484db07c20ff2036c07d21c2002c24190df08f6438c24390e708a600f2029c0491ffa136c004903b024a548470f8f9680174394005805301a2438a029c0cd21ce002c5db8f0109ce0334873800b086a10e401e90de8017033487390db03ea439403e90e1014601247fe800100163c04020810125d605bc3ae830506161ea4869801101f6043c1068f970b5e418416f90e303621824a1190dc8017033487390db017a002c029830521a61ac40248ffd21ca0334873800121b602f400580530616004410690610362049c107903b03ea002487185af0c160edc86e876f21bd002e87280491ffa01b400580712076437c3b790dd09b604d205ec109020e048a029d0e5019a439c25090db03ea01f487080a300923ff4000925b10c21f643d180fb1f2e02940298151035e06c405e9061058a083407a8319263a434a0a8c1f500fa438405188610f4600240af93730247434c35490e281f707d40248ffd001206dc064815f1055033686d81f500fa438405180491ffa0c4c09190dd02a23e5c02380fb019203340ca816f80d605ca066c12321ba439421a816f1e021104066416f82a2) (q (ReplayFast.packedGroup 6 0x1d40ad8f57201634ea03cc079024a19ac1e6815f0d66048ca24415f8dbe19ac8ad4135ace242d2093c6730309049640c80798cd61b7cb3b866b00f21acc4fd92530b6e12c48df86230cb608d466c82070e7a196c1c980bb19360dec5cc8aa1169e27fc3ef8b4481770a64a50958280f327ec33586df2cee188c02e869300f204541c980bb0baa0a5409240bb8c4618c49a5807909720e4c08a909c80f3188c02e866b046a1654676838d0e761b3c2fd91610efa049202ec631001a19acaa58db10d3e08d2006c16f026a003461d8132801b174409a8079024e00947a4846f285a1a940069317024616ea006c5d1026a05bc0328025024e3d24237942d0d4a057c0b9862f00f2188c02b806100ba097c318843129f2170435281210ce24ca4bca85e30af200346bd817b195e02ec5df417b96ae0e4421b8cd307862b320b9c5d1026a05bc032862f024e188c02b86311e9210c40b9817b0d4a53e42f98cba82f705cc09a862f024e188c2e8816f00ca4ca402b806100ba00943188f4908621b7cb76942d08de08f465d8ae9072e39e203cc68900f250b20b9c13502de0194030862f0c6205cc2dc84f11c4d05ce33585d1026a05bc3178057024e18c43118f4908625e5435985ed029a32ea0b7c1350c5e18c42e8866b0bf6102c713415f826a09cc20241358c62025409a40bb9b9a2d445678617113e200c44e88710f76258c6398cbd12ce32dc193964f24ee35ec05d82a912520ecc10c8abd2b02440a09ac1350e0905362fc85f2826b049c3358135029a05462dc85b504de1aca0a6c135024e17447a497950dbe47540a890570b761a94b76815f19b20534ac385572036133c1268e84829b1a94a16814d2dd9057e0a885bb0d4a0afcb764151826a18bc09386310c4617447a484312f2a19ac2db8b770726107209ac1270c4604d42e186a52dda5284a1684b90b7a18bc31885d11e9210c4bca866b02a211b42c880f529be057c2fc840f13f6510c5b49283030e3aec534415f8ba24a342fd41518d4a50b4b7686df23aa05362e8866b254a11bc2fd82e1157d04f61c981d8826b15c4099c62f0299049eb23866b0dbe049c19d86230d4e4c1c1d2823d087d049eb23866b0ba21a9ca05963f024e15ac28941278ba219ac2379515157e0b6c2fd412599362da2091c5b504dd047e69a8b81083e2d62087cba3164a09b45a041059b4e2e541338c0481ff2c7c58c8ac12cc62a8207ed5bb074503ee59c8e36809327c402440f98ade2c2436694d481af498cb55819a81a307a42c4946c819b54845a640cb8ce224da064c05b025e072c0ab40c1850a002205ed63f241225f205dc4210b9a180a05ac6ad26b902c605d82f881233ca415090fc81175b6c7944087acc23d9a03ec389001101c62b788c480db516cb9b859c80a7514443587e506aa1af43e8404fa50605dc09c84ec809b11348f7404b888e1124851859f21510126504826713f9011e2b980b2802f1b9c1de400d841a0dd4188942c8013002400b8f01001610d40248ffd0082003402390dd0896438c08280870ec220cc03e972121c1011e005843500923ff400b8f010082003403e90e10012136c475845121c5002e006800b20fe0004026918d07e2012c8718047009e439410485b700a608da023c04721ba005c2238f00809f012c871800d009a463401280491ffa005c780800b20fe0024724804f29fe3cd40818f9721a64f24a3692c1272e385a027ccaf00fa4384242804721ba0f840248ffd002e3c0402080090eae1d64402880907fe118c2f185830d4228ea025c07d21c2011c86e83e100923ff400b8f010082002408284452f1a012cac087570eb2169c2f1880501821a84803912521c9013602390dd002e3c04006807d21c20024248849d21c64394222978d009632bc3ab857b1f79011e00683e7231a3f148f7800d093a439400b8f010856438c08290e70bfa01ac03e90e101461ddc86d4017801a1874006845500923ff486e872f21c6136c2218cad21ba01f4870872f21c6110c0248ffd009e136c4108531001a479454a8cb2801b01247fe8009009a01b4006801722aa43747f084db149d005e78080170882437a00bc0491ffa0104006806d009a01f487090df07ca01c4005907f01460024724811f2dfa186c7cb881b038e1d84830808b29fe049c081874321a60984960909300ba0bb2006c017086a0034547401780da002c83f81af002e3e5c87180470162041404840b180fa438402690df2dfa206c3b0806d001641fc0d780171f2e011c0248ffd001253fc048d1eb1e010136026806d808e002c83f8207000208d40bd952f1c15013602390df09e643940268021252d0136005907f008e081c024804d02f60df474b87551c4d014e02487551115013686f84f321ca0134005907f008e081c029817b2a5e0df45188d7912d9014e0d7800b20fe011c10380490ae616dc0bd8177002e117c1be80371f2e13ac9698414809b002c83f93bf008f437c81d84f700a601247fe903b024a01f487090df07ca120c038800b20fe028c05e96fd00da1e1440f92451d9e11942988639009a439429b9061012206bc0e38f97008e02c407e80b50e86434c1628241055a51348684091801641fc1028435012206b2026d0df00fa43841f28483207602f4214806d0f0a207c23285cb1d9e14c43c587f5248a) (ReplayFast.packedGroup 6 0x1b3c0cf80b304be575a0cfc7191a6614548a3819f1192372a159c2ad056600048e342b3855a049415942b1855a049415889fb111e0ace38c80b31eea4acc12f839485631b84a5a9443098e372403183f90802101c0598c210076332412886e31a1a1c6428a9147033e23246c742adaa56148c34342838af62c2a139ca7d1d76149c42088112dfa183a095c2751d4609cc0c1812a84eb23ec6f882a305423f92139cea32ac5098e308937b0c8109861bb8ebb1fa5095676c818f1fad091e1a296cb0762555414e8366838f19b413b411f823e071c81442458b8e2ab211fc565106908f60a08ce88477171c99a826b298d088e3b5964e8443122c278416f94021b7498586dd082e05ba0ecc92d085d05be3148a2d0bc60884206866d0dba505c1d3856b02de07648298389032a01e20eccf7f03b1088651689f50dba19b41d591b721aa35244ee8a3d029e082e135835b05ca137c3f1420190ca09ac75241fd827e326c4fa41fb87963c220fcc063051a055ca7d85f1226907d631a89f516a2143c5af41f1a40a51e20cdc4c71b9206940cd40fd958e03f20f0c7132301077e13b90b083bb18d45a841dbacd2076a08fc205023d05c601f817081630ebc05841db8cc6408a0ebd21f1ee504de3708d44801704dc00541d18ac255b20e5c36b0ac904b60968cd6836b1c0480a41b184622dc20cfc6e11911066e2b58890832f0ebc262419586da4c220c8c0dd0671062e12f86f0830b010c174891e82f74c840d641739b76319a0b7d6611ef105a65d68eee82bf3674668414d84be02ca09ec26b064e1f5c54241398a0a33f2099c7af288504963fe858f0ad61cec36882590aa9048e7ab851515dd047e0e39304821353847858c790e7103f61d587010f7d039e7f092430969038eaf183491dae04e431e40998726271203ac08d106d00c61d391da8057101c2b8899300c2122a00cc1e507ad003637b84c080030064000802b0019005618f94f4801b27ec3178631197627ec3178623145627ec3178d3b001a27ec3178d37000215ac36f8b090c4627ec3178d3500ea172c339860310e222ec4368875000215ac00a800d229e191200ac001098e04ca000c133000200642b885bc80170dbc0bc40018002165400680e30c461a7c33586df00161acc2d98b08801718bc00085952652006407192a30c46003434f820f041a03bc3189385002a5a9c35889fb1a6a475c5b48c8b1a2615c44128cbb083e423c89990f120d6413c568912f02120a0c14283868003188c31893850c5e005400092fb258e4b244fd8d351a2632ec20f91331e7e110c04c91288003188c31780e300620034335859312ee002c3598b550e6a0ce4000839315d64c34303407986923b72000c01b07162a340008d35186a0a145b4400b8062038c31786230c624e1400a800d0dbe16cc02e86a52e22006c61a838b00f234d488d800b050a047a071c62f01c627ec2bc8c8b1a3e188c69a800d1a261bcc8a794590cd61b7c2618b691a6e2f3c2e985cb064e59dc7e88ae901ce0d6c0a28a4a81cf1f843ed87cd23921b1416a853d06860aac6e840e5a58e4b2435940e38c5e0034335932900321b7ca7c94ed074a0cdc6b6820d035a049401a944c80671c9c1eb403181ce038c06c80a9014e00342d28031296e128c6fa40318c6218bc311801f006200cc6d7827501c900ce3178e99074e1b7c07384170c6200cc3118433003e02a433588af22b23f3c09189a1195e140c4b54015802a039c07185a50ce202a405380fc81cb039401882950066039c8c680d9003e024c4fd89cf137a24ac56c897e802b27ec31780150032170c318857118c90056358801482474cbc62f40158ce219ac36f86b30b6653b4338866b0d66188c3178631001a0064091838b003634d400a85952eb601e4005860121f6421c64583c3221501e6311913b052e00d412a82b2802b19c4335862f0c460034091801b07161acc258863119ea169400d8d350af203bc14c975b00f2494c00a81d8824719c433586b30b661b7c58486710cd61acc02e84b125ee19c433591bf0c5e18c4359805d0962188c2bc800d01ea0834107975b2b0602ec8a69403083627ec69a8cf5210601e65cb8b990dde2e0202ec595240a25c200cc0790c5e0e4c03c866b0c4600642fc805d0b7216d413786b32e5200342b985710c6248543178122824b1c9c1cd839f06a25d92091c11b046a056c103825306f6006c525407980ba16e433585b504de1acc00c85730ae218c490a85f90c5e003493683d102b61cf403c8cbb1eae403203cc5710aba244c8828d0a80bb19ac63a805d0d4a16dc00c8631242a17e4311862f001a19ac36f962b2cee47b49e2873d027a18c40398cbb00f20bec0b48e5880bb58ac00c866b02461acc9818631242a18bc006805d23da3f141c9814d197628c400d405d8cd6048c35986230c5e017203cd3290c6201e2091c0190c5e512417393291c1101e647982fb19750066317801880eb1bb43798d96803301e4945801900f24ca470483a700f21b7c03a811b00324ca411a82090e7a081c3358631012e1ca4457804702b63d5c129900b1946296a03ac6a700f10066318801900f2046c8b083cf02be08c433586df0e5222bc02396c91eae32ec80784491d5d006603c83cf0dbe19ac118811b0c4617ecb9486cf0d4e006445791570e7e))) (q (ReplayFast.packedGroup 6 0x99c1ad80010fc2449c62642db8ae247742538c5105ce0d6c3f088692b360b6a173c57123ba09ac16dc7bd18990b562b88d0f05a20d146578083050a0d64000819a857f594ca7484f08567063413a419b84d6066a129c63504a50a26903934705f9094e1d686dd05124754a23923704a50a46317840c851315d42b9888a81cf0eb436e91d52f364c9ca238289081a53ec073428985e22e9a129c3ad26ba1ab4007421b85fa015c6eb4135875a47742b98231124a079c929945b1c09049ebad8d08816b03045be4007816a1c34368895b22ca477431a862f0512049c44584ed09d23724129952511520a34393859b085e0ab464d80070d6210745e94127826a0a24135862f016a049c38686d104360584148815b04ee3faa144c635016a1c343688b5113ea146c287852116da05845bd41358c5e18d465a813516fa143c4fa41358c5e18d465a80b5026a049c38686d112b60acc10d816105220a240ad82bf2eb64032159c62f0c6a32d48ee82b3189a143c50c42b38c6a02d409a870d0da2256c8ee82850012222cae382ac816b18bc05a8635196a256c8f782b3026a05b415fc277057e298c5be94f317c90afe13b841f0a1e012485840b582da0e941e991dd057e18d48b282b312b647bc2f18277021e049c1d280b50d6215745698c2518de2e6a168c3ab2f390afe1a281350b8e0fe4093835705ca1f8443485e70bd6097c2f1895b0c6a0acc5a891ef083a2b941d5979d135638ac6be811d20910ace1d282b284a75ee412942b79a7e111c22090e8856310bc21880390e8d094e27684e92492529209ac62f0e1a1b4412982b1056e049c4ad916523ba04d41628277057e31b46e18105068a198c71c91ce857f31bc69642b78aba13a42b2413584a6256c09a8b8d16fe18d42838b50826b256c8ee813502da2e9209ac253024e256c15f826b2c161f84434959b026a27245fe8db9049e129a09ac95b22ca0b442858a89057e09ac0939595116e0b4427f82b104a6256c3868f4f02da09dc5ec82b702690b464ad8d0e857f094c4ad8d871b66141c31a8cb4856f37248bb42b184a6049c4ad91dd07f205b431a862f05620adc5f3850717790ade0b6862f23ba256c093825307f20ac431a85ef196a141c6c342b198c636cc5fe834504da596a003c007216a0a7c79342538e1a1b441298571043618d43178c6885231b74b88866d13560cec0a842538512086c0ad895b23ba0a441ec86b10b825cdc129429183ca094a144c6352f72025c7aa82332949049e144812712b634040a58a468513049c38681410da2256c8ee84eb09da1c9c31a862f05665cd40bc825384a6291a093c2910e1a1b4c4ad91dd024e0a2415b82b116d90ade317863505221c340a086d112b6477427584ed0e4e5cd45eb8179055a0024129828513e90ace9ec88d707b50a26148870d02821b444ad91dd051213ac2768727055a002414286350c5e5cd45eb87eb13e90ac614282b100110a2614481af024e0a4438686d312b647741588009050a220a158d13b22450a26093870d02821b444ad91dd05620acc15b877d22760a5c99f82ad004600d41ec8289261e0eac923871709d62a9c579867311450ade159829100120a1454b42b3824e0a4438681410da2256c8ee83ad04361d5467e82ad00120a1428589f68563049c38681410da24594158821b0eaa33f42858a5c8563049c148870d02821b444ad916523ba2bdc55184eb050a1c9c00482ada67e0f4a093d16509a6049c0a582b3055a0ac2159d16514d50ac60a5812722ca13fc53f42ad8436280a093c2ad0436134c148895b23ba1b740a7814b13ea0a14004877d2276487c14b933f004600d41ec8289261e0f4c38b9191248e27ac09389d6855b134c31a888a852318bc31a81410e1a1b448ee829109da5cd45eb817904a62842148d1dd184e47740a58a130c6a47742808c1884932bfc8c6423d8d620bca0cfc00104ed066e1338be483175934693410982120924000818b033e04240cd8a1d047a57ba0c5c109031609265ad84dc831704241588109033e000411e87110336062c0a686f0847b245c2888d0c8317062c000819f0e220424148819b06665de400d865d19da49a466e8e95136a0afa0c5c001033e1c44084819b1642062c05992690dd23a544da907c833f042453d8001033d0426084823d0a22292211ecd11021308f432f8da90492066caf788770e025ea408442a58e020e9cad4945529c208346928738847b197c148819b18860fe411e91e4852309240cd8a51191e1c4c1688a650cbe49a441182910dd214745b642918e0e237471382872bde49a444986b90dd21b9c5278a5728761a6c34e902b068d09261528dc92886099409781a51ab5067e6c485111505066e15282ad0492066c0cf424985220924156819f0e320cc41598511131234442e482b707f223248a38d0f0dca41f468a42bf8d3a12ba15bcfe102820fcc5af42b3949228fc2e486e9228e0fe47f0814107e627d2148c9fb1319092612482ad00024aa2124c249188e35dc2818d508493493426b85610522451a0cfc19f1132067c28883e2833f067c12492cf197109260cf871905661724124814d2b4d092615681250e0e092419442b3855a067c158c001141d067e15681250aba0ac437482b30dc252d4a2184c71b92050403183f90802101c0598bbb1992) (q (ReplayFast.packedGroup 6 0x2a0450c828521e504ce2d58a0481d32c3c024821715210346acb80bf8dba001c05f8723006615b48c9813729f200cc05f856d2af2166a05fc0070dba03a401980bf098e48ac2cd84c923ba04cc9c4829301a20ee42784133806602fc263859b23261324265813b05a204ca09dc127026a4774b9b81dd01a23aec95584f0826b0c2c9bd40d1824e4774b9b81dd17ae034475d8ed10c4a18b434e9361052504ce13b92a70bf213c2068c44d26f502fe0038077024e4774b9b81dd09d23614275828d02ae0ee405f82650ab6129c24c92db01a204cc15f8c6926c62c0475d41338c5a0c2c14b8f691d75034636e83cb23a902fe27584e900661b748bb863503f101de2a78d852c2213aa019c0330ae201dc0688133026a02fc2a7842709d504d603b803301a204cc2b886350b7a08ac000830e81a3001c01985710dba03442dd85bd079a0bc2068c007006615c431a82bf024e47748fb81dd01a20f441e6935d026a18943339385028e04ec75d4147a47251ba09ac0330ae2477431a800701a20f4405f8077057e049c8fb81dd0dba31a426484c726f65c4418f82770b4a3aec07980e78c520a62068c0330ae2170c05f8077006615c431a80011e7231a426392c8817f01dc00380330ae218d415f812723ba47dc0ee86dd01de03c41048249254618a400081fb04ee0a6475d4077875a1b74019857105e22492019c63503ba049c8ee86dd00660eb4a5b85730462246c492932706262fa403b967f03ce044c10680f50c52000419b90ed270a0bbc75d40778c6a01dc51680330ae6583c49e80e680ef00cc2b9823123ba001c0938313075a18d4993892503ba1b7409a960f235a07ec49e80d1025e51cc0ae91011d7500ce8ee803303ca5cdc18985c10e4e1ac41eb40338c5218d40ee812723ba00cc4e582b123de5d6c03b8a2d1e2a342203bc15b0a1e051a019c635024e00cc523850f0a0a3312019c00702b618d40ee812723ba00cc7128077030228b405f841f2d0e28442808297050a277c8008f051f321fcc55781b707a242020c0c0070c6a00cc712815b0dba38141e6915b0276001c0ad86350066389470283d100ee077409391dd05ce5cbc0eb818113ae53dc0008318817f001c31a8e2503ba47745168a11050a0b6c15b4077800e38940ad81dd23ba4cdc0898e872426008c14b82e7145a0adc1428a108067001c0ad863503ba049c8ee8033240e0c945d38a2d00ee38141e880bf03de18fa192d2072d0e412414b81110fe63aea019c00702b618d40ee812723ba1b7401991a72ca65a1c14b8329145a107c3ea87f314fa3be41e881fb1aa60c942e04329800e594c0ee87f305cd00ce003815b0c6a077409391dd00660ca41968f550b862e9c17383d12e5e075c0c083308653056c0ee812723ba598490f8ba7065239342828c1a865b001c0ad80330c6a077409391dd065a2e9c17380772e5e4cfc0eb8479066314145da432d8e4e18d499697b907ad00ce31a8a2d174e3d5499697b900650ca635a8647050a05ac81f903d1eca3a3c8204325841a5d92191d0ed07720a5a18fc007079a3c1a18cc26b009214145b9431383ca5cdc2de430d8092142c587430b8c5a4e1a183c15b240e49cc5a642ff83ba049c00391dd07a22fdc8c78293231a3aea17dc629052d0be617c850f142d0be6516850b183d0bb622890ca83bb049c4fa850f03b90baea2d800b07390ba69669634824f2d7c314812685cf38141e8812a824f18d409342d584d6099c5e4425384d629120f7c275052e0a640eb802323fd071e6eb82fc827717dc0e34137879a455a093c00723ba32bc687813714260a1416d813b1d7247bc093413ba3ba001c09b8a131a1e0a1409d82db195e07bc15b94e91c4a0b520f7c13704a64774509813b29821f8443888691a1e0a141fc914914c607bc7688b0114d6176c53341efaca632bc0f78eab088240020f7c28d00c6055c0978cc0827704dc12989e10282053c527813b030710bc8f7951e8277001c1298caf026e27840a0814f149e060ca218d0f23ba284c142870702760ba40f782e703ca45cc80f82eb1e5e56f43c688470a56169c3e542eb800e0f348ee86dd05322fdc2b882f085d347740038caf05b61f52173ccaf13c205040a78a4f030647740f782e71d0e0adc8f28f3b053107be65789e10282053c527818323ba1c1ca2d818d01de03c40f782991e5e56f43c68847254214aa173c1411e063a420c6d443035a450401080370c5e2b2209dd4430dba037c06e8299056e1f54743811d1ad21c2c0d6813b22824af4010919d0be22b220c1d6532a42025c75c8e2509da037408a9203086d04de6578d0f04a64774041813705ce0a1417480971d7a037c08a8299031a060c81242e9800e477416d818d03063b6c0f28ebe85cf051455c4137995e343c129800723ba04dc17482eb051a10bc1dc829705ce32bc36e82b70e1607e2175c0830dba14843858c4b050a3aac14c970d17ee3812174ccaf2ca6025ca748e2501be0a6416a82e7850a148462542d5a006110c7ff4137995e020c687825323ba0b5455c8285068a0d64135826715fa2aa4337851b026e2bb216accaf05aa594ca90809729d2025475c8e2501ba08cc01084372eca3d5216accaf0106343c129800723ba0b540ad851b18720a1475582dba27648e489142d59a1e477416a82db173e) (ReplayFast.packedGroup 6 0x4944c8408f82ba026c047818101ce27320c0c09d03410576047815d074e039c4e681b7135a13fc4df40e7874e267c9c080e682bb267c36e812502ba252c1d38111161105764cf86dd270205742b6941682bb4e044cf86dd074e505c088894309fe251a04dc3a7036e026a088d5a90a8e538204dc005011e2424092815d120d023e03f81110136267c0ab93ff0f32450c36e8b09011e1b5ca04408fa816023c33885492c06578c49f4157800a23f2088c09b0cd2267c1d3899101cf15ac9ae40698c9201a204dc07f1332267c36e809b0356264204dc005031a1c3c4cf80a30136039c481857f225601a2073d42527fd026e4cf865f0c5e265203fc18712a100164cf818703ba026c4c580e7127e00149c0807f1306027c05193f9109a46e44988c0f1229039e37e83a90c521efa068c6fd0f7d033e1d4839a818f044405e409b87520602034c629132d00160ab80c7013600140739600800b031c0ab809b01a2457404e80cf000a1b74073833517be11d4925806907ea126ca8b89a32bc6078c0e7839915ce1bec4cb913b03ce29d40a58d4a839f02740508fa31f421cb47cf40e786be366c7d6864b15ad034604f809d01425a9c54e82bd1edd026e063809d019e055c1d780a31eee06747d58b610136545c0f68f85134603446018fb281a3028c04e872d1f6a12547d885ad1321026e063809d01463ddc7d5819d02ae0ebc04d85a11f665e744bb89a303923e9c7c283c312ae15f44ac40cf818e033c0e78f76819f055c06383af019e03440738475039e07a42ba960e839f073ca2340e786be366c234806101cd0346925835f01a2366c81040cf813e027405084032a2e3dbc15e924a818f074c0f7872b058a1b7406380cf013e028c05080f90cda1a64b0092c120c6416c16f90650fde419a0f7c1d3075e027c051866d2dbe268c3178995132225444c5941f0afa213c4288879117a5104a938999127e0d24a1741d383a6511a034d76100d2132423a41e79f363edc3008fae83bb0ea40ee41e58ae6511a0eed3812295071604f809d1e8d06de9c097668343070c47b418d8ace23f20c0c6dd0301061e001899e83034e04aa7415d920213fc48141578ade511a0aaca1f028f14541d485750dc247546d4413baee22cca007c00f0f8904be09f812e826f034413d412f883a28b2093cad30faa0a7414f8f1b14f9040694a82fc81a300e433485df01a1039e334827b04a2034615d80d081af2aac5f184450875034632a8fb90cb10316a9080c5012502fe5a78aa1043a2e3a020c21f13d900d6010803524e900ce87d910b0786421a007c227001d002e7068728800f082441740038c6a00cc4458003000e54947f084c902aa002c0e28cc0801718a400183ad0aea1b748ea800b0006001ca928fe102aa0eb49e08c5b23ba43b4a9b80331111001e00180070bea3ab2003d1dd000e010405f862d05b502fe8ee804126c20bea020c62917ae002c00191dd024e0eb42ba80d703ba01348fd8eba8017002c00185f71d59002e6d580038006002c903966100ae46843198dd717ae0882005c0030016006603285f9125a18d4208400b800e1c2c31791dd024e00cc001800b0c6a02fc0d086dd115213b47e186d91c0a463cacb80190d0a2f4c7e38145159d002e31a80071afe000c05f80330dba28b431788a909da1c2c36c8019001619047e292c28033463c94f8fbe8017001c51680030dba18bc45484ed0db2002c3148f2c8017000c4548a2d017e068401981dd024e477499b964b26ea18a40c68d9f028d000e05f81a10066077409391dd0782034400580e714ea010493190350032000c3178252800740dc86190791df613dc08081f3008a111c8638a2d00060bb2020c1a114ea134c27884ed0e461b54b5585fb04a640dc02084f70262431a020cff71df640dc861804109ee111c8638a2d22ba114486488eb2195039e00580d1000e02fc0d0803303ba477409784f109da1c8c36a96ab0bf604dc1738e0517ee039a09bc03303ba049c9039253026204dc1358a0b1f8e05142858b0c826f53dc0a2813b2196431c7c98e8f218504c622a89ca825f40d43178019024e477493181dd1c5204bc0c3803306760c32097c3b90066049c8ee8ccf06460eac312830c8033001c1dc828d024e4774931803303ba0f445fb918f05fe0a4c31684331d75002e00380190796002c204813702ae04c4097839c826f2f5c8ee8007003204dc1e881dd00161024aea8127017e068406886290c6600cc1e582eb05ce051c6a9819314ea0fe44078181109a06dc0ae87e110d23f2c537914914e106de019812723ba522c6164181a372219c0ae8a192292286a0aecc0f266a0cec504414793ce27bc4f189e913b21c3c769413b962615fc141400b8c5247740038019026e2f5c06880bf034247bc0a3813b0e16002a0a3c28d0c5e53ea09dc03303ba049c00391dd05ce29d451682f90a0e29e420f828521dd04de99f926b0c4a18b49b04019803218a48ee82db000d006600c8bd701a202fc0d0803303ba049c8ee813b026e3aec0c3842b089a29d45168efb0892432a00cd1dd2d56498cb8b8018827707948c793711d7504de0038bd703ba1c2c05f8033024e47741bb813704d618d40058ebb030e47bc3128a7680175aac931800b1f8617c48ce41378a0e142c2d585af145a09ac316863308ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2861c580a083c7481481380f483bb18c4317800104f1074e193899c839f354c74d8e9308822d420e2c62304ee070e91080b2837f06ec44b887f2bde1d420ddc1b70e121ba49308d14836f034c08441b584ee02ca002c005241505960028164835700143a041a7800a3bf20d0c00523bd06462c9883c8143028469a418d8afa160c625405d8cc61f42025c5e300ba09dc3148d5500961cac001805d1b5e482404d818d1f0e1be46ba811715a50636395809b086a2b82025c05d0e563554025809b031a178c13b8629000610d4570819113f2143c5bc41918322143c041813d192d06465128a5f064e107c852418d80ba1cac04d8435140d012e314800300ba1cac04d85e319422fcc1368277170e04f4193807b009626720c3c6632d7d027675392a2810f021c10b82151939021e512821d14d9017602e872b013a021c04d40a999da0e22043c5e30c5219b421a8ae1010e49bc34040879eaa1c9c043409d8006459404e8388814b548410d405da2ca1cac04d85e300060e2421a805d0d4a190202ecf8300ba02a405294a704790606a288d1a82f7000ca3c417580065ae2060c35b0e321f8443496428137348404d80c10d42057631a8d1e82af5e0ca7c40c18c6218bc66f409b8e0e030404d815702ba023c3b2415d81361b7c5dc8b5104ce2e2c07e8c1c82af0304318809b8136055c68c88370e0248140698ac702ba0eac19d80790cda46d20aed7750dd62cc4b148bf482af1a4441b8a6f0a46366204dc0010d42000496e809b106e35cc2818d4d194e0422060c157196218c40ae801b0e0e199431582770716095c05980c11aaa055471b9676818331646d180c11709057606995ed04b634620abc1570e0e0e4c4ed41578d32006a08fc17b1c1503f604d820313a1039e142934504d6209a06bc0d705960b3472e40d79c660b2471a40d59f3a1aec16590a081930e9405ac7010df20e3c04fc3d307aa4b74195809e814734d45c481730af6028204fc6f9016a2da437f87010df20ab4004816d013e028c14286f9016a031e3808c34816b1bfc380816d0df2027c28486ff0e020ab40b686f9013e028c05a8009050a30b205ac6ff0e0205b437c809f0a122d8a051c6f90e021bfc69a88370dfe1be469a85090a1a33943188db2813f0ab404f8d3516fe2f9c5628c4e813f00240508837013e2d7c1428c4b0a3e2e82050cc5301822e0204fc0b51899027637e94e101a63c2c5b0409b99da544ca7090270e020e94a7e808d069223bc00881911a8501a65258ab3000221740348cbb0a36310c6b540699ac6146c65a4029aba2069a002c00500d2225c38486e7132e188c014800500d2225c38486e92eea26ca014c00500d2225c38486e91266026c35b8028813701a444b800524ba027403488970136253204ec029000a01a444b8fe3178a265a034c0690052027400283a70cd2261c28488af132102764c180690146027c42593f90f3600a404e898b1e8e01c447e406980d226543e4809d014239f4498409b800a1b943848004811f000436f8e0b0b9e1dcc3358349074a0cec9518205231e30f4359862301fa145a03fc15b0dc25d3a034c9fb000900a6084800580fe0014014899f00d224d446585210c6a24ba034c0050052232c0028029000224e40ab809f013a08540a281bb0f3a46e4485835a800b055c0348005042a231a002c06902ae027c04e8005037e06ec2b1856902822474a218918800b1e748dc8069000a24340ab94c3118d01a61338327000a055c04e80a105a6023c10a8069119d023e3e687ff24ed00164cf862f000a09b41338920800b267c0478629005209dc4cf86fd0dba001404f80a3013a02844cb809b1f163e447b594a11f12031c7ca86011f1e18d4a2540c78c9e2cec12c409b805209dc0ab8005030e027c05180a11562035404d905f213e032408f94a12f5a425c46380c71ded026e01480051562055c8d5809a81ab18d44cf409b813a0284661944b01ae235465a814505ad023e317899e80d30d1404e80a1064e099c06a4029800a23f40148069011e027404d89c1054a25240e188e28137061c034809f013a026c4ac89550af6130ca78821711a1026e0148069133e027c051809d013626c42618849042a239a04dc563013e028c9ff879923925aec29f4069933e01a42ae817480d3267c36e9381264a027c051809b0f3a1e648dc91c900d2267c01486f9011e1b7400289051352053ca6083a712924b8c49395a90d6e53840da854f20721ce204dc09b000a061c04f809d11f23d1c4a9409b800a027c04e809b037e071410a88da813724044618505120501a69fc85410986269a014c029000a24240c38961011e271c04f80a3013a26fc2618849042a23da014c0e71322026c034815702ba214c3d083a7013e02747a3802882bb027c0518543130d00a64cf86dd005215c44c1406982ae023c05180a100d221ec428815d0002026c2b195711329057604f80a31386150c4dc4069933e028c05080691331039e0ab8187011e027c051809d01ce271c4b0821d1092130c4df40e7813e028c03f93ff0f324724a0f809b9316023e0c3809f013a026c0ae808f074e06dc4a98f47029e13ba047c09b01ce4e044cf808f02ba1b740c3809f01464ffc10e879d0f3e46e4400962f0792097c1909597074e505c17e85470a8a51ac82d40e7811e) (q (ReplayFast.packedGroup 6 0x65e0058e6d1bc60b747354171893e4dba0a4c71f0b76068207dc503029103ae07d80eb1bba0a8471840eb854603aa07dc00b1bc638d414f8e4681af002c06b8dfb1bee0b1c6fc40ed9bd237ac6ee80ed1bbd01160228de900a23772057d3e71689002e05780fb001601cc36e86e1178214645e740fb8dbe0b1413b80fa808b01140218e3c81f7002cbdc82c501f61ac40b8800b0dbe1b7435386370d921b1c6e98ddd1672065c31083170f124a220cbc6df058a1b8400592ef1bd20b543264171801601cc36f86e102e2380c2228dfe82e3002c36f86dd0c6e1b840b88e43032e18649778e571cfe0a7c3264197801601cc36f86e11c9d05c6005815f889201ca07dc6b1058a057c18a800b0e3e1b7437080fb292e170cb0e40fb81f6002c0398e370a32104a0afc00b0dbe1b84206815f00161b2438e819702e245ec32c800b0dbe1b74370810910b9065e0058195887201ca0b8ce3f0596398a0afce3d05963982005c00b0e421b34b0f41239aae362a005c71f0dbe1b1c36687210dba1b8438e819702e2056c0d3819507a2048c005837f1eae057c0bb41a78236425411a4171832e07ac0d881af0dba0e4cbe181711bfa310473786df0dba1b840fd8a4b034e27d20b8c6dd072610d40b881fb8e3e1c8438e8189031e3874948800a83d71b74370820283631c7c39086dd0dc246849ec845508ba49cc90381eb2a5e2fec0d881fb04070f4472d41fb8dba0e4c73292fd2f9d06c636f81b083ef481c5a641b1815e01220d3c26b14c9068637086dd050d065e37086dd050e1c7c35885c2832b03c407786c70d9a0f448b5822706fe048a07dc6df0dba09dc07d41238e3e1b7c39086dd0dc21c740ad812282ff2ce470341238246002a083c663186101ce74e862900e632da03ec87f0e3622dc08340739d3a18bc65a8b5100fa065c03988ff104501f674e862f00fa06540bf94af049e585a03ec1a100fa31ca0d0ccaf1d3a05fc36e81a11b2a28b42828a87195906866578a2d0a1632ca03ecb51078217f40d0835d050a487c03e41a198321adc0bfce9d0c5e065c65a807316a2243c41141298e361f9443f88b70fd21bb42e388c12c0653041d883692a4e4b1429981290cfa19ec0bf84f9034d067e38c964304d655aa0cbc1970aba3a7436e8b091765065e5a88e9d0c5e32d49a0886b0fca09a41ad87cf100615740ca887d26ba0ea40cb8ac3027a564451741978aba065474e887d05b231ca0cac7250e463a740ca85e31daa067c6398e9d0cca32e40cb867319b5065e39286651972065c5d9826d1b8e30641a48b5107360aac3e38c8c833f000c74e41978e4a3a74391979c832b42e465a4167860a042c0d040d58212011ca024079869e0e82014c04700f200a205cc0710d3101e606980b900f203e415240b9896a01e603c8047005206ec44b80d5240a33b402396b1000215cc1d78197082e1354057822901ea489c05c87c281ab03544328001024a034caf681672d3e21fa0b3cc0b1ac206c4acd40d5800204947ee80d510fe1c4c67d40d5a5521f5c5e040c78a2a3f5203cc0b3033e031cbd4866d018e481402396b119da04944bb80f5237e1a3c059949b00f1031e0238029a80a00a2023c0c7008e032409287010e56035428c850301361c4c2b08167032a5dd45e141958a062f946268e8d2d11059e0b3819483634aa42b08d54818f032400080c6832b06c40ca80c90d8e105c37c87010052049437f8d3501aa03f4a2c88f1008e59b43ed96e101fd06c637c870100521bfc69a80d501fa0324092945911e22ce446981958df21c04014804718a6141452540298052006a06ac0010191011e06480010192049437c87010dfe011c69a88f1188a358c06a8b74808f1c04014801b01921b1c02385150ae620ec0ca97751a15065606487010052006c28a85730d8e20ec7ee81250dc61cac21a809b0e121c4c44b92690fba5af435f40478e0200a400d80c9024a1b1c9548c3f1a9a1c4c5c5968904be3f74023883b0165059e369940882af027cb5240fd8b8e172c6e240c7818e1be469840c7818e03f437c8b6881fb1be437f8d3501aa03f425f8d0481fb1be468940d591d21c5411d40c78df2031a064c6f9050d027e96e83a5013e0494118823301921cec39c92e3000d032604f8231000600a452597830da21b4ca8280c9005234142828d128193049421388e0813f000c1d2809f29c21cec06a9783013e0e94a7080031129027e1d2809f01921c04a89816719a2184c0ca40c980060e9406481b10e7203560fb8f2a81935e0c1d28894816b3e7406a8f8d1f49027e05a83a5013e501205ac3cd016a5012014c029011e032466a80290dbe03f494340298f12055c677802883ef0f4404f415fa64200b20abc02906661e22014c78903ee057c01492dd067649b4951815717aa07ea014c3a521160cec25b8157005107ee064894083ef1fb47ef415faef60e9438380b503ee1ce41c7808d29fa0d24668815f05724c020fbc0b50e9507be2b28270817f07bc05f41f393f60004694862f13f618c465d862f13f62d1a0f7cd3502e60a1460a821d1581023e04781ee8203008c909810083df18bc3b241ab871e22aa083d6032a4e12341d8834510061f943a983c5078e58bc8d4810703ee06aa0f6c713274d07a61d482c080bb09b402e41e78b8e4d1443696a90c09) (ReplayFast.packedGroup 6 0x21468f80750029021668f8015106e06ec44b8865005a097cacd8d1c80d3002c1d4857323aa01a2035c3b10fb61f748a187fb1e3a549a021c05d0b8e28bc0dc8372807f0fec039402b9482021401f80730136039402180b304be00ac0358b07230a06ea021c0e5010a010c04d40e595be026c28a81bb112e1f740a2814d06b5026e01f815d00e500fe01f85251a3d021e0058b088087000428e8d4c807f00fc2878af8807f021402180870ae200fc47084cb0c5e0334314809a819b4a5c7af409b808600fc21a8087010a15c415f8e0511c21b4438683890db2479432d93612f7900fe2878087010a10d42b882bf028a2de404186291a1e3a0c01f822100c218bc6b9826b130210e477a403f828a0fe44c0803e8113002c0fc40878a3633ea042cadf1482010c0438085013602243178145019a36645c1834904d60d6c3f187dd0f3e1fec93b8bef2a62203c0c98b10819b033406bc52100e5033631a8084815b18d4039409b810a18bc056872b0096026c6cc852114dd02b60448d21015a2c1455d89e3068a0ec44c78af8815b02b462b8a150a163122056c043010e348404487df14ea22fa03ec12900f902260218c80810b345c68f8109010a01ac35b85091ae65dd45f040858c62573a021c0851a3e04240468042810b4774021406b8a2a179462c40438086000c68f40438166097c5c58c2a807f18bc6b940318cbe00c200ac1dd1a31004651a8ae2801700fc005811908ba025c01f400b8022002c38e86b2802300fc36f87210e3a004402b827727da093489640118086050400a80110dba1b847ab8287007e1b74903967f0725010e01f871f0e421b84183871d00161c8402182fd002a1b7c36e817e802b004401f8015022a002c36f87210dba1c7414487890725005600a803f0e3e1c843709661019a02ca00ac0150af21b8406a8671007e1c7c6bd845d0b863d4a00ac0150dc200fc38f872103ed010e903803e802b00fc021845d0206010c00a806b010a1b8426d8e2d19f9021637080d50dbe1b7489f81232f3e3d4a035c6e11c5a33f403580fb1c2101ae22d803e80870054370965e802b1c7c2de401183421a9473a803f0e3e170c8eb85bb022a12840088e5f00d639cc21e804300e60024315801480d700fc0cc84551ce201162218072808700fc08a800b1cce39d408585a708fa10f425588310fb24d1c3e98e36807f00fc3668721073900fe0a4803f0aa2126410681a700161c7413f80e5096642cc925403f810a069c01f845f034e052410686c709661a9439c93d0807f1b7c3709137008a03ac1fc806b0556069c315814900161b8438e84570d6619c4250803f01ae035497c403f80161c740d384570d6619c4056804501d6021421a81490af200fc7348e511c7e0c0c0219723058a041201fc00b034e115c859863902920834035871d0d6600440568de101da011407581a7086a052407b803f07ca022201fc03f008637da044c48301121d5c40292fb0a62119a07bc04501d6069c21a800b1cd639547208e010606010c166972281db002c0d3845721660524106806b0e3a1acc008871f00be23942e191ae815b01ac0a4820d014e02140d384350d921c746f58ded09060f9405686390ca60c4407b84b7283237ba056c0450556069c315814900161b7c370871d015a0fe422b86b30ce2128497c80d501ae44dc07540d78dbe1b745cb8da1172502b60d386dd010a0114315843502921b846f480ad01d603b46f984a125f203545b440ad810a37ac0058de30dbe1c8494782771ba61f0c16293d500c21d9c6ea880b2d3901ae36687210735011637081a7008a12cc25b81490926002c36387210dba1c7403580ad01aa43ac14d913b0046092c17a92f101ae2f3a056c045034e12cc0a484930d9a1c842d1406b834e011425984b702921b24363871d00d618aca5086551dc205940778739015905960f193d0815b069c02284b30292124c38f86cb052a00e4b1d80ac80d71a94022c085034e10d40a4857900161b7c39086e10e3a1acc31593030ce24c3499194a105ea008c01c8241020a37747218e351c7e523c7198e3700d611f418083711c3238ec0ff906d247a1d6c20a80451c7a2d2c7a283df02c9041636f86dd0dc20412042c1a7029215e400586df0e421b74370871d010a18ac22886b30ce2061498194a11bba0bd4082cb3901aa04120c2c085034e11446f7800b0e3e1c8436e86e1030a376c2e185af07ae376464c418582920824005871d034e1144359862b0d8e1b340c2838507065f320c2c08500161c8436e92bb1bc902160d38451010904166bd8104810b069c005844d0c561c7435981b10dbe1b7437081711c2a5cac49680eb1d6e002c6f081a7086a011407580890ec220cc38f85a724b208440f58085263e39fa042c1a7086a002c6f080eb01121d844198757241e1b7c36e81972e42395c7218e23060636dc8268185031202141629411167107ae710818913e906c60a4800b0e3a083c0d886b3070605c20d8c451034f069c0d881ea834f01cc0f581a700161c7435981991d1107ae0f5807302921b7c36386dd0dc21c74be08de9087237ac3529385256e24440848f8083d701cc005871d0d6637bc21e84431bd606646f441b180e61b7c370840d088e110473d41038dc2056a042c103010905260a481a78dba1b8414384b31c4d))) (q (ReplayFast.packedGroup 6 0x5fc17080b2828f042431181bb0bae1c0c07284bd028e03542b281551d16154ca174155912e212c00880151416233429d41478bae1c0c07284bd0376225c4258011232a00544bd8e8b06ca118408fca0b0a7503e6705856d1d02081408f4011821203e400886b7028d03e600880f91b520554005851481f303e412f81bb112e05948f084db2b2905960dd889710ca03e412f959b0022056e35b8d0281f30044059814d01f2178c00a815b0cbe004405983af037603542f183490d6e062c69c857d162a340a07cc01101f202ca0aec555002904ee80d8014802300440aa977502ba059438c813a82cb157c2b3801524422a920aec0112eea2f1c0ae85e30a46379a0aec01102aa06ec44b887f06121c4c12f81c30029004600883a90ae60524084401182ba004426385e3016630ec2c088e08023005438997750a2a06ec44b87dd0bc602cc47a825f10fe0d6c6f381450021057628a81bb112e1f5c6b3415b81aa00540df92a90ac25e645ae402d84be00b4698826b16d105662618f4f163622dc0c9884b068240ba095c71309863f2c37991c0824f554c00a4113813e4a8a073c66d0b6a039c137926c81b340b4336816481531994082402f898e46546e48d851776176200fc5f101c900660ba802f003201341f3844d04c500660178ced0df200644ea8177003a008401b85f10829006600c91cd0d4e565c0178bd719da007c2d3811302ba036478c85710b665edca6c815b0e0e04840548127025503660ae91cd2b2e45940178ced00061be411a80d902b20db4309930d034203aca5080230a9e28e20acc00319da057411a80d9239a1a9cacb85b50b6e044c0178bd7003e049437c87070b4e0e1409386d700e60d2c4a781590255057608991cd2b2e00bc5eb8ced003e15cc78c85b70d4e08bc0548127015902a68e696c30c2602a2089d1cd22ca00bc5eb81250df227d40898e0507d60684aa641138c5e473401786350226037c11791cd2b2e00bc3148689114a1032089cced2f4a2d52054cda5051e53d2017c63500e600bc3148ae125864732017c131005e18d4996402f805e1a948e6402f8b861c9c2b985c102e20494089802f003259cc8e59165000602a437c86351aea53a408b819702ba46fa089c019022618bc5484113803e044c05641979b3e02b20b8c6350b86459400180a92eca15cc00c9673003e01cca748d9f0c5e2a44089c113218210e48624113887a110c85f401fa6ca00668e686a50032007c089892d026a05c432041138c4a18cc57040198226007c00c8191974e117c0394113803e049437c92f300ae48c42e18571032e550a00fc113067a044c37c800322ca1ac4054862f0c5218d4b5889772f4a1cdc039801f01262e9a089c6f902260bcc0d9873b024a16540c841b3822606dc7a884b90cda044c0d981b7010a06e431a80731e862e9a089c1130e461c9c17a862900064594a5086f919a20e220dcc62d00e62e9c30891cc822705344d795970b26165400181b9022603d400186f903e106e652c85c2836f1c8c167412b9d7609cc0958275029e27820d9c2f302ea2f5c67681250df206cc2c9883d024216d404341b384de19020d8c1b30b85069e13681da8017002c6ca41a1801640e20ccc00b2365065e0058ec08313002c1a640678016019a0c2c00b2a19060e00583f68303002c30a417f801646da0b2c00b2a9d0566005815882bb002c673401d801600720a6c00b082d052600591d48273002c351412980163fea091c00b2e99046600597528217002c960410780165c42082c00b2ced040e005941681f7002c9da40f780164642076c00b279503ae00592bc81cf002c8ad40e580161b6a04dc6f710dd0216005872880eb41e4828853720ed012e01180250bc100a65ce8ab7250a30b200dc0290096006c6178d8d0bc9012e91f8072805320dc4c64015805218bc0428015193e00540428b49002a0214512807500e6020c0258c130052039c3148ca0810b000c014404b80524774025407d885e013496c404b802a01d40398a250a1e325a015c70f00f9005600a8a410056169c042804b0e1e041c33180e50b4e1c3c2b2966716dd00ae00a809b005218a4520804b010a198c136802b0ae600a407580ed01ee146c05640f79a9e4d045b740ed801600ac431886b10e61f941aa835b0686052c6a783a922fe47546a840eb805200ac2b9808504da178c16286290c6a09dc0398f5501d621ac3f2835b0282060c56986b103a607d2075c0290c5209b4331818080d701acb1a409b810a2904025870f0cc609b404d8cfd01cb036c015409b89a6052c0f74085810a026c52080eb1ae204e4072802a81d700a40758635246903ae015809b01cb00a42ba9446810b021404dc0290c6a281a042c02903ca00aa03ac6350051012e0148d2100960052014cd1f010a34840ee8075005206dc62c4029805602146908d1f116200a203ac00b005602146908d1f005215d403a835d0136006a042c00b00ea03940158d1f010a006c9948c9f18b20ec433296771b3222cc6b940e58016347c03a808500361994015967702a9021668f80850c720422042c00b01ca021468f872b005603ac6a896cd0cba302c0df40eb801600ac07280851a3e06ec44b870f0cca59dc2b293291b2621fa072c0e50212347a072c00b18ba00aa04dc3a923a9021635b8d1c80eb) (q (ReplayFast.packedGroup 6 0x17e4802402d842204ca00dc0071441004e0038108800315740d68001036a52d426380130e060d2400d85d7005d004e059811102e20d140aa8013036a15740e1806d071e530c3ef814502d61f6c0a38fc10fce0e9414683b90136415463b903100aa0a7c76140298e3234f2000c185000206ec00885c700521c640b2811104da17a443587e501ce3a82014c55d010d004e0c281b5024a0422003c0290df205ec00980290cda001c1d796df001a0a92014c007035e00341d480db008e00a433681dd01b202e4008818b0e7201c405886710d4e3d8c11f40298fda06ec00981dd0022171c04640138ff2001e014804b002600b400387ed011e026431781bb02ca2c740b840999a5a2f2458e8c2e811f051c3178c848053023c0258013005a001c3f685e30c6e02640148c8703ce304204ccbcb03ce2e72014c04b000e004c016808f00e600343eb813d0ff600a422382e8811f004c003802d0fda00343188635034609dc0dd8185002206e41c585c700cf38e4b12404b83ba001c009804b001a00b40c281a300cd02360b2818702e1019e0dc838b04ee38e4057404b8096004c003862f167a2d942e381871655012e3f68b66805b001c00681431bea055c04f94f90d4e1ab407d87390e7a151c369820d1c360b0a009c0132a26001c0ee8635037200440698071240a1c043f68671126e0aac01694e12b063c2c2a7818900ce36b2016c02d074a0662016c0d3000e07742ae80130c6a01c404c801080271c043f6873701a6001c0ee800d2a261a940398637000608e400980950046012c98080e2802709dc1bc80e915a5001e003800d12c9001e0ee866d0fda003400386d30e02032437c81bb00e2003c00880fd074e021ca9896512ece15740c9913b002a02841c580ff001205cc05180bf24fa04ac7ad884d06a6219cacd4007811a1fb44e982991e1e021c1d381dd0cda003404e85771536044c00387390e761a9435385990a8e03d4a98839f005a04841a882e302fa0e2464d801313e9001e33683a7010e003404e857715363c3c6638d590556044c4e981dd0fda1ce439d86a5000e51ac01682fd04be24b4a54808f08664b0c056409d874e19b40069767019603e404e894081f30234a3c80ca81ef138407585e12339032e33683a72ece021c2ae81dd0fda003431b87390e761a9c0659193055649c2065c6710fda18d40dd807101fa02c497440998372589a034c0730c5205a4059861919350036092801500320554261800d02ca000400880cb00e2172438980690c8602640b8406980d215c400c817f013e16fca7c406980320004008800d02ca09b406580f70222011cb58801902fe04944e982291f9a01a207bc019024a05d4038865f03c20052006c0190002004406580710b92049400a8713029a04440aa926f02ea0034046817081cf05140e140cb8196049434c40cb824a005400c8001002205540698165098605c41369405024a005438980190dfe237c0dd408f80e219b40ee86b301960042007c00f067619b4951815101ed003e047800f2c39023e594808f01f20eac691408f867606ac083400f801e01c41d58149295e023c127402d821a086a007c16d0c56003c336833b12be49b425b838f0c720eac19d866d2a264a8c0169271046e2fdc10281012a6900b695181bb011e0eac19d866d02160214b8d82ab005a19cc084402d802200b449b400f8c7218ac951800f013e3c4a007c16d254619b431c862b0756003c078808501ce08dc1d58085039256aa007d2a3075652bc19d866d038a003c0858085063a5c6a0e2c3ab24e2027c97c40f9820e023ca7e8e0b056a4a8c07c918f040a1fda0b3c3c100e20774008865f01b60106388818510fe22dc453885f0e36200c084811f008204dc0a381551e9e1ccc2bf83c90cee0ed428381670b6100460088d3081b3004406c40af802202ba034c01100d103f600880fc817f004405f40a1802202820e1c0111495028e00880a282e700440b940418022010207fc01101fd06fe00884888377004469a41b980222ce20dac0111fa106ce0088bda835b004487a41a38022410a0d0c0111ead06760088c94832f00446e7418b802251620c2c0112c0d05fe00889a082eb00446824171802230d20b2c011179d05560088d12828f00446454137802234a208fc011133504460088ae88213004469d40d5802231c2067c0111add031e0088b22816700445b440b180222eaa046c70129c23c2c3f68349074e54c40ee80870a9e04440c481ac80e3004469b40378346005201ac4c70029006e1a480e48023004408483a90036090c06a401b93f600d400d8f30806b00441d48109057a00d41cd86d70d4e502a01ac2bd0cd225d40588071026d006e084801b002200dc01a94a10692023438395e1033a36b201bc10900220ea47be8021006e07a201ac349019e00460ee810900221adc01a40118022179401a8c4d018e30fc1d385091a46318201ac1dd036900a60148c10803700d431180110c56006a01ac349006a188c0848665023e09dc08280b2823f1c0c2eb80e51d1615347ed8461097a06ec44b884b0022051c8ca801512f6047a0a3c7030bae0394745854d1fb612f40dd8565038a055201ac147021219a42eb870301ca059434a8171029a3a2c0a480b3030a00d426841658cd205947b8417185c20ebc0594165829a) (ReplayFast.packedGroup 6 0x2001c003000100fe01f820a806f578c000401b803647e453f401b8b06006a017cec31e46022c27b8d0e805b3c7c06580c9221647bc884402b85220002013c0010c5210c200dc57d14c100460008635000218bc0084013a18e032c0398efb24a6432a008c0010036004c38686d109da1bf493186fb0022000c2ba857104721c8ca7493151ca604fc0c889f50d6209dc01640138002006c00880030aea15c411c804b1afe00ac27680131c2622848c6813501c203c409880c32406013c7028026805700042ba801b1afe004400185710472165c27183b90c5210bc01594e90322592c3589283005e00860338e288027000400d84ed0aea35fc00880030ae208e40258007067e004c929904b012e0374070920323e2009c01080b915b9009e0008277000608e40248f7b004d004e000827709da15d400185710472012c389855d0322004c8d59203009e38140248f7b006e279a02ac629000100be01689f48037000400d870b0e4e18a4068817a805715c4391811902524c04b0a40278056279200dc00126c25cd400880030aea15c411c87230e1a1bec37e804d02f209f498a965300a9004600d8011004d008633081951d35006e2709361004209ec000802f0e1a1bf437d97352f4a1384010936100760f9c2ba801b000615c411c87270e463f3c062913b00ab07f4358812e805f00049b0870b005e18a402d402d8002000c11c8260804f13a427695250042009c0ee84250e4e1c8c35881c6804f00042769525004e18d4000870d0df653a401640278002009c276870b03ba048a013c001004a13a4393872309da549401080270d9e1bec6c1802d22c60292016c191051a10ba013c02509da53a40c880270302060a013c4ed0042549436b807e804b18d40004021800218d40008d85004a00842768055004e18a421740219b0a017c03281b70d6200043148020805700b403a402180ca361402c8021004615c42ba840b0056016a030d13101963d0202dc00100061c341c483490aea097407b402b8002000c37d86fd0e1647bc015402780c6018402d81910d6206da00dc00108225cd40bc86fd004e0dbc3864011800218a4008401389c2592c0c8401180021b4477f817a800307cc000400f814e023a000c01b001e0594008800101a6004a00bc03501cd003e003800f002d0146065908c80833b940398ee2805705e411c812e802f00ac02881dd0022026c038865f002e0102028c047010d00ae01583492ca20aac04e819303ba004404d80710cbe065c00b8001074e0b1408481470e361d3419787a1107219dc33c80511a46059a028c11f022200040d0817503a206f40e0827100a2084c10c923280570774008809b00e2197c0cb80170002027c01585c90cbe1c6c3a680ab0fca50c4037409f83ba004404d80710b92197c1d38d2301f6059c63f409d813601c40ee8011002e0004a9980f8805700040df819d005602a204dc1dd002e0e9c15e88811f5a0e7c345809b013a03a404f409d9f5a1a2c787831112ee02748c5409b8d160af41d382f706be0cf409c809b242600948f8409d857a59441a883a7073e220406e80b72e8e02744c240abab6a0352054c0c7019d0266a7d84e880f30814ba3406781ae2c3a02ec15f1e4500de4f88de70fa1009e0758d7e803701e4008801b00ce00dc013871300b900de00b801b006d019e0338564811f02ac0514067802e12d406c81cb00cd006e00980a90035023604c85bc803715cc00b83a90036023c04680a10db20054051968d004a583c99e40a1811e578200dc07900221c3c331826d02aa160c00d81750ac201a613884db2305006e03c826d00e2070c05c806907f2006a034d47f10c6450cb3a806881332fa4057408d806a04ec051816101324b7a03cc01702c901a631581ba80cf0ea4047803515b615d41d4808f011a01e40a9933c806f199425a4027811e009c082806d000e005c25a8067006e028405680a309423cda033c3a92e1e0e7a01bc06d002e12d404683a900f200dc2c48a8a806f00dc98980ac806f005c25a80ff01fa01b404683a900f2040408d811d00ce261401d85a3006d019e2b28017096a0ea4906874f0b0e089400881a300d206ec2e383930372019a034c62b072606e4034410185165a4400a40ff844e08b2046c08d013a028a07ec3a92b1a15d40478035014601e456d809d151503ee06c871109862cd40b840f98b92197c388874d02e2524c0aa4017800e053400b406f910a05c200bc1dd002201bc03885c9002e01b404783a903660e7459486d90aca028c23094cc80df005c04783a901f1005e1d4801700de03e615e839e80df036400b810903ba00440d9800f2a66051c0158170802f064c08481dd002204dc2be80170366036c0378174802f15f418d88811f5a1adc0dd84610ce2005caff941e815b023c03680ac81eb3b0c06590468053171c0148244818f053c06340e9925a47c2073c04b02b9038e01a804b09d503662af813681a71c3c02e4073887a01ca065c44100e5020604080728193111c0394083810601ca05fc51b00e502e628780728167107c03940b18a0e01ca057c5310b4900562ab8014815b156400a40a38ab60052050c46b0029027e0d48014813b11b400a409b8a96005204cc58d0029023e0d28014811b133400a406d8ade0052025c56d0029011e2b58014805f)))) (q (q (ReplayFast.packedGroup 6 0x19940218277009a015c4fa8049008a014477a82810166065415387b90402298a022c277008203240af80cb217e03443588a7d008a5284075865703aa01fc20640578ce217f40028029004a01340ee82770172013c02b818f0192032c7f890bf0066469202bc029000a00940ee80b9009e19c42fe804d04ee1994021805100124c1c7788e290d661cb40638efa809f066c03a404d8692199402082af01da1acc05b842c8087009492997b90d6500a635b8005804a19cc2fe870f00b20014021805703ba09dc0268b91166e25bc014818f1de1013613b80832b3a013a021c00500b219cc020870f03ba010c5c88b37005205141a48c0d153d010e0ee872d000a19cc02c80410dda1c3c041804f04d6010c06c809b2672208c1a487d7050218040cf883f070a1b0c0b1804c809f02e46c44043810604f45e640058ce6016433d867d0e1e027c4fa88ed141a0774541804f027a4d043318043145e00a41da808110ce27ac0028211028207b409340598ce6292433980d7017201649378d8080b302fc037814d0031015eb2992531d7203e2028cee90c023bd2027c09f1506088c506404d89fa023a023c35d005900261b88008808b0db40044041815a00b2019c1dd006500f62fa80848077029402f8b2c8067002405884e529f60fb40728349009d00be0208050805b0164004402b9db2032483a4027804a02fa011c08f01ee031457d401580da03a2004c025002a002401540158d6200ba004c02f00aa5d6c01980150b663d54b9b80f5004613dc0044023805e00542db85b31eaa00ccb9b802700461ac402a975b21f63c8c15181dd03bd0056011802f0d620154bad8033002a002405981dd24a612c425c827701fa120420693610b7a040414b8ebb16cd0026004808f004600bc35880552eb600cc0ee9253096212e413b80fd2846120402e8b3f165e01ac5be4015804600bc35880552eb600cc016801503ba494c13b805d00ea42c200ac02f00aa5d6c88c809d0da200cc00484f5008e160c82385b928b60052017c05503ba01c4012804d005e027436880230076011402b80330012043c06783b1007a1934206910880af0094038804d00ae00be01597bb005d015e03880250046013401d8045006600240ee810f019e066c033824680774bd4a5891ed25b6015c04a803a808b01cc02290b123de42ba033c5790b0601f201ec011165a13ac27485c30af205041fc8211117e2c945a181a71681008e0128055007a494c0388067022e5eec03980450045019e0ee807b00ce00aa03dd2f500ae025413d4067aa4206dc7aa403d80aa0134038975b01fa0774358866d0d4a00ac8df84b10902021a016d52101fa03fc0834027827e27d2004c0250012009c3588070804f0154004804500e6013408b97bb0047024c675910e80130024055809c801307740618009012e2dac6e1809d0da602b463696631b96008c19394091811008e012809d0d9e030c0048dc316d602b463696631b963d2401393350fc21eec1358067055100260618b6b001200b407980df03ba0094013809d015a0a5c9b08023012603f2016c02d053200ce056809c805b030c5b5800980120a14016807b01862dac0ee802524a602740568c5518d60264059826b027a2ea433686b3007a42c490a8032805b00b401286a5009a01c2016c0c316d6326c01681dd004a0762016c0090122022c3009546805700ac9298071005a00be03980450186443c0848026805b2f5c015c0c303ba015404e804d0da202b403886a50d565d6c07e93150056592c9b09735001200446c293d102fa09ec51b802d02ba03d40178c9b06c6032c5b5818d2231017604780c3193652840eb80b5005a2e7c1d88bec808f15e42c180470b7901360858073009a0172085c04502be3c82084c073221e127c24e9113222a16a46954107a84601c2080c0110f6903f607e8f230192443a07ec19501963c8204ac023012a00e207cc0f92242065488f40f9808a01cc88e405b80220afa01cc10101c200e402a842d01f2008c0ee80fd01b6104402d40fb84ee03ea080c0e10072015421681dd01f203f444540ff82be01cc79140fb93ea012407d401383ba09dc003801b0092004a07ec4b90362064207dca7d01960654779404182be010207cc03901c246340ee80f880c301840af80731e7903e608e811526c20642068c0cb218901460288ee4819b0154032400380060332000c0d1000102f600180bc81ef000c7e940f18006289a074d4470001039e0018f5881b3000c44d40d58006196a069c00313e5033e0018b26818f000c7a540c58006288a061d165000102de001963e81631c2c00040ad8dfa0002055c6fb000102a60018c7c814f000c11a40a5800608e204fc0031451027638680008137000c5d840998006305a04bc0031951023e0018c7e80ff004401a809901c501f602385ba80e3000431a807080eb2df41368b2e80e301d4038911680eb015403a8eb91e4901d602a80c923de4442038c0cb032a3c94b29911080df02fc06b8cfc80cf032c87d4065802201f202fc00320520824057405b8022088202cc0030711010e387804280332d74000805b19fa18bc67f8003000218d402c8019010631f467c813d00bd0066000862f0032295452e80d302dd017e00080b902dd016e67c802501610166648800119f218d405c404f82f6) (q (ReplayFast.packedGroup 4 0x16c066800101c2037400380110082038c275808d015e1b5400e8e05003600f2000c003075200b402a8000800700b41a4804100060ee40048055014e035410397bc8013000c1dc802d0692016c008800f001204b4a979283233249041d1953101de018c05e9535044a03ec05c8023009e00aa007c003028200b402d801f001e005c0c8802f07f213940ee80d301e200dc2e282e4802f007c0078003000e4f4401a801389964a9c00b805b002207740438021002500d60208011011213a2007c02d000e0044073808d00ee00d400780a2803f000c1dc802d06920104077838500aa0a52001c05b0022038c0218003040a54bc03b801f1c0a021c0094003805a010c07783490082000c02a820701760e12001c01109e200b41a480432a624ccc7629583017a13ac26580e300b60114004820f0006073c0ee80131522095415980d2808b00b4077834900820e1402a80ba8087004427584cb01c6001c02d8177014e3814046801b067e00f603086ab0206004a019d7a900590036006801101ba038482b80af006a00cc0b0401f802213ac26580e300ee01e42de400f809600d46c284e9001e02b41f489b7003e01fa00bc04b006a361427480e30276005cb0881cd07d200f403f402980aa0194a7480330321001601685fd0ce20014014802503ba) (ReplayFast.packedGroup 3 0x218c43388731c1e45fc2ae81491491004e008870f000a003c0a5800d04d60d2400981050cba1f442b080a0802700042b296270d6e2922008c00f029e052c4ee4005801e053c0238ab7000e011c61b8001000a1c3c007800d04d6011c0088565185a014cb138dc1186600540ac8c288023041432e84d900d1003e006800f004a00fa007c26b0181003601389f48013001414283b12c061cc445c86c11025000e00c8001804a001c06680010006047401480e3007608bc06d4003819a000406e80070022000c0069283235e002427480db0025002601680cd0002000c02d803900660d2402084e500c603ac4dd80348007))) (q (ReplayFast.packedGroup 2 0xd0c00183a9020a45fc3328d02801300040028019000200140548007001e0024005865f02b6309a005c001000a001c007826b2c860034431800b10e600b40188d02801f00040028b5c800f001400080071a0d0036000856500a50016007800702962934002800f029600342f1801100260ea41a48de72c86) (q (ReplayFast.packedGroup 1 0x2fc523400180023402001c1dd000a000c5224005804e000c00081dd19fd000e00085e3000a001c387800f04d600247ee964310460034431819f10e6) (ReplayFast.packedGroup 0 0x4a015400180010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38957 : (runProg 6 (evenMask 217) (s38957,get4 s38957 0) p38957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h76 h84 h90 h93 h95 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7100,(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5296,Z1740,Z1740⟩,⟨Z2632,Z6078,Z2632,Z2632⟩⟩,⟨⟨Z160,Z3821,Z7416,Z160⟩,⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R Z5600 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u56 56),Z6626,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4083,Z7705,(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5025 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2244 44),(R (R Z5712 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z3057 121),(R Z6808 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z548,Z4510,Z548,Z548⟩,⟨Z1391,(R (R Z5163 u84 84) u107 107),Z1391,Z1391⟩,⟨Z2408,(R Z5798 u107 107),Z2408,Z2408⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3665,Z7185,(R u65 Z21 65)⟩,⟨Z779,(R Z4828 u76 76),Z779,Z779⟩,⟨Z1779,Z5449,Z1779,Z1779⟩,⟨Z2665,Z6210,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R Z7512 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z4919 u84 84),Z976,Z976⟩,⟨(R u71 Z2023 71),Z5627,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6730,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z386,(R Z4167 u84 84),(R Z7777 u95 95),Z386⟩,⟨Z1182,Z5053,Z1182,Z1182⟩,⟨(R u44 Z2260 44),(R (R Z5731 u38 38) u102 102),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u126 Z3206 126),(R Z6840 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4548 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5215,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2451,Z5822,Z2451,Z2451⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,Z7222,(R u1 Z37 1)⟩,⟨Z811,(R (R (R Z4851 u38 38) u76 76) u102 102),Z811,Z811⟩,⟨(R u44 Z1827 44),Z5468,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2740,Z6378,Z2740,Z2740⟩⟩,⟨⟨(R Z296 u102 102),(R Z3974 u76 76),Z7541,(R Z296 u102 102)⟩,⟨(R u93 Z1067 93),Z4964,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),Z5664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6753,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R Z1229 u84 84),(R Z5096 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R Z5755 u107 107),Z2320,Z2320⟩,⟨Z3318,Z6875,Z3318,Z3318⟩⟩,⟨⟨(R Z677 u30 30),Z4623,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1606,(R (R Z5258 u38 38) u102 102),Z1606,Z1606⟩,⟨(R (R Z2505 u108 108) u128 128),Z5855,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3521,(R Z7043 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨(R u26 Z866 26),(R (R Z4869 u76 76) u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6462,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4016 u76 76) u107 107),(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5005 u38 38) u102 102),Z1107,Z1107⟩,⟨Z2167,Z5686,Z2167,Z2167⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6785,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4467,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1353,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1353,Z1353⟩,⟨(R u62 Z2354 62),Z5775,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨Z696,(R (R Z4742 u76 76) u107 107),Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5277 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z5982,Z2556,Z2556⟩,⟨Z3568,Z7077,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7123,(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z4778 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z5306,Z1753,Z1753⟩,⟨(R u116 Z2640 116),Z6115,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z164,Z3825,Z7461,Z164⟩,⟨Z940,(R Z4897 u76 76),Z940,Z940⟩,⟨(R u7 Z1995 7),(R (R Z5604 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2853 120),Z6678,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4119,(R (R Z7733 u28 28) u95 95),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5034,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2248 44),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6813,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5170 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2426,(R Z5803 u107 107),Z2426,Z2426⟩,⟨Z3427,Z6946,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7192 u28 28),(R u65 Z25 65)⟩,⟨Z788,(R Z4834 u76 76),Z788,Z788⟩,⟨Z1791,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6299,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,Z7517,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4928 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5646,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 Z2914 120),Z6734,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u84 84),Z7802,(R u1 Z396 1)⟩,⟨Z1199,(R Z5061 u84 84),Z1199,Z1199⟩,⟨(R u44 Z2264 44),(R (R Z5736 u38 38) u102 102),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6847 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4559,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5221,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u44 Z2459 44),Z5827,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3472,(R Z7000 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7262 u95 95),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1836 44),(R Z5473 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2745,(R Z6410 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z304 7),(R Z3982 u76 76),Z7554,(R u7 Z304 7)⟩,⟨Z1079,Z4985,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z6759,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z454 26),Z4339,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5119 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2326,(R Z5760 u107 107),Z2326,Z2326⟩,⟨Z3323,Z6886,Z3323,Z3323⟩⟩,⟨⟨Z682,Z4656,Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5262 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z5862,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,Z7054,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R Z7367 u95 95),Z88⟩,⟨Z877,(R (R Z4874 u76 76) u107 107),Z877,Z877⟩,⟨Z1909,Z5494,Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z6506,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4026 u76 76),Z7605,(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5010 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2183 u108 108),Z5691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3021 57),Z6793,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,Z4474,Z500,Z500⟩,⟨(R Z1364 u28 28),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2367 62),Z5781,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩,⟨⟨Z702,(R Z4746 u76 76),Z702,Z702⟩,⟨(R u65 Z1692 65),(R Z5281 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z5998,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3574,Z7084,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7134 u28 28),(R u1 Z13 1)⟩,⟨Z758,(R (R (R Z4802 u38 38) u76 76) u102 102),Z758,Z758⟩,⟨(R Z1761 u102 102),(R (R Z5432 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2645 116),Z6138,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3837,Z7490,(R Z189 u76 76)⟩,⟨Z956,(R Z4904 u84 84),Z956,Z956⟩,⟨(R u71 Z2010 71),Z5609,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2859 120),Z6715,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4142 u84 84),(R Z7743 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2252 44),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6822,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4527 u38 38) u102 102),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5179 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2431,(R Z5809 u107 107),Z2431,Z2431⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R Z7205 u28 28),(R u65 Z29 65)⟩,⟨Z800,(R (R Z4840 u76 76) u107 107),Z800,Z800⟩,⟨(R Z1816 u107 107),(R (R Z5459 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6350,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R Z269 u38 38),Z3879,(R Z7524 u28 28),(R Z269 u38 38)⟩,⟨Z1046,Z4932,Z1046,Z1046⟩,⟨(R u120 Z2064 120),(R (R Z5655 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6740,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4211 u38 38) u102 102),Z7824,(R u65 Z421 65)⟩,⟨(R Z1207 u56 56),(R Z5065 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,(R (R Z5741 u38 38) u102 102),Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z6853 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z653,(R Z4595 u107 107),Z653,Z653⟩,⟨Z1560,Z5243,Z1560,Z1560⟩,⟨(R Z2478 u64 64),Z5837,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3500,Z7022,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7293,(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z4860 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1850 116),(R Z5477 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,Z6422,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R Z3999 u76 76),(R Z7568 u28 28),(R u7 Z309 7)⟩,⟨Z1092,Z4992,Z1092,Z1092⟩,⟨(R Z2131 u107 107),(R Z5674 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),Z6765,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,(R (R Z4427 u38 38) u102 102),Z462,Z462⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,Z5764,Z2336,Z2336⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨Z686,Z4714,Z686,Z686⟩,⟨Z1649,(R (R Z5267 u38 38) u102 102),Z1649,Z1649⟩,⟨(R u121 Z2538 121),Z5883,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z7061,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R Z7401 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R Z4878 u76 76),Z887,Z887⟩,⟨(R Z1920 u102 102),Z5508,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R Z4036 u76 76),Z7617,(R u71 Z331 71)⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨(R Z2188 u108 108),Z5700,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3031 57),(R Z6797 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z518,Z4483,Z518,Z518⟩,⟨Z1375,(R Z5150 u84 84),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z5789 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4751 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),Z6018,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3609,Z7088,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7149,(R u1 Z17 1)⟩,⟨Z772,(R Z4807 u76 76),Z772,Z772⟩,⟨Z1765,(R (R Z5443 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z6178,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3860,Z7496,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z968 u84 84),(R Z4911 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5618 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2866,Z6719,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z367 71),(R Z4151 u84 84),(R Z7751 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z5045,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2256 44),(R (R Z5726 u38 38) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 Z3191 62),Z6833,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4539 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1490 93),(R Z5192 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2443,Z5817,Z2443,Z2443⟩,⟨Z3451,Z6964,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7216,(R u65 Z33 65)⟩,⟨(R Z807 u76 76),(R Z4847 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u44 Z1820 44),(R Z5464 u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2719,(R Z6363 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z287,Z3883,(R Z7532 u95 95),Z287⟩,⟨(R u93 Z1054 93),(R Z4957 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2076 120),(R (R Z5659 u38 38) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2941 57),Z6747,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨Z2313,(R (R Z5749 u38 38) u102 102),Z2313,Z2313⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6862,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z667,(R Z4607 u107 107),Z667,Z667⟩,⟨(R Z1574 u29 29),Z5250,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2495,Z5843,Z2495,Z2495⟩,⟨Z3509,Z7038,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7300,(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4864 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z5482,Z1857,Z1857⟩,⟨(R Z2770 u125 125),Z6431,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4010 u76 76),Z7583,(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),Z5001,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u44 Z2149 44),Z5680,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u121 Z2963 121),Z6779,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4443,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5136 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z5770,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z4736 u76 76),Z691,Z691⟩,⟨(R (R Z1657 u95 95) u128 128),Z5272,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u121 Z2547 121),Z5966,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7069,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,Z7408,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),(R Z4884 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z5591,Z1977,Z1977⟩,⟨Z2840,(R Z6566 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R (R Z7688 u28 28) u95 95),(R u7 Z335 7)⟩,⟨Z1126,(R Z5021 u107 107),Z1126,Z1126⟩,⟨Z2202,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2202,Z2202⟩,⟨(R u121 Z3045 121),Z6801,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4494,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1387,(R (R Z5157 u84 84) u107 107),Z1387,Z1387⟩,⟨Z2401,(R Z5794 u107 107),Z2401,Z2401⟩,⟨Z3390,Z6927,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4760 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6054,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,Z7094,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7102,(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R Z4774 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z5301,Z1741,Z1741⟩,⟨(R Z2634 u52 52),Z6082,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z161,Z3822,Z7418,Z161⟩,⟨Z924,(R Z4890 u76 76),Z924,Z924⟩,⟨(R u7 Z1990 7),(R (R Z5601 u38 38) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u56 56),Z6634,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4087 u107 107),Z7707,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5027 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2245 44),(R (R Z5713 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z3059 121),Z6810,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4515 u38 38) u102 102),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1392 u95 95),(R Z5165 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2413,(R Z5800 u107 107),Z2413,Z2413⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3666,Z7188,(R u65 Z22 65)⟩,⟨Z780,(R (R Z4829 u76 76) u107 107),Z780,Z780⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6214,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7514,(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z4920 u84 84),Z982,Z982⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R u120 Z2908 120),Z6731,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),(R Z7781 u95 95),Z387⟩,⟨Z1183,Z5056,Z1183,Z1183⟩,⟨(R u44 Z2261 44),(R (R Z5732 u38 38) u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3207 126),(R Z6841 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R (R Z4551 u38 38) u102 102),Z632,Z632⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5216,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨(R Z2452 u107 107),Z5823,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3469,Z6981,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,Z7227,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1829 44),Z5469,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2741,Z6382,Z2741,Z2741⟩⟩,⟨⟨(R Z297 u102 102),(R Z3975 u76 76),Z7543,(R Z297 u102 102)⟩,⟨Z1072,Z4979,Z1072,Z1072⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4331,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1235,(R Z5097 u84 84),Z1235,Z1235⟩,⟨Z2321,(R Z5756 u107 107),Z2321,Z2321⟩,⟨Z3319,Z6877,Z3319,Z3319⟩⟩,⟨⟨(R Z678 u30 30),Z4635,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1614,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1614,Z1614⟩,⟨(R (R Z2506 u108 108) u128 128),Z5856,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3524,Z7045,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z7337,(R u65 Z70 65)⟩,⟨(R u26 Z869 26),(R (R Z4870 u76 76) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1893 u38 38),Z5489,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2790 62),Z6466,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4019 u76 76),(R Z7592 u28 28),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5006 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2169,Z5687,Z2169,Z2169⟩,⟨Z3018,Z6786,Z3018,Z3018⟩⟩,⟨⟨Z493,(R (R Z4469 u38 38) u102 102),Z493,Z493⟩,⟨Z1358,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1358,Z1358⟩,⟨(R u62 Z2358 62),Z5777,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z6903,Z3372,Z3372⟩⟩,⟨⟨Z699,(R Z4743 u76 76),Z699,Z699⟩,⟨(R u1 Z1668 1),(R Z5278 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,Z5986,Z2560,Z2560⟩,⟨Z3569,Z7081,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R Z7128 u28 28) u95 95),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),(R Z4779 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z5308,Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z6118,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z165,Z3830,Z7463,Z165⟩,⟨Z942,(R Z4899 u76 76),Z942,Z942⟩,⟨(R u7 Z1996 7),(R (R Z5606 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2854 120),Z6686,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4123 u84 84),(R (R Z7734 u28 28) u95 95),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5035,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2249 44),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u116 Z3106 116),Z6815,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z557,(R (R Z4523 u38 38) u102 102),Z557,Z557⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5172 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2427,(R Z5805 u107 107),Z2427,Z2427⟩,⟨Z3428,Z6947,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,Z7202,(R u65 Z26 65)⟩,⟨Z794,(R Z4836 u76 76),Z794,Z794⟩,⟨(R Z1813 u107 107),(R (R Z5456 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6310 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,Z7519,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4929,Z1023,Z1023⟩,⟨(R Z2055 u56 56),Z5649,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6735,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u84 84),Z7809,(R u1 Z398 1)⟩,⟨Z1203,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1203,Z1203⟩,⟨(R u44 Z2265 44),(R (R Z5737 u38 38) u102 102),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3211,(R Z6848 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z644 93),Z4570,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1541 126),(R (R Z5236 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2461 44),Z5830,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3475,(R Z7003 u95 95),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7265,(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z5474 u107 107),Z1845,Z1845⟩,⟨Z2757,(R Z6411 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),(R Z3983 u76 76),Z7558,(R u7 Z305 7)⟩,⟨Z1082,Z4989,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z5671,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z6761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4343,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u121 Z1276 121),(R Z5120 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z5761,Z2330,Z2330⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩,⟨⟨Z683,Z4666,Z683,Z683⟩,⟨Z1643,(R (R Z5263 u38 38) u102 102),Z1643,Z1643⟩,⟨(R u57 Z2518 57),Z5865,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7055,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,Z7382,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u26 Z879 26),(R (R Z4875 u76 76) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1911,Z5498,Z1911,Z1911⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6510,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4030 u76 76),Z7607,(R u71 Z328 71)⟩,⟨Z1116,(R (R Z5011 u38 38) u102 102),Z1116,Z1116⟩,⟨(R Z2185 u108 108),Z5692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3022 57),Z6794,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4476,Z503,Z503⟩,⟨(R Z1365 u28 28),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z5784,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z6918,Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z4747 u76 76),Z703,Z703⟩,⟨(R u65 Z1694 65),(R Z5283 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6002,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3575,(R Z7085 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7136 u28 28),(R u1 Z14 1)⟩,⟨Z761,(R (R Z4804 u76 76) u107 107),Z761,Z761⟩,⟨Z1762,Z5435,Z1762,Z1762⟩,⟨(R u116 Z2646 116),Z6142,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7491 u28 28),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R Z4908 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2860 120),Z6716,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7745 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5041,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2253 44),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4528 u38 38) u102 102),Z599,Z599⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5181 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2435,(R Z5812 u107 107),Z2435,Z2435⟩,⟨Z3445,Z6956,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7206 u95 95),(R u65 Z30 65)⟩,⟨Z804,(R Z4842 u76 76),Z804,Z804⟩,⟨(R Z1817 u107 107),(R (R Z5460 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2706 116),Z6354,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z7526 u28 28),(R Z270 u38 38)⟩,⟨(R Z1049 u29 29),Z4933,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u120 Z2073 120),(R (R Z5656 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6741,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4219 u107 107),Z7826,(R u65 Z422 65)⟩,⟨Z1210,(R Z5066 u84 84),Z1210,Z1210⟩,⟨Z2296,(R (R Z5742 u38 38) u102 102),Z2296,Z2296⟩,⟨(R Z3234 u64 64),Z6856,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z654,(R Z4599 u107 107),Z654,Z654⟩,⟨Z1562,(R (R Z5247 u38 38) u102 102),Z1562,Z1562⟩,⟨Z2482,Z5838,Z2482,Z2482⟩,⟨Z3501,Z7024,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7294,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z4861 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z5479 u107 107),Z1851,Z1851⟩,⟨(R Z2766 u125 125),Z6423,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4002 u76 76),(R Z7578 u28 28),(R u7 Z315 7)⟩,⟨(R Z1097 u30 30),(R Z4993 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,(R Z5676 u107 107),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6766,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4431,Z473,Z473⟩,⟨(R u26 Z1296 26),(R Z5128 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z687,Z4716,Z687,Z687⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5268 u107 107),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z5954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7063,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z7402 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,(R Z4881 u76 76),Z909,Z909⟩,⟨(R Z1921 u102 102),(R (R Z5587 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2836,(R Z6542 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),Z7624,(R u71 Z332 71)⟩,⟨Z1123,Z5017,Z1123,Z1123⟩,⟨(R u44 Z2194 44),Z5701,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3032 57),Z6798,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,Z4484,Z519,Z519⟩,⟨Z1376,(R Z5151 u84 84),Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R Z5790 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z6924,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4755 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2590 116),Z6026,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3610,Z7089,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7153,(R u1 Z18 1)⟩,⟨Z773,(R Z4808 u76 76),Z773,Z773⟩,⟨Z1768,Z5444,Z1768,Z1768⟩,⟨Z2651,Z6182,Z2651,Z2651⟩⟩,⟨⟨Z194,Z3861,Z7498,Z194⟩,⟨Z969,(R Z4914 u84 84),Z969,Z969⟩,⟨(R u71 Z2019 71),(R Z5623 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z6720,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4154 u84 84) u107 107),(R Z7753 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5046,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2257 44),(R (R Z5727 u38 38) u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6834,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4545 u38 38) u102 102),Z626,Z626⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z5210,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,⟨(R Z2448 u107 107),Z5818,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3452,Z6968,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨Z808,(R Z4848 u76 76),Z808,Z808⟩,⟨Z1822,Z5465,Z1822,Z1822⟩,⟨Z2722,(R Z6366 u95 95),Z2722,Z2722⟩⟩,⟨⟨Z290,Z3884,(R Z7534 u95 95),Z290⟩,⟨Z1056,Z4958,Z1056,Z1056⟩,⟨(R Z2078 u102 102),(R (R Z5661 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2942 57),Z6749,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4318,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1223 120),(R Z5072 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2316,(R (R Z5752 u38 38) u102 102),Z2316,Z2316⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6864,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4614 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1577 u29 29),Z5251,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5845,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3512,Z7039,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,Z7301,(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4866 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),Z5484,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2771 u125 125),Z6447,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4011 u76 76),(R (R Z7588 u28 28) u95 95),(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5002 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u44 Z2151 44),Z5682,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6780,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4446,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5137 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u125 125),Z5772,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z692,(R Z4739 u76 76),Z692,Z692⟩,⟨(R Z1658 u128 128),Z5273,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2548 121),Z5970,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7072 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7410,Z141⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4885 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5596,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6602,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),Z4074,(R Z7690 u28 28),(R u7 Z336 7)⟩,⟨Z1127,(R Z5022 u107 107),Z1127,Z1127⟩,⟨Z2207,(R (R Z5709 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u121 Z3046 121),Z6803,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4498,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1388 u95 95),(R (R Z5158 u84 84) u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2402,(R Z5795 u107 107),Z2402,Z2402⟩,⟨Z3412,Z6932,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4761 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨Z2611,Z6058,Z2611,Z2611⟩,⟨Z3615,Z7096,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7107,(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R (R Z4775 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z5302,Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z6110,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z162,Z3823,Z7437,Z162⟩,⟨Z926,(R Z4893 u76 76),Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z5602 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z6642,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z341 7),Z4091,Z7713,(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z5029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2246 44),(R (R Z5715 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3069 u107 107),Z6811,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z551,(R (R (R Z4518 u38 38) u102 102) u107 107),Z551,Z551⟩,⟨(R Z1393 u95 95),(R Z5166 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2423,(R Z5801 u107 107),Z2423,Z2423⟩,⟨Z3424,Z6940,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3668,Z7189,(R u65 Z23 65)⟩,⟨Z783,(R Z4830 u76 76),Z783,Z783⟩,⟨Z1788,Z5453,Z1788,Z1788⟩,⟨(R u116 Z2694 116),(R Z6254 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,Z7515,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4926 u38 38) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2052 u38 38),Z5632,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6732,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),Z7798,(R u1 Z389 1)⟩,⟨Z1187,(R Z5058 u84 84),Z1187,Z1187⟩,⟨(R u44 Z2262 44),(R (R Z5733 u38 38) u102 102),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3208 126),(R Z6843 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4554 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5217,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2453 u107 107),Z5824,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3470,(R Z6982 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,Z7241,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5471,Z1831,Z1831⟩,⟨Z2743,Z6390,Z2743,Z2743⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z3978 u76 76) u84 84),Z7547,(R Z298 u102 102)⟩,⟨Z1076,(R (R Z4980 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2105,Z5667,Z2105,Z2105⟩,⟨(R (R u57 Z2948 57) u58 58),Z6756,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4334 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5100 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2323,(R Z5757 u107 107),Z2323,Z2323⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨Z679,Z4642,Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5260 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5858,Z2507,Z2507⟩,⟨Z3525,Z7046,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7347,(R u65 Z71 65)⟩,⟨(R u26 Z873 26),(R (R Z4871 u76 76) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1894 u38 38),Z5490,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6474,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4022 u76 76),(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨Z1110,(R (R Z5007 u38 38) u102 102),Z1110,Z1110⟩,⟨Z2171,Z5688,Z2171,Z2171⟩,⟨(R u57 Z3019 57),Z6788,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z497,(R (R Z4470 u38 38) u102 102),Z497,Z497⟩,⟨Z1359,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1359,Z1359⟩,⟨(R u62 Z2360 62),Z5778,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩,⟨⟨Z700,(R Z4744 u76 76),Z700,Z700⟩,⟨(R u1 Z1672 1),(R Z5279 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R Z5990 u28 28),Z2579,Z2579⟩,⟨Z3570,Z7082,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R Z7129 u28 28),(R u1 Z11 1)⟩,⟨(R u71 Z746 71),(R Z4780 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u102 102),Z5309,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2643 116),(R Z6130 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z166,Z3833,Z7469,Z166⟩,⟨Z943,(R Z4900 u76 76),Z943,Z943⟩,⟨(R u7 Z1997 7),(R (R Z5607 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2855 120),Z6713,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R (R Z7736 u28 28) u95 95),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2250 44),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6817,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4524 u38 38) u102 102),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5173 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2429,(R Z5806 u107 107),Z2429,Z2429⟩,⟨Z3430,(R Z6949 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7203,(R u65 Z27 65)⟩,⟨Z798,(R (R (R Z4838 u38 38) u76 76) u102 102),Z798,Z798⟩,⟨Z1814,(R (R Z5457 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u116 Z2700 116),Z6330,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7522 u28 28) u95 95),Z247⟩,⟨Z1030,Z4930,Z1030,Z1030⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5653 u38 38) u102 102),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6737,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,Z7816,(R u65 Z415 65)⟩,⟨(R Z1205 u56 56),(R Z5063 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2266 44),(R (R Z5738 u38 38) u102 102),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3231,(R Z6849 u95 95),Z3231,Z3231⟩⟩,⟨⟨Z647,Z4587,Z647,Z647⟩,⟨(R u126 Z1542 126),Z5237,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,Z5833,Z2463,Z2463⟩,⟨Z3489,Z7017,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7273,(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1847 116),(R Z5475 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,(R Z6415 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),(R Z3990 u76 76),Z7560,(R u7 Z306 7)⟩,⟨Z1088,Z4990,Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5672 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6763,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u26 Z457 26),Z4367,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u121 Z1277 121),(R Z5121 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z5762,Z2332,Z2332⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩,⟨⟨Z684,Z4671,Z684,Z684⟩,⟨Z1644,(R (R Z5264 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u57 Z2521 57),Z5868,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z7058 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,Z7398,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 Z882 26),(R Z4876 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1914,Z5502,Z1914,Z1914⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6514,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4033 u76 76),Z7613,(R u71 Z329 71)⟩,⟨Z1118,(R Z5012 u107 107),Z1118,Z1118⟩,⟨(R Z2186 u108 108),Z5696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3029 57),Z6795,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,(R Z4478 u107 107),Z514,Z514⟩,⟨Z1369,(R (R Z5148 u84 84) u107 107),Z1369,Z1369⟩,⟨(R u126 Z2380 126),Z5785,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z6919,Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z4749 u76 76),Z704,Z704⟩,⟨(R u65 Z1695 65),(R Z5284 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u58 58),Z6006,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3579,(R Z7086 u95 95),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7145,(R u1 Z15 1)⟩,⟨Z770,(R Z4805 u76 76),Z770,Z770⟩,⟨(R Z1763 u102 102),Z5441,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2647 116),Z6150,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3858,Z7494,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z966 u84 84),(R Z4909 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z6717,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7747 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5042,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2254 44),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 Z3181 62),Z6831,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4531 u38 38) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1479 93),(R Z5182 u84 84),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2437,(R Z5813 u107 107),Z2437,Z2437⟩,⟨Z3446,Z6958,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z7208,(R u65 Z31 65)⟩,⟨(R Z805 u76 76),(R Z4843 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1818,(R (R Z5462 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6358,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z7528 u28 28),(R Z272 u38 38)⟩,⟨(R u93 Z1051 93),Z4935,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2074,(R (R Z5657 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u57 Z2938 57),Z6743,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4227,Z7831,(R u65 Z424 65)⟩,⟨(R u120 Z1212 120),(R Z5068 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,(R (R Z5745 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3254,Z6858,Z3254,Z3254⟩⟩,⟨⟨Z657,(R Z4600 u107 107),Z657,Z657⟩,⟨Z1563,Z5248,Z1563,Z1563⟩,⟨Z2484,Z5841,Z2484,Z2484⟩,⟨Z3503,Z7026,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R Z7297 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z4862 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1854 116),(R Z5480 u107 107),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2767 u125 125),Z6426,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4003 u76 76),Z7581,(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),Z4994,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2140 44),(R Z5678 u107 107),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z2961 121),Z6768,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R Z4435 u107 107),Z484,Z484⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5130 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z5767,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,(R Z6892 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z689,(R (R Z4733 u76 76) u84 84),Z689,Z689⟩,⟨(R (R Z1655 u95 95) u128 128),Z5270,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u121 Z2542 121),Z5958,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z7067,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z7403,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4882 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z5588,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2838,(R Z6550 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),(R Z4044 u76 76),(R Z7633 u28 28),(R u71 Z333 71)⟩,⟨Z1124,Z5019,Z1124,Z1124⟩,⟨(R u44 Z2196 44),Z5703,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3033 57),Z6799,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4486,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,(R Z5155 u84 84),Z1377,Z1377⟩,⟨(R u126 Z2393 126),(R Z5791 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2598 116),Z6030,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3611,Z7090,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7155,(R u65 Z19 65)⟩,⟨Z774,(R Z4809 u76 76),Z774,Z774⟩,⟨Z1771,Z5446,Z1771,Z1771⟩,⟨Z2656,(R Z6194 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7502 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z4915 u84 84),Z971,Z971⟩,⟨(R u71 Z2021 71),Z5625,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,Z6723,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z369 71),(R Z4159 u84 84),(R Z7769 u95 95),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5049,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2258 44),(R (R Z5728 u38 38) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3204 126),Z6838,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4546 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z5211 u38 38) u102 102),(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,⟨(R Z2449 u107 107),Z5819,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3454,(R Z6972 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7219,Z35⟩,⟨(R Z809 u76 76),(R (R (R Z4849 u38 38) u76 76) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u44 Z1823 44),Z5466,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2731,Z6370,Z2731,Z2731⟩⟩,⟨⟨Z294,Z3885,(R Z7536 u95 95),Z294⟩,⟨(R u93 Z1058 93),Z4961,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R (R Z5662 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u57 Z2944 57),Z6750,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2318,(R Z5753 u107 107),Z2318,Z2318⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6866,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4616 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1578,Z5253,Z1578,Z1578⟩,⟨(R (R Z2503 u108 108) u128 128),Z5848,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3517,Z7040,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7302,(R u65 Z67 65)⟩,⟨Z859,(R Z4867 u76 76),Z859,Z859⟩,⟨(R u116 Z1863 116),Z5486,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2772,Z6450,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),(R Z4012 u76 76),(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨Z1104,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1104,Z1104⟩,⟨Z2154,Z5683,Z2154,Z2154⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6782,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4450,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1341,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1341,Z1341⟩,⟨Z2348,Z5773,Z2348,Z2348⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨Z693,(R (R (R Z4740 u38 38) u76 76) u102 102),Z693,Z693⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z5974,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z7074,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z153,Z3809,Z7412,Z153⟩,⟨(R Z915 u90 90),(R Z4887 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5598 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4079 u38 38) u102 102),(R Z7696 u28 28),(R u7 Z337 7)⟩,⟨Z1128,(R Z5023 u107 107),Z1128,Z1128⟩,⟨Z2215,(R (R Z5710 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u121 Z3048 121),Z6805,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4506,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1389 u95 95),(R (R Z5159 u84 84) u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2404,(R Z5796 u107 107),Z2404,Z2404⟩,⟨Z3413,Z6933,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4762 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u38 38),Z5293,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,(R Z6062 u28 28),Z2613,Z2613⟩,⟨Z3616,(R Z7097 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7121,(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R Z4776 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z5305,Z1752,Z1752⟩,⟨(R Z2638 u52 52),Z6114,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z163,Z3824,(R Z7446 u28 28),Z163⟩,⟨Z938,(R Z4896 u76 76),Z938,Z938⟩,⟨(R u7 Z1993 7),(R (R Z5603 u38 38) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2852 120),Z6654,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4095,Z7717,(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2247 44),(R (R Z5716 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3071,Z6812,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1427,(R Z5167 u84 84),Z1427,Z1427⟩,⟨Z2425,(R Z5802 u107 107),Z2425,Z2425⟩,⟨Z3425,Z6941,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,Z7191,(R u65 Z24 65)⟩,⟨Z787,(R Z4832 u76 76),Z787,Z787⟩,⟨Z1790,(R (R Z5454 u38 38) u102 102),Z1790,Z1790⟩,⟨(R u116 Z2695 116),Z6294,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,Z7516,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z4927,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5636,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6733,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4176 u84 84),Z7800,(R u1 Z392 1)⟩,⟨Z1193,(R Z5060 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2263 44),(R (R Z5734 u38 38) u102 102),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u126 Z3209 126),(R Z6845 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4555 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5220,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R Z7250 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u44 Z1833 44),Z5472,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2744,Z6406,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3979 u76 76) u84 84),Z7549,(R u7 Z302 7)⟩,⟨Z1077,(R Z4982 u107 107),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z5668,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6757,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R Z4335 u107 107),Z453,Z453⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5117 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2325,(R Z5759 u107 107),Z2325,Z2325⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨Z680,Z4647,Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5261 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z5859,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,Z7050,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z87,Z3778,(R Z7364 u95 95),Z87⟩,⟨(R u26 Z875 26),(R (R Z4872 u76 76) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1897,Z5492,Z1897,Z1897⟩,⟨(R u126 Z2803 126),(R Z6494 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4023 u76 76),(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨Z1113,(R (R Z5008 u38 38) u102 102),Z1113,Z1113⟩,⟨Z2180,Z5689,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6792,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R (R Z4471 u38 38) u102 102),Z499,Z499⟩,⟨(R Z1363 u28 28),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2364 62),Z5779,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨Z701,(R Z4745 u76 76),Z701,Z701⟩,⟨(R u65 Z1689 65),(R Z5280 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5994 u95 95),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3572,Z7083,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7132 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z4782 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),Z5312,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2644 116),(R Z6134 u95 95),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3835,Z7473,(R (R Z188 u76 76) u84 84)⟩,⟨Z954,(R Z4903 u76 76),Z954,Z954⟩,⟨(R u71 Z2007 71),(R Z5608 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2856 120),Z6714,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4138 u84 84),(R Z7741 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5037,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2251 44),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6818,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4526 u38 38) u102 102),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5176 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R Z5807 u107 107),Z2430,Z2430⟩,⟨Z3441,Z6952,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,Z7204,(R u65 Z28 65)⟩,⟨Z799,(R Z4839 u76 76),Z799,Z799⟩,⟨(R Z1815 u107 107),(R (R Z5458 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6338,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z268,Z3878,(R Z7523 u28 28),Z268⟩,⟨(R Z1044 u29 29),Z4931,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2061,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2061,Z2061⟩,⟨(R u120 Z2920 120),(R Z6738 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4207,Z7822,(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),(R (R Z5064 u84 84) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2267 44),(R (R Z5739 u38 38) u102 102),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R Z3232 u64 64),(R Z6851 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z652,(R Z4594 u107 107),Z652,Z652⟩,⟨(R u126 Z1546 126),Z5241,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2472 44),Z5834,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3498,Z7019,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7277,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z4859 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z5476 u107 107),Z1848,Z1848⟩,⟨Z2761,Z6418,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),(R Z3991 u76 76),Z7565,(R u7 Z308 7)⟩,⟨Z1089,(R (R Z4991 u38 38) u102 102),Z1089,Z1089⟩,⟨(R u121 Z2128 121),(R Z5673 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6764,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4422,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5125 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,Z5763,Z2334,Z2334⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨Z685,Z4704,Z685,Z685⟩,⟨Z1646,(R (R Z5266 u38 38) u102 102),Z1646,Z1646⟩,⟨(R u121 Z2535 121),Z5871,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z7060,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,Z7400,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 Z884 26),(R Z4877 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1919 u102 102),Z5504,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z2816 126),(R (R Z6534 u28 28) u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4034 u76 76),Z7615,(R u71 Z330 71)⟩,⟨Z1119,Z5015,Z1119,Z1119⟩,⟨Z2187,Z5697,Z2187,Z2187⟩,⟨(R u57 Z3030 57),(R Z6796 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,Z4481,Z515,Z515⟩,⟨Z1370,(R Z5149 u84 84),Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z5788,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨Z705,(R Z4750 u76 76),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6010,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3606,Z7087,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7147,(R u1 Z16 1)⟩,⟨Z771,(R Z4806 u76 76),Z771,Z771⟩,⟨(R Z1764 u102 102),Z5442,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2648 116),Z6158,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3859,Z7495,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z967 u84 84),(R (R (R Z4910 u38 38) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5617 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,Z6718,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z366 71),(R Z4150 u84 84),(R Z7749 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5043,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2255 44),(R (R Z5725 u38 38) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 Z3182 62),Z6832,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z621,(R (R Z4535 u38 38) u102 102),Z621,Z621⟩,⟨(R u93 Z1481 93),(R Z5188 u84 84),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2441,(R Z5816 u107 107),Z2441,Z2441⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7212,(R u65 Z32 65)⟩,⟨(R Z806 u76 76),(R Z4845 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1819,(R (R Z5463 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6362 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z285,Z3882,(R Z7530 u28 28),Z285⟩,⟨Z1053,(R (R Z4955 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u120 Z2075 120),(R (R Z5658 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2939 57),Z6745,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4230,Z7847,(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),(R Z5069 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,(R (R Z5748 u38 38) u102 102),Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z6860,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R Z4602 u107 107),Z663,Z663⟩,⟨Z1571,(R Z5249 u107 107),Z1571,Z1571⟩,⟨Z2489,Z5842,Z2489,Z2489⟩,⟨Z3505,Z7035,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,Z7299,(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4863 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1856 116),Z5481,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2769 u125 125),Z6430,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4006 u38 38) u76 76) u102 102),Z7582,(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),Z5000,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2147 44),(R Z5679 u107 107),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u121 Z2962 121),Z6772,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4439,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5134 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),Z5768,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4734 u76 76),Z690,Z690⟩,⟨(R (R Z1656 u95 95) u128 128),Z5271,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R u121 Z2544 121),Z5962,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,Z7068,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,Z7405,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4883 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1923,Z5590,Z1923,Z1923⟩,⟨Z2839,(R Z6558 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4047 u76 76),(R Z7651 u28 28),Z334⟩,⟨Z1125,Z5020,Z1125,Z1125⟩,⟨(R u44 Z2198 44),Z5707,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3034 57),Z6800,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4490,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1381,(R Z5156 u84 84),Z1381,Z1381⟩,⟨(R Z2396 u102 102),(R Z5792 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4758 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2599 116),Z6046,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3612,Z7092,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7179 u95 95),(R u65 Z20 65)⟩,⟨Z777,(R (R (R Z4827 u38 38) u76 76) u102 102),Z777,Z777⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨Z2658,Z6206,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7506,(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z4917 u84 84),Z973,Z973⟩,⟨(R u71 Z2022 71),Z5626,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2877,Z6724,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R Z4162 u84 84),(R Z7771 u95 95),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2259 44),(R (R Z5730 u38 38) u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3205 126),(R (R Z6839 u28 28) u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,(R (R Z4547 u38 38) u102 102),Z629,Z629⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z5213 u107 107),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩,⟨(R Z2450 u107 107),Z5821,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3456,(R Z6973 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7220,(R u1 Z36 1)⟩,⟨(R Z810 u76 76),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨Z2735,Z6374,Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z3886,Z7539,(R Z295 u102 102)⟩,⟨(R u93 Z1064 93),Z4962,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),(R Z5663 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R (R Z4327 u38 38) u102 102),Z436,Z436⟩,⟨(R u120 Z1228 120),(R (R Z5093 u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2319,(R Z5754 u107 107),Z2319,Z2319⟩,⟨(R (R Z3263 u95 95) u125 125),Z6868,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4619 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1579 u29 29),Z5257,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2504 u128 128),Z5852,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3519,Z7042,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7314,(R u65 Z68 65)⟩,⟨Z864,(R (R Z4868 u76 76) u107 107),Z864,Z864⟩,⟨(R Z1866 u108 108),Z5487,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2777 62),(R Z6454 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4014 u76 76) u107 107),(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5004 u38 38) u102 102),Z1105,Z1105⟩,⟨(R Z2161 u58 58),Z5685,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4462,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1352,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1352,Z1352⟩,⟨(R u62 Z2351 62),Z5774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z4741 u76 76),Z695,Z695⟩,⟨(R u1 Z1663 1),Z5276,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z5978,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,Z7075,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z156,Z3818,(R Z7413 u28 28),Z156⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4888 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),Z6610,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4082,(R Z7698 u95 95),(R u7 Z338 7)⟩,⟨Z1129,(R Z5024 u107 107),Z1129,Z1129⟩,⟨(R u44 Z2243 44),(R (R Z5711 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3055 121),Z6807,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z547,Z4508,Z547,Z547⟩,⟨(R Z1390 u95 95),(R (R Z5160 u84 84) u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2407,(R Z5797 u107 107),Z2407,Z2407⟩,⟨Z3415,(R Z6936 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4766 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u38 38),Z5294,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2630,Z6070,Z2630,Z2630⟩,⟨Z3617,Z7099,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38957 ok38957)
