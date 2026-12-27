import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s41363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 7010555462912068419604) (lf 90117)) (node (lf 57727112224777) (lf 7822284264148849655836) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 126456722931776) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 1103486373316771876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112161729912964) (lf 85763786211335) (lf 8560172043696106668064) (lf 112161729912964)) (node (lf 2523156) (lf 1026915279751708712) (lf 2523156) (lf 2523156)) (node (lf 1531274456545656852) (lf 9371981929517390020684) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8121147447) (lf 138004682702958) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 1026906483658555416) (lf 936857586492899398) (lf 18143619751945)) (node (lf 106115691421873) (lf 17046683688) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832853149) (lf 9372063007504822370404) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 1044919782924828680) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 1026937269984591896) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670170696942895236) (lf 8265060179407863906358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162274341) (lf 1130496974890811412) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260711) (lf 8559955859918876213260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3408225) (lf 6493974572352735019030) (lf 1597587)) (node (lf 11068532859376786292772) (lf 7822338307344378200092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 8265096218100487585864) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 1103489671985922086) (lf 1941613) (lf 1941613))) (node (node (lf 5435957257) (lf 1008892084880637963) (lf 936849888569327652) (lf 5435957257)) (node (lf 135802102669479) (lf 1008911876090232872) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 9371954912317672259668) (lf 14967005335) (lf 14967005335)) (node (lf 206716307161192) (lf 1130525565414785092) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 139646432772120) (lf 8560226107782356140102) (lf 18143888236565)) (node (lf 9445602264933595545776) (lf 7822338316140471222316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202833862875) (lf 137999715434504) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 855775192826560520) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 15033171992) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1008906379203444790) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003056068993060733092) (lf 1103473178237517846) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 7674584201973245181964) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 9371900838335818137628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502292496) (lf 9150611991234194735176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1648378493627318350) (lf 1130507971483648042) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 12013756563) (lf 954868679756480523) (lf 1071957877524906022) (lf 12013756563)) (node (lf 16644513974) (lf 981901273039798312) (lf 16644513974) (lf 16644513974)) (node (lf 51133398278171) (lf 123159932829786) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056413) (lf 1130525566220091472) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230797) (lf 1116992771199516696) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 119858310889516) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 138002668584968) (lf 15101321377) (lf 15101321377)) (node (lf 3178773) (lf 122058139484168) (lf 3178773) (lf 3178773))) (node (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012101) (lf 8265042170506912530496) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777063) (lf 1130493676758532122) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 8781559983183671934988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3539321) (lf 828752502127362080) (lf 106507)) (node (lf 1071961176731369638) (lf 1035913683316555804) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14295916739) (lf 8412697194487219961932) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 1103492971191943216) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 8560145030894435418160) (lf 954848892909928580)) (node (lf 69823350956087) (lf 123152416636968) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956382669815962) (lf 9150612004428334268512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1720444884563640414) (lf 1071933684510195720) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228128799) (lf 1008916274136809496) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 7822284278442500816950) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 134702523580428) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 1044957166320730120) (lf 3326235) (lf 3326235))) (node (node (lf 10846928731713944436742) (lf 8043555121041219354652) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 1130500274231050272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7305631310497920057364) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3490133) (lf 891813891221798932) (lf 548871)) (node (lf 7181017131) (lf 8486367050803601473564) (lf 7181017131) (lf 7181017131)) (node (lf 130306155323589) (lf 1144019866924957760) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542600) (lf 1130525563267301412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253969) (lf 105557411430407) (lf 6494001601647080685604) (lf 253969)) (node (lf 34638307581975) (lf 1116987273641295912) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803989) (lf 136353133035596) (lf 14832803989) (lf 14832803989)) (node (lf 17114800375) (lf 1130514569895690302) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946378259) (lf 1116978477548142616) (lf 936859785516154954) (lf 1946378259)) (node (lf 141300197744825) (lf 8412535047308448284716) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 139653412798566) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 891800691847462920) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 1117009263874179096) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027628456416746422278) (lf 9371864823832450269238) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134568224772871192612) (lf 1130507970007253012) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162411) (lf 7674521151578461880332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3539297) (lf 828753600967917590) (lf 872488965)) (node (lf 97318390292621) (lf 8486421093999130017820) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 8265123239698251857992) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 1103492970520854566) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 1144000075715018759) (lf 8781695104366632828964) (lf 1204243)) (node (lf 105015642742935) (lf 918844280247222312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843413) (lf 9371972926716181774420) (lf 1843413) (lf 1843413)) (node (lf 16712130793) (lf 1130514570432561222) (lf 16712130793) (lf 16712130793))) (node (node (lf 51129237069845) (lf 94565113888792) (lf 8560226109981379395658) (lf 51129237069845)) (node (lf 9445602263833815416992) (lf 918828889097732140) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 138000118136840) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1071947978161569800) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 15301640216) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 8486529194683838267446) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 138001058545686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424565) (lf 7453250294686092181516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3342703) (lf 8560036932408750424090) (lf 73735)) (node (lf 8707709974640019669132) (lf 119857237147676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 1117002666804592712) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114718439) (lf 1130517867088445482) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677893651) (lf 1116998268757737479) (lf 8781695105466144456742) (lf 1677893651)) (node (lf 21072691242) (lf 116555346772008) (lf 21072691242) (lf 21072691242)) (node (lf 50033349713947) (lf 125358956118106) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105565) (lf 1103509466953613406) (lf 2105565) (lf 2105565))) (node (node (lf 103914654638221) (lf 954868679756480536) (lf 103914654638221) (lf 103914654638221)) (node (lf 8338874188302428700867) (lf 1026915280154820652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 134706147213320) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 891820483057057800) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 918820090991149084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 7822338327135587500096) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 138001058578458) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408193) (lf 828744804740546580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 3391869) (lf 8560036935707285307424) (lf 1155085)) (node (lf 35737416572945) (lf 10469851164) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 9371927886321861476428) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 1130525564072607792) (lf 2056403) (lf 2056403))) (node (node (lf 116558702747780) (lf 139646433312779) (lf 882809992917844030) (lf 116558702747780)) (node (lf 11732696719620923899934) (lf 1035953265466703912) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6241869901) (lf 9371981940512506298464) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106302) (lf 792714901499052040) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375596059) (lf 13422362648) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8486367065097252634678) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1130517865075179532) (lf 15369789635) (lf 15369789635)) (node (lf 3473693) (lf 5903624713299868942348) (lf 3473693) (lf 3473693))) (node (node (lf 15503515811) (lf 7084369465202851627036) (lf 15503515811) (lf 15503515811)) (node (lf 59928551710733) (lf 9150566950839874437184) (lf 59928551710733) (lf 59928551710733)) (node (lf 57731273498665) (lf 1130514567882424352) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195211) (lf 8781370836397368541204) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 1071957876316946452) (lf 286739)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7822338331533634011208) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030211084331) (lf 1103475378334548006) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647199) (lf 123151744958475) (lf 8781397866791225835556) (lf 647199)) (node (lf 1396180759362191382) (lf 1008906378532012072) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1728711) (lf 8412697198885266473044) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 1103509464806129726) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590831888008332066826) (lf 109955994943512) (lf 1071971072872398928) (lf 85232590831888008332066826)) (node (lf 106115557171377) (lf 9371765739143089799212) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701915) (lf 139654620758136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326211) (lf 765702099425329160) (lf 3326211) (lf 3326211))) (node (node (lf 87046201075363972919820304) (lf 1035947767908483096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497681093) (lf 1130525562193559572) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1071957876451164182) (lf 1409392645)) (node (lf 130303739125901) (lf 9371864809538799108124) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9150566955237920948296) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 1103503965637296166) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 327687) (lf 8560081975002093977638) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 954875276826345512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 1117009263874359380) (lf 2040033) (lf 2040033)) (node (lf 16712016057) (lf 1103509465343000646) (lf 16712016057) (lf 16712016057))) (node (node (lf 10478164982626875817996) (lf 900819985864507416) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5570601027) (lf 8043735273822407524396) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348640) (lf 16845832200) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260685) (lf 855780690384781320) (lf 3260685) (lf 3260685))) (node (node (lf 15235080355) (lf 15435874328) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 126456051843126) (lf 114912455614661) (lf 114912455614661)) (node (lf 65428391780391) (lf 1130514567211335702) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359031) (lf 855785093665898508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3506547) (lf 7453250302382673575962) (lf 22541666230281)) (node (lf 1564849) (lf 1008892085552283676) (lf 1564849) (lf 1564849)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 981901273039798283) (lf 1044936280029069354) (lf 46731190542357)) (node (lf 12953559213) (lf 1008926169741606952) (lf 12953559213) (lf 12953559213)) (node (lf 12765561280206010400794) (lf 14630600794) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2007229) (lf 666609712007053320) (lf 2007229) (lf 2007229))) (node (node (lf 6936696433977169445004) (lf 1035933474257109016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412161093) (lf 126455380754476) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 1103464381473275916) (lf 15101206689) (lf 15101206689)) (node (lf 3326231) (lf 909835981346619400) (lf 3326231) (lf 3326231))) (node (node (lf 125355869642914) (lf 1026906483658653724) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 112163071557696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 1130514567479771162) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 7010456383720266088468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 855785095008075808) (lf 81000834017446539126980612)) (node (lf 1369129474381381648) (lf 139648446742556) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 51132995625029) (lf 123158993305676) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 1130534360165761072) (lf 1728691) (lf 1728691))) (node (node (lf 10256632912558071889926) (lf 774704900767711256) (lf 999903583229689918) (lf 10256632912558071889926)) (node (lf 17114325175) (lf 126450951569448) (lf 17114325175) (lf 17114325175)) (node (lf 6510321693) (lf 136354475212896) (lf 6510321693) (lf 6510321693)) (node (lf 17249067257) (lf 747680004065902600) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 1026932871938015256) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9371810780636921724982) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 1130534357749841932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553))) (node (node (lf 26940786663461) (lf 8043600157037493141532) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 1008911876761583680) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500738633) (lf 1130534359092019232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 8560027921910960783380) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 8560181044298291658772) (lf 1204357)) (node (lf 59926403964965) (lf 8486403079600620503068) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 112163608428616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076604459) (lf 134702523793446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 864776894657298443) (lf 8560081973902582349860) (lf 3288473613)) (node (lf 105015777091751) (lf 900825483422728232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 8412724220483030745172) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943))) (node (node (lf 14631010459) (lf 123151745089560) (lf 7674737355146901635140) (lf 14631010459)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393756454942) (lf 137998775795720) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3514795) (lf 1044925280483049480) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531868) (lf 1144034160575987736) (lf 123158188531868) (lf 123158188531868)) (node (lf 126457260597442) (lf 981884781439172662) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108474179749) (lf 1130488178931875862) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 828750301761896460) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 7674755344256643710998) (lf 4630814725)) (node (lf 103915728511117) (lf 8486457122796149047324) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 123158724870216) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324327) (lf 1130534359494672422) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 909828290939273254) (lf 14161191059)) (node (lf 136902151184567) (lf 1035940071326973992) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950537) (lf 9372062998708729348180) (lf 16711950537) (lf 16711950537)) (node (lf 893021) (lf 1130525565817438282) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 1008906378532012056) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 9371900847131911159852) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212113) (lf 134703462531080) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244303) (lf 107764488110088) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 139646433312792) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1144014369366818870) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643271) (lf 1103509462121775126) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 936849886958714892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 936849887898239002) (lf 79791760533807327459983364)) (node (lf 1958059) (lf 1026906484061798428) (lf 1958059) (lf 1958059)) (node (lf 6107586579) (lf 116561923440716) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 1103489672657010736) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 1144034160575987723) (lf 882806693846089776) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 139652607492186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445858999802391134396) (lf 101164465094664) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 8117414155484147122316) (lf 1144019866924613656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 136350985551916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130494775330652172) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 936859778536783880) (lf 3162395) (lf 3162395))) (node (node (lf 125355869642884) (lf 1144000075715117084) (lf 125355869642884) (lf 125355869642884)) (node (lf 13691871426) (lf 8265096213702441074752) (lf 13691871426) (lf 13691871426)) (node (lf 9076870068535266394278) (lf 1130534358689366042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342661) (lf 6493974571253223391252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835717) (lf 3408255) (lf 936849888300892192) (lf 112711552835717)) (node (lf 12282388643) (lf 900814488306286632) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456545771588) (lf 125358016593996) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2007253) (lf 134704134553680) (lf 2007253) (lf 2007253))) (node (node (lf 12215050386) (lf 918820090991050776) (lf 936856486981271620) (lf 12215050386)) (node (lf 175926223028272) (lf 868392) (lf 175926223028272) (lf 175926223028272)) (node (lf 105180088500219139439820828) (lf 15301689444) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249018049) (lf 765696601867108360) (lf 17249018049) (lf 17249018049))) (node (node (lf 53328528793625) (lf 1117004865827602456) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182341) (lf 8412616117599299239990) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520133) (lf 1130491477332590612) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178789) (lf 7305577262904345001996) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128487) (lf 9150404801462079504412) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 125357211287616) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 1103478676735262756) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 6494019607249497178132) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 8560081965106489327636) (lf 155653)) (node (lf 57727649128457) (lf 8043645193033766928412) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793849485) (lf 9371981922920320254016) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899593) (lf 1130507971080994852) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112161730035853) (lf 85763786211339) (lf 7674737335355692335136) (lf 112161730035853)) (node (lf 20669825044) (lf 1035922479140667432) (lf 20669825044) (lf 20669825044)) (node (lf 14295916741) (lf 13691076684) (lf 14295916741) (lf 14295916741)) (node (lf 8523800679) (lf 1103489673596534846) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261025489527685128) (lf 1035913683047514136) (lf 999907981276201030) (lf 1261025489527685128)) (node (lf 106115691421857) (lf 1144050653250650152) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305045) (lf 15435907174) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 747685501624123400) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293661) (lf 1035944469373550616) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 8412634131997808754742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568226422340206660) (lf 1130500273425743892) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3440993) (lf 828750302432985110) (lf 1597603)) (node (lf 11068532857727317475340) (lf 8043699236229295472668) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 8412670170690432434248) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 1130511269750145062) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 1044936279626416164) (lf 3288604689)) (node (lf 105015642841255) (lf 1026926274868150312) (lf 105015642841255) (lf 105015642841255)) (node (lf 14161600663) (lf 1026937270387376212) (lf 14161600663) (lf 14161600663)) (node (lf 25233924214) (lf 1103509465208782916) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 864785690750451736) (lf 8560289158177139441734) (lf 18143888236557)) (node (lf 9445602264933595545760) (lf 8043699245025388494892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114603743) (lf 134701314785288) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 936839987327189000) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1117015860944044056) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 123157516910646) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 1130494776001740822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 8560027917512914272268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 7305631313796454940698) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 8265123215508996046876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 9371972920119112007752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1648386740300103758) (lf 1130511270018580522) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 14161240211) (lf 1008911876090232839) (lf 8560145025396877279270) (lf 14161240211)) (node (lf 136352328261814) (lf 1008922871206674472) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 9150593986731289870426) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056381) (lf 1103509466014089296) (lf 2056381) (lf 2056381))) (node (node (lf 88521223348365) (lf 1144014369366392856) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 138003608223752) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 127555697704968) (lf 3195157) (lf 3195157))) (node (node (lf 6778331173) (lf 819740897712603164) (lf 6778331173) (lf 6778331173)) (node (lf 15638077641) (lf 8412616123096857378880) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 1130494776270176282) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244351) (lf 8560226075896518934540) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3187075) (lf 8560027928508030550048) (lf 221195)) (node (lf 1450033) (lf 126454307012636) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8486484170782192386124) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 116558702747794) (lf 1144040757645852683) (lf 7674737344151785357360) (lf 116558702747794)) (node (lf 69823350956063) (lf 15033172008) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 9371972933313251541088) (lf 1810525) (lf 1810525)) (node (lf 1720444884563640382) (lf 720657306387382280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375612447) (lf 1026930672914726936) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 8043645207327418089526) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024067) (lf 1103486371706159116) (lf 6913024067) (lf 6913024067)) (node (lf 3375389) (lf 1071984262045827080) (lf 3375389) (lf 3375389))) (node (node (lf 10847144904496058220550) (lf 8412490002516081475612) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921925) (lf 8265123235300205346880) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 138001058627616) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 7453205263087864905748) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 936849887495585812) (lf 155659)) (node (lf 10994736873683535806474) (lf 864776897476165660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020816129425608) (lf 1103509463061299236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647185) (lf 105557411430411) (lf 828753601907441700) (lf 647185)) (node (lf 65425170161703) (lf 1144008871808172072) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295802005) (lf 139651667968076) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 1103496270666399806) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 1144000075715018776) (lf 1044946176573243466) (lf 6107144219)) (node (lf 106115691323553) (lf 819749697295401004) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832803997) (lf 16643981418) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 936836688792256520) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293649) (lf 1144030862041055256) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134568226422339960868) (lf 1130512368053829652) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 855785094336987158) (lf 1409359877)) (node (lf 103915460059301) (lf 918820093004709916) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 8412697192288196706376) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 1130514568285077542) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 1144000075715018763) (lf 828755801064947750) (lf 1543675923)) (node (lf 135802505322647) (lf 954873077803057192) (lf 135802505322647) (lf 135802505322647)) (node (lf 1745097) (lf 126458065109076) (lf 1745097) (lf 1745097)) (node (lf 16712130745) (lf 1103496271203270726) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888187405) (lf 11543085080) (lf 8560289163674697580624) (lf 18143888187405)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 134701985955848) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178765) (lf 792726996127137800) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 1117018059967332376) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 1026920777712959542) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 1130507970141470742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473717) (lf 8560054939110678544396) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3482023) (lf 828755800259641370) (lf 188423)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027423944) (lf 1144024264971468872) (lf 14027423944) (lf 14027423944)) (node (lf 17047609574) (lf 1130525563669954602) (lf 17047609574) (lf 17047609574))) (node (node (lf 1946329107) (lf 1144019866924613643) (lf 828759099868315690) (lf 1946329107)) (node (lf 21072691226) (lf 14227767336) (lf 21072691226) (lf 21072691226)) (node (lf 12765570287955625001034) (lf 1035947768177016922) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105533) (lf 1130534363252768862) (lf 2105533) (lf 2105533))) (node (node (lf 121506840682637) (lf 981890277923356696) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 125355869110316) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 138004682096648) (lf 15101304993) (lf 15101304993)) (node (lf 3227927) (lf 909834881834975240) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565667) (lf 954848888546983964) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8043699256020504772672) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 1130507970409906202) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 8559964871516177481748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 828755800662294560) (lf 42334217805837)) (node (lf 11215908654132547092496) (lf 1116978477548781596) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14698569923) (lf 8412724216084984234060) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 1103509463866605616) (lf 2056371) (lf 2056371))) (node (node (lf 30238650343447) (lf 16643981323) (lf 891817192172601406) (lf 30238650343447)) (node (lf 12953575607) (lf 15301640232) (lf 12953575607) (lf 12953575607)) (node (lf 6241869853) (lf 15033253984) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099733975230) (lf 101165002031112) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112407) (lf 1144024264971190296) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 864791191127326774) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 1130525561656688652) (lf 15369789603) (lf 15369789603)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077))) (node (node (lf 127005875298467) (lf 7379517370382741323804) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 9371927879724791709760) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755017) (lf 1130517866417356832) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244363) (lf 6125057704176870785044) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 8560145015501272629268) (lf 548883)) (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 8043699260418551283784) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930565173291) (lf 1130496976098770982) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 9961593097067841011718) (lf 7113736203) (lf 828755800930730020) (lf 9961593097067841011718)) (node (lf 105015777091763) (lf 1026920777309929512) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 119860995244116) (lf 1728663) (lf 1728663)) (node (lf 2089207) (lf 1130531062570352702) (lf 2089207) (lf 2089207))) (node (node (lf 120407060603027) (lf 112155286634520) (lf 1044957171689521246) (lf 120407060603027)) (node (lf 106115557171361) (lf 8412580083304722071596) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825498701855) (lf 134699569741832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 792723697592205320) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 119853881704472) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512067) (lf 9371900852629469298742) (lf 13490512067) (lf 13490512067)) (node (lf 130307497681061) (lf 1103509461987557396) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391789) (lf 7674539165976971395084) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 7453367393773962166294) (lf 2483134469)) (node (lf 103915728511141) (lf 8043735265026314502172) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 9371927884122838220872) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 1130525563401519142) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 327691) (lf 855785095410728998) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 981896874993221672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040009) (lf 1144030862041235540) (lf 2040009) (lf 2040009)) (node (lf 9445854497302812360888) (lf 1103512763877933126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164980977407000588) (lf 918834384642424856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600452128) (lf 138001460477960) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 1044931877552914440) (lf 3326221) (lf 3326221))) (node (node (lf 12013887651) (lf 1144040757645852696) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 9371981917422762115126) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 1103496267982045206) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 882806691430170636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 828759098794573850) (lf 40134926016521)) (node (lf 1958065) (lf 123155772080156) (lf 1958065) (lf 1958065)) (node (lf 6107603027) (lf 8265096220299510841420) (lf 6107603027) (lf 6107603027)) (node (lf 203417570787410) (lf 134702523875376) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 5704458261) (lf 14227767307) (lf 1071957877793341482) (lf 5704458261)) (node (lf 12953559197) (lf 1035947767908483112) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287405265141786) (lf 1117012562409242714) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1941725) (lf 738667307118723080) (lf 1941725) (lf 1941725))) (node (node (lf 8117288054694580748428) (lf 105560230330392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530505183301) (lf 11543593004) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821409) (lf 1130488178260787212) (lf 17248821409) (lf 17248821409)) (node (lf 3408153) (lf 936857579513495560) (lf 3408153) (lf 3408153))) (node (node (lf 1026915284114751620) (lf 85769020833820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 9150503900445091135552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 1130517866014703642) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 7674539170375017906196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 81000834017453136398098442) (lf 3539325) (lf 882806692772347936) (lf 81000834017453136398098442)) (node (lf 11215908654132547092496) (lf 9372062967922403770396) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 51132995624981) (lf 9150593979034708475980) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 134702926594110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856673923078) (lf 819740897712504856) (lf 1044939579503476798) (lf 10256632915856673923078)) (node (lf 139650863194294) (lf 15435874344) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 139653010145376) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 792716001010696200) (lf 17249067233) (lf 17249067233))) (node (node (lf 18144022470681) (lf 1035940071326973976) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377247941) (lf 7527172402059630149686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1103464382010146836) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 828743704692031500) (lf 3244321) (lf 3244321))) (node (node (lf 22542605918217) (lf 8264961085922410414108) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738601) (lf 1103473179177041956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391821) (lf 6494001592850987663380) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 7674755343157132083220) (lf 1335429)) (node (lf 26941055082509) (lf 109961632350236) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 9150503904843137646664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164705535475786) (lf 138001058676774) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5435957261) (lf 918820090991050763) (lf 8781442902787499622436) (lf 5435957261)) (node (lf 105015777091735) (lf 918839882200645672) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 8486511196778003169364) (lf 2023623) (lf 2023623)) (node (lf 2023607) (lf 1103492972534120516) (lf 2023607) (lf 2023607))) (node (node (lf 119857237680274) (lf 125351036780568) (lf 8560181070686570725444) (lf 119857237680274)) (node (lf 141300197695649) (lf 9371810775139363586092) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913288357932668928030) (lf 137999044263944) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3547567) (lf 1071946878649925640) (lf 3547567) (lf 3547567))) (node (node (lf 15033958561) (lf 1026943867054456856) (lf 15033958561) (lf 15033958561)) (node (lf 1646665) (lf 119858981978166) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 1130491477466808342) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 7010483400919983849484) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 8560226081394077073430) (lf 10000375941)) (node (lf 130304007577741) (lf 954848890023739420) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750363153) (lf 9371954905720602493000) (lf 53331750363153) (lf 53331750363153)) (node (lf 61030076833871) (lf 1103478677137915946) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 94565113888779) (lf 936849888703545382) (lf 10403111059)) (node (lf 12886417590) (lf 13690830888) (lf 12886417590) (lf 12886417590)) (node (lf 136354475966664) (lf 8412724223781565628506) (lf 136354475966664) (lf 136354475966664)) (node (lf 25502253148) (lf 1103509465611436106) (lf 25502253148) (lf 25502253148))) (node (node (lf 103914654638235) (lf 1026920777309929496) (lf 103914654638235) (lf 103914654638235)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212065) (lf 138001997414408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260687) (lf 108863999754248) (lf 3260687) (lf 3260687))) (node (node (lf 2751766563) (lf 16643981336) (lf 2751766563) (lf 2751766563)) (node (lf 15638012103) (lf 136351656640566) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643239) (lf 1130531059885998102) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391803) (lf 1044936278015803404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 1044936278955327514) (lf 79791760605864921497911300)) (node (lf 1564839) (lf 125354795368476) (lf 1564839) (lf 1564839)) (node (lf 12470404363979179180050) (lf 9150539935839179931724) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007251) (lf 1130511270421233712) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 15033171979) (lf 891813893100847152) (lf 117108525670547)) (node (lf 4362592311) (lf 1144034160575987752) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675162) (lf 9372063002007264231514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 882782497342062600) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615890572) (lf 918844280247222296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681079912863791333380) (lf 139649520484396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 1044946171204288520) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 14631403723) (lf 8412670166292385923136) (lf 14631403723) (lf 14631403723)) (node (lf 8781695141208057757862) (lf 1103473178908606496) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 828750302298767380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 999900283084193824) (lf 112711552966797)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456545771540) (lf 9150611993433217990732) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 954848888546885656) (lf 1044942878038360132) (lf 18143619768341)) (node (lf 175926223028256) (lf 136347495776296) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 1144039658134257764) (lf 15101305051) (lf 15101305051)) (node (lf 17248821441) (lf 101165404733448) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293663) (lf 1144026463994478616) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531981545509) (lf 1130493676355878932) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 9371765730346996776988) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 9150611986836148224064) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196222757367775272) (lf 1130500274499485732) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3211601) (lf 828755799856988180) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 855785094202769428) (lf 286725)) (node (lf 10920940892388331913224) (lf 8265006121918684200988) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130305886871693) (lf 12885770304) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117020816129425608) (lf 1103489671851704356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828892453707908) (lf 2684551179) (lf 8560181050895361425440) (lf 918828892453707908)) (node (lf 20669825044) (lf 94565113888808) (lf 20669825044) (lf 20669825044)) (node (lf 14295916693) (lf 1117004865827848268) (lf 14295916693) (lf 14295916693)) (node (lf 8523800631) (lf 1130511271360757822) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261025489527668744) (lf 85769020735512) (lf 1044943977549987910) (lf 1261025489527668744)) (node (lf 106115691389105) (lf 7084369473998944649260) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 1144040757645885542) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 792721498568917000) (lf 3219847) (lf 3219847))) (node (node (lf 35736342700049) (lf 116555346771992) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167501956) (lf 112162400469046) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134568226422340206628) (lf 134702523645972) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106663500726404) (lf 3490145) (lf 8560009908611962896406) (lf 106663500726404)) (node (lf 11068532859376786243596) (lf 8265060165114212745244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 116561655005256) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 1103490771497566246) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436088337) (lf 85769020735495) (lf 8781505953182282924068) (lf 5436088337)) (node (lf 105015642841239) (lf 12885426216) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 125358553464916) (lf 14966907031) (lf 14966907031)) (node (lf 25233924200) (lf 1103512763743715396) (lf 25233924200) (lf 25233924200))) (node (node (lf 51129505521691) (lf 954857684640038936) (lf 8781695123058330501190) (lf 51129505521691)) (node (lf 9445602264933595480224) (lf 8265060173910305767468) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114587355) (lf 137999849668616) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 999890383049900040) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 1144037459110920216) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 1130496975025029142) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 7674566195271317061658) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 8412697168098940895260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 126457259802696) (lf 123709085556937) (lf 123709085556937)) (node (lf 1648386740300070990) (lf 1130512369530224682) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1026937269984591912) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 9371954915616207143002) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105589) (lf 1103512764549021776) (lf 2105589) (lf 2105589))) (node (node (lf 103914654638229) (lf 900825483422728216) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235342531) (lf 123156845821996) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 134705744510984) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 130854232637448) (lf 3227925) (lf 3227925))) (node (node (lf 6778363941) (lf 864776894657396764) (lf 6778363941) (lf 6778363941)) (node (lf 1044949476249747652) (lf 109964048269376) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 135805324288167) (lf 1130496975293464602) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3219847) (lf 6494001599448057430048) (lf 352267)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 981896876067078220) (lf 1794259) (lf 1794259)) (node (lf 2023603) (lf 1103496269726875696) (lf 2023603) (lf 2023603))) (node (node (lf 116558232961156) (lf 868363) (lf 8560226095687728234544) (lf 116558232961156)) (node (lf 8523341879) (lf 1117015860944044072) (lf 8523341879) (lf 8523341879)) (node (lf 6510321755) (lf 1035951066711900256) (lf 6510321755) (lf 6510321755)) (node (lf 1720444884563509310) (lf 738671705165299720) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2080595991) (lf 1035937872303685656) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 8265006136212335362102) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024035) (lf 1130507969470382092) (lf 6913024035) (lf 6913024035)) (node (lf 3391773) (lf 5534689831825006821388) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912192706764806) (lf 774704904928591900) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921869) (lf 981890278997311552) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 1130507970812559392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 7674566191972782178324) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 999900282278887444) (lf 286731)) (node (lf 11611234467) (lf 105563585773596) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 139650862661696) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093896) (lf 1103512761596231716) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253963) (lf 119852807421959) (lf 8191102056431446442020) (lf 253963)) (node (lf 1396180759832092710) (lf 900819985864507432) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 9003002017000365523092) (lf 9372062994310682837068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2040055) (lf 1130517868430622782) (lf 2040055) (lf 2040055))) (node (node (lf 6107160603) (lf 94560953106456) (lf 999913478834339920) (lf 6107160603)) (node (lf 141300197744817) (lf 100067101294636) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832738461) (lf 17046683754) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 1044923081459761160) (lf 3285391) (lf 3285391))) (node (node (lf 87045020344130017658339344) (lf 1008926169741606936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736542807803314182) (lf 8412670160794827784246) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474425541) (lf 1130514567077117972) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 828747003226963980) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 936849887629803542) (lf 2483101701)) (node (lf 95119232770189) (lf 112160655638556) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 981894677043822664) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 1103496269055787046) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 105557411561483) (lf 828759099599880230) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 109958276907048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040021) (lf 9371981933915436531796) (lf 2040021) (lf 2040021)) (node (lf 17249018089) (lf 1130517868967493702) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129505521685) (lf 1144008871808172056) (lf 8781695128555888640080) (lf 51129505521685)) (node (lf 4765294659) (lf 9150503889449974857772) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 138000520839176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 101166478606344) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 1144039658134208536) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 125356540198966) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 1103489670912180246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506485) (lf 828759097855049740) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3359091) (lf 7231889373497756303386) (lf 319495)) (node (lf 1450155) (lf 8412724189696705167388) (lf 1450155) (lf 1450155)) (node (lf 15034097868) (lf 136352864600136) (lf 15034097868) (lf 15034097868)) (node (lf 974947) (lf 1103509463463952426) (lf 974947) (lf 974947))) (node (node (lf 5704425491) (lf 13690830859) (lf 8560081977201117233194) (lf 5704425491)) (node (lf 172627486654490) (lf 1117009263874179112) (lf 172627486654490) (lf 172627486654490)) (node (lf 12765570287955625000986) (lf 126458467762266) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2007277) (lf 1103512766159634536) (lf 2007277) (lf 2007277))) (node (node (lf 103914386137229) (lf 1008911876090232856) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692867) (lf 9150611975841031946284) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709890896033) (lf 1103463281961631756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 936856480001851400) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 981870486713860124) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8265060184905422045248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 1130511268944838682) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 6493947549655459119124) (lf 3506497) (lf 3506497)))) (node (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 828759099197227040) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 1144000075715657756) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14698569875) (lf 8486511192379956658252) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 1130531061630828592) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 17046683659) (lf 909831590682116158) (lf 84022336846697872777953286)) (node (lf 140200686117047) (lf 1117018059967332392) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 1117015860944126048) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 855765297221763080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375596055) (lf 954875276826345496) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 105565330604086) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 1103509461450686476) (lf 15504007363) (lf 15504007363)) (node (lf 3522845) (lf 6124985642184786214924) (lf 3522845) (lf 3522845))) (node (node (lf 15503646887) (lf 7527091322972686172188) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162629) (lf 8412724209487914467392) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500754985) (lf 1130525562998865952) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260747) (lf 6493992585651732906004) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3342685) (lf 7453367392674450538516) (lf 548899)) (node (lf 26941055131661) (lf 8043681221830785957916) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 8265060189303468556360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564976683) (lf 1103478676869480486) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1140957193) (lf 196619) (lf 8560054952304818077732) (lf 1140957193)) (node (lf 101717107957927) (lf 1035927976698888232) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 9150566961834990714964) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 1130534361105285182) (lf 17114783927) (lf 17114783927))) (node (node (lf 10470252690) (lf 116553870016536) (lf 1071984267011932264) (lf 10470252690)) (node (lf 106115557105825) (lf 864785693569187884) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451407) (lf 137998104625160) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 101166075904008) (lf 3416479) (lf 3416479))) (node (node (lf 12886220956) (lf 14630469656) (lf 12886220956) (lf 12886220956)) (node (lf 15503794375) (lf 8265123229802647207990) (lf 15503794375) (lf 15503794375)) (node (lf 125909316706469) (lf 1130531059751780372) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 8191048000041778364428) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 7674728322658879438870) (lf 4630618117)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 8412724213885960978504) (lf 1712209) (lf 1712209)) (node (lf 130307430383788) (lf 1103509463195516966) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403094675) (lf 139646432772107) (lf 882806693175001126) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1008918473160097832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 136353669906516) (lf 15101239497) (lf 15101239497)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211))) (node (node (lf 10478164982626875768844) (lf 954863182198259736) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5570650179) (lf 954857686116761644) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401457250336) (lf 134703328296968) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 1071953475719790600) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 868376) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147973) (lf 12214681654) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118798886) (lf 1130517865746268182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 891813890684928012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 8560081968405024210970) (lf 40134926082057)) (node (lf 1400999) (lf 9150593952646429409308) (lf 1400999) (lf 1400999)) (node (lf 5704933395) (lf 8412670172889455689804) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 138001058758704) (lf 2023669) (lf 2023669))) (node (node (lf 5704491029) (lf 1144030862041055239) (lf 8560226092389193351210) (lf 5704491029)) (node (lf 12684992669) (lf 119853881704488) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350171) (lf 1144034160576118874) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941693) (lf 765688905285599240) (lf 1941693) (lf 1941693))) (node (node (lf 8117414157133615939732) (lf 12885426200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042054213) (lf 1116987273641803820) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 1130493675819008012) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490073) (lf 999907975236206600) (lf 3490073) (lf 3490073))) (node (node (lf 125355399856260) (lf 10469310492) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 9371864829330008408128) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 1130525562596212762) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 6051252713483388846100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95118293049477) (lf 3359103) (lf 891813892027105312) (lf 95118293049477)) (node (lf 12953460909) (lf 819749693805658152) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 9371954907919625748556) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 138001461477438) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 864776894657298456) (lf 891820490707484740) (lf 10256632915856606773254)) (node (lf 1581121) (lf 1117019159478976552) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 9372063005305799114848) (lf 6241820701) (lf 6241820701)) (node (lf 17249067201) (lf 101165136265224) (lf 17249067201) (lf 17249067201))) (node (node (lf 35736342749213) (lf 112157300195352) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747289221) (lf 8043681236124437119030) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930430972003) (lf 1130485979774369812) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277089) (lf 7010429357724455305228) (lf 3277089) (lf 3277089))) (node (node (lf 57727112241189) (lf 8412535038512355262492) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 9150593972437638709312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731139051561) (lf 1130494776941264932) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457357) (lf 828753600833699860) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560226080294565445652) (lf 1597573)) (node (lf 59926672416805) (lf 9150485866255372320796) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 9371864833728054919240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164705535475754) (lf 1103486373450989606) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 2214731785) (lf 954848888546885639) (lf 855785095276511268) (lf 2214731785)) (node (lf 135802505339063) (lf 954868679756480552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 123159530176596) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 1130514570298343492) (lf 2039929) (lf 2039929))) (node (node (lf 14631002258) (lf 7113867288) (lf 8560226106682844512324) (lf 14631002258)) (node (lf 141300197630113) (lf 109962706092076) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913288357382577569822) (lf 137999446966280) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3383707) (lf 792724797103849480) (lf 3383707) (lf 3383707))) (node (node (lf 123158188531868) (lf 1035951066443415576) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120453701) (lf 9371927874227233570870) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041039229124) (lf 1103472078725873686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 7674566187574735667212) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 6272613645666841002010) (lf 11074117765)) (node (lf 103915460010125) (lf 116558702215196) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 8486529204579442917448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438324303) (lf 1130500274902138922) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 11543085067) (lf 999900283486847014) (lf 12013723795)) (node (lf 136352328261814) (lf 1117004865827602472) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1130531063375659082) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 100062672109592) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8486484153190006341676) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 138002265882632) (lf 15101321425) (lf 15101321425)) (node (lf 3293455) (lf 111063023042568) (lf 3293455) (lf 3293455))) (node (node (lf 6778298403) (lf 17046683672) (lf 6778298403) (lf 6778298403)) (node (lf 14027399365) (lf 139650191573046) (lf 14027399365) (lf 14027399365)) (node (lf 135805726957799) (lf 1130534358420930582) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 7453340366678639755276) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869319544422404) (lf 3473785) (lf 7674737332057157451802) (lf 79791760605869319544422404)) (node (lf 1958055) (lf 9150611967044938924060) (lf 1958055) (lf 1958055)) (node (lf 1745107) (lf 9371900864724097204300) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 1103490772168654896) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 1144037459110920203) (lf 936849889374634032) (lf 117108525670533)) (node (lf 4362592287) (lf 1026943867054456872) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029609626) (lf 1026943867457142880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227999) (lf 909804095508938760) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214846491) (lf 954873077803057176) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 7379562420672666271798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 1103478675124649996) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 999913472794427400) (lf 3244315) (lf 3244315))) (node (node (lf 56628540153895) (lf 7527046286976412385308) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860459299010) (lf 116561118134336) (lf 119860459299010) (lf 119860459299010)) (node (lf 9076843046387410583718) (lf 1130494776672829472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 7010483405318030360596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 94568470126724) (lf 3506559) (lf 1044936279357980704) (lf 94568470126724)) (node (lf 100067571941522) (lf 954857684640038952) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531270608053633044) (lf 9371972922318135263308) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 138003608961118) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 981870486713761816) (lf 1071964475802632260) (lf 13745439023113)) (node (lf 175926222913568) (lf 139646433312808) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853205) (lf 136354743648356) (lf 14832853205) (lf 14832853205)) (node (lf 1157564758855778496) (lf 891797393312530440) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888220177) (lf 981901273039798296) (lf 18143888220177) (lf 18143888220177)) (node (lf 7822338331541218279556) (lf 9371846809433940754486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971973) (lf 1103473178103300116) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559))) (node (node (lf 26940786647049) (lf 7379562406379015110684) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 9371972915721065496640) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835916005) (lf 134702523777060) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 8560054943508725055508) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 882806691967041556) (lf 548869)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1116998268758081600) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355080093924) (lf 1103490771363348516) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 139275) (lf 94560952975371) (lf 8560226086891635212320) (lf 139275)) (node (lf 1499191) (lf 11543085096) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 1144026463994724428) (lf 14832804037) (lf 14832804037)) (node (lf 7986798647) (lf 1130512370872401982) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 10469212184) (lf 1071965575314260038) (lf 1269787)) (node (lf 106115691389089) (lf 8264961094718503436332) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304989) (lf 136354877866086) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 101165807435784) (lf 3227907) (lf 3227907))) (node (node (lf 53328528744465) (lf 14227767320) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 138001058529300) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3457321) (lf 7453160222693544607756) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560027923010472411158) (lf 1089541)) (node (lf 97318390292645) (lf 8412634117704157593628) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 1130512369261789222) (lf 7315742765) (lf 7315742765))) (node (node (lf 5436219409) (lf 10469212171) (lf 8560226089090658467876) (lf 5436219409)) (node (lf 100617327796375) (lf 1116998268757737512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568218308758) (lf 9150611997831264501844) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303956300009) (lf 1130534361507938372) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15944730714125) (lf 1026915279751708696) (lf 8191291228506517274698) (lf 15944730714125)) (node (lf 9445602264933327044768) (lf 8412634126500250615852) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139653010940122) (lf 134701583253512) (lf 139653010940122) (lf 139653010940122)) (node (lf 3293449) (lf 1044926379994693640) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 125351439925272) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 9371954895824997842998) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1130500273559961622) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 828755799320117260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 882795696851353733) (lf 3309935) (lf 828753601236353050) (lf 882795696851353733)) (node (lf 8707709976289488486540) (lf 981870487788011548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329734856) (lf 13422641224) (lf 123159329734856) (lf 123159329734856)) (node (lf 13503584176538450182222) (lf 1130514568553513002) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1220629) (lf 12885426187) (lf 8560226090190170095654) (lf 1220629)) (node (lf 4228210715) (lf 1035944469373550632) (lf 4228210715) (lf 4228210715)) (node (lf 52232909840411) (lf 1026940568922259546) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 1130534362313244752) (lf 2105581) (lf 2105581))) (node (node (lf 121506840682645) (lf 918839882200645656) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 9371954890327439704108) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 138004279394312) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 1044939574134423560) (lf 3162391) (lf 3162391))) (node (node (lf 6778298373) (lf 900805692213231644) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1130500273828397082) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 6493929535256949604372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 614411) (lf 3375485) (lf 828753601639006240) (lf 614411)) (node (lf 26941055115281) (lf 9371981903129110954012) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 119860458373196) (lf 1728707) (lf 1728707)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 954848892909928580) (lf 139646433312775) (lf 8781695110963702595632) (lf 954848892909928580)) (node (lf 8523341855) (lf 1144037459110920232) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 126458870415456) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099734106334) (lf 747678904554258440) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228112411) (lf 109958276907032) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 8412580088802280210486) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 5682263784414951669772) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912192639614982) (lf 94568469331996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 119859653066816) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 1130512368859136032) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162443) (lf 8560009907512451268628) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 1044936278552674324) (lf 548875)) (node (lf 11544125602) (lf 9150449837458353291292) (lf 11544125602) (lf 11544125602)) (node (lf 130306155323533) (lf 9372062987713613070400) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080077512) (lf 1130534359360454692) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647179) (lf 119852807421963) (lf 8560036937906308562980) (lf 647179)) (node (lf 1396180759832092694) (lf 954863182198259752) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1827027) (lf 8265123246295321624660) (lf 1827027) (lf 1827027)) (node (lf 16712130743) (lf 1130525565012131902) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107127827) (lf 105557411561496) (lf 1044949475108126800) (lf 6107127827)) (node (lf 141300197744801) (lf 9150404810258172526636) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826911) (lf 1144050653250650218) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 747687700647411720) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 1026940568519524376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106405347334) (lf 954863183674900534) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425509) (lf 1130517865612050452) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260715) (lf 7010456379322219577356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 1044936278686892054) (lf 4630585349)) (node (lf 103915460059277) (lf 9150503880653881835548) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 119860189937736) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 1130517866820010022) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 126450682626059) (lf 7010555472807673069606) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 13422362664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843401) (lf 14227947604) (lf 1843401) (lf 1843401)) (node (lf 17249018041) (lf 1130525565549002822) (lf 17249018041) (lf 17249018041))) (node (node (lf 10478164982626875818004) (lf 864791188308672536) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 9371864818334892130348) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348688) (lf 16443179016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 101166881308680) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 126450951569432) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 9371972910223507357750) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365607) (lf 1130512368188047382) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 8560081960708442816524) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3391859) (lf 7305676349792728727578) (lf 581639)) (node (lf 1450151) (lf 8486511165991677591580) (lf 1450151) (lf 1450151)) (node (lf 15034097864) (lf 139651399532616) (lf 15034097864) (lf 15034097864)) (node (lf 974931) (lf 1130531061228175402) (lf 974931) (lf 974931))) (node (node (lf 1946361877) (lf 1144026463994478603) (lf 936849888971980842) (lf 1946361877)) (node (lf 21072527386) (lf 1144030862041055272) (lf 21072527386) (lf 21072527386)) (node (lf 12765570287955624935450) (lf 9371981937213971415130) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2007261) (lf 1130534363923857512) (lf 2007261) (lf 2007261))) (node (node (lf 121506572181645) (lf 1026926274868150296) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530236715075) (lf 9371972904725949218860) (lf 55530236715075) (lf 55530236715075)) (node (lf 17248821457) (lf 1130484879725854732) (lf 17248821457) (lf 17248821457)) (node (lf 3293463) (lf 1044942872669356040) (lf 3293463) (lf 3293463))) (node (node (lf 94569074278532) (lf 1008892084880736284) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 8412634137495366893632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 1130512368456482842) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 8560081971703559094304) (lf 81000833945388945089052676)) (node (lf 1369129474381414416) (lf 136349911810076) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1744981) (lf 1008918473831350348) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 1103512762401538096) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 85764591550488) (lf 936853188446388286) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 1144039658134208552) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1144037459111002208) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 1044916484389896200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375858207) (lf 1008918473160097816) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 1103512759985618956) (lf 15504007331) (lf 15504007331)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785))) (node (node (lf 126456052375714) (lf 7822239228152575868956) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 8486511185782886891584) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273269289) (lf 1103509462792863776) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293515) (lf 828752501322055700) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 8412634141893413404744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076801067) (lf 1130500274633703462) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 2214731789) (lf 85764591550475) (lf 828759099465662500) (lf 2214731789)) (node (lf 101717107957911) (lf 12214255656) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 9371927890719907987540) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 1103490773510832196) (lf 2023655) (lf 2023655))) (node (node (lf 119857237680274) (lf 119852807553048) (lf 8560226103384309628990) (lf 119857237680274)) (node (lf 106115288670369) (lf 105564659515436) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451359) (lf 137998641561608) (lf 69825364451359) (lf 69825364451359)) (node (lf 3449251) (lf 999889283538255880) (lf 3449251) (lf 3449251))) (node (node (lf 15033704604) (lf 1117012562409111576) (lf 15033704604) (lf 15033704604)) (node (lf 15503777987) (lf 8412697182392592056374) (lf 15503777987) (lf 15503777987)) (node (lf 130307766132933) (lf 1130534358286712852) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 8781343810401557757964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 8560172038198548529174) (lf 4630683653)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412361) (lf 1008916274808094792) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 1130531060959739942) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 891813892429758502) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1026932871938015272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950549) (lf 139652204838996) (lf 16711950549) (lf 16711950549)) (node (lf 2056411) (lf 1130517869235929162) (lf 2056411) (lf 2056411))) (node (node (lf 88521223397525) (lf 981884780365135896) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644392003) (lf 116559775957036) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401323032608) (lf 138001863180296) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211535) (lf 104465953177608) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 136347495776280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 1116992771199942710) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777123) (lf 1130525562327777302) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522871) (lf 909828289194442764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 891813891624452122) (lf 79790579942186610048679940)) (node (lf 1564843) (lf 9371954881531346681884) (lf 1564843) (lf 1564843)) (node (lf 6107586627) (lf 954875278302806092) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 1130507971886301232) (lf 2056437) (lf 2056437))) (node (node (lf 5704425477) (lf 1144030862041055243) (lf 855785096081817648) (lf 5704425477)) (node (lf 105565801250972) (lf 14630469672) (lf 105565801250972) (lf 105565801250972)) (node (lf 122610245001371) (lf 136354072559706) (lf 122610245001371) (lf 122610245001371)) (node (lf 1810621) (lf 792710503452475400) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939724) (lf 1116998268757737496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042086981) (lf 1144008871808679980) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 1103473177566429196) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522841) (lf 1044943972181000200) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 1116978477548240924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 8043735284817523802176) (lf 119860459299010) (lf 119860459299010)) (node (lf 9076870068535266394310) (lf 1130531060154433562) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 6272613642368306118676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112710479093893) (lf 3383707) (lf 909828290536620064) (lf 112710479093893)) (node (lf 12886352044) (lf 864785690750451752) (lf 12886352044) (lf 12886352044)) (node (lf 51132995510293) (lf 1026932872340865100) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007269) (lf 134703329247300) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 900805692213133336) (lf 909834889216999492) (lf 12282159251)) (node (lf 35738356162593) (lf 1144040757645852712) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 126459138850916) (lf 6241755165) (lf 6241755165)) (node (lf 17249018081) (lf 1044917583901540360) (lf 17249018081) (lf 17249018081))) (node (node (lf 35736342749209) (lf 13690830872) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840311429) (lf 8265042165009354391606) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264581) (lf 1130488178797658132) (lf 57731139264581) (lf 57731139264581)) (node (lf 3326241) (lf 7231790286609372577804) (lf 3326241) (lf 3326241))) (node (node (lf 26940786663433) (lf 100066027552796) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 9371954901322555981888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 1130496975964553252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 8560036929110215540756) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 8781695095570539806740) (lf 1335443)) (node (lf 11068262641749675245580) (lf 9371846795140289593372) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 8043735289215570313288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355929156955920744490) (lf 1130507971215212582) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 3288473609) (lf 954848888546885643) (lf 891813892295540772) (lf 3288473609)) (node (lf 101717107859607) (lf 981890277923356712) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 9150593983432754987092) (lf 2023575) (lf 2023575)) (node (lf 206716307161192) (lf 1103496271069052996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 327704) (lf 8560199086184591867974) (lf 1286173)) (node (lf 7121298999747529801888) (lf 9371846803936382615596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321435) (lf 134701180551176) (lf 15101321435) (lf 15101321435)) (node (lf 3178761) (lf 101166210138120) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 123152416636952) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 8412724203990356328502) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 1130493676490096662) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 828752500785184780) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 828750302701420570) (lf 13221601413)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 125357748158536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438291535) (lf 138001058709546) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 1144008871808172043) (lf 1044936279760633894) (lf 14161207443)) (node (lf 136352328261814) (lf 1144026463994478632) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189211) (lf 1008926170412744794) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 103914386186381) (lf 12214255640) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 981879283881033772) (lf 15235326147) (lf 15235326147)) (node (lf 17248821471) (lf 134704133701640) (lf 17248821471) (lf 17248821471)) (node (lf 3326223) (lf 114361557975048) (lf 3326223) (lf 3326223))) (node (node (lf 3020234789) (lf 1144050653250650136) (lf 3020234789) (lf 3020234789)) (node (lf 128107132035269) (lf 9372062982216054931510) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 1130491477735243802) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 8191264172823892541452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 8560181047596826542106) (lf 79791760605869320014209030)) (node (lf 1958079) (lf 9371972895929856196636) (lf 1958079) (lf 1958079)) (node (lf 14698586323) (lf 8265123241897275113548) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 1130512369932877872) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 15301640203) (lf 1044936280431722544) (lf 85771907383428)) (node (lf 8523358271) (lf 1035951066443415592) (lf 8523358271) (lf 8523358271)) (node (lf 9224362949183415074970) (lf 125359358771296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826438225983) (lf 936825693675814920) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 981894675969933336) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 7527136373262611120182) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806339) (lf 1130500272888872972) (lf 6778806339) (lf 6778806339)) (node (lf 3277083) (lf 1044949469739221000) (lf 3277083) (lf 3277083))) (node (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 14631395522) (lf 9150539929242110165056) (lf 14631395522) (lf 14631395522)) (node (lf 9076870068535266164902) (lf 1130496975696117792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 7231844334202947633172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112160656171140) (lf 3539327) (lf 1071957877122252832) (lf 112160656171140)) (node (lf 2523172) (lf 1008900880973791272) (lf 2523172) (lf 2523172)) (node (lf 12544200348022960848916) (lf 126457528238156) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147495) (lf 134705745166440) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 1008892084880637976) (lf 909835988728627270) (lf 18143619768329)) (node (lf 106115691421881) (lf 16643981352) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832853197) (lf 139653278580836) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 936833390257324040) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 1008922871206674456) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 8043699250522946633782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1130494775867523092) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128485) (lf 7527136358968959959068) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 1035933474525855808) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608659657) (lf 138001058660388) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 828759098391920660) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p41363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b2930c04d009e389a92fcded23da39f292ec1a503c5495e2d99256a4b71adc8fb52598286065292bc333072149569058de0a4a7064c29352518d6e10b4218924f9cc6460472f524b8d6a2d449258b52a49b26c44de86391369492e31c8b5aa493460475752478d6e1ad421384331c92455c7255245815202c48e78dc4a487373c8c08dd0a483015c00180eca45f48bc2138d40a47f01b4135923d8e5a1e76432879ca46f48dc0495233a466024a91dc8530e9548e635a8c0d180a18e460052378e9648d64298738a4671cec8b880eca463024c39c87090e9603d2917d21101261cf413787a38e1e1e8a916d22b1baa05b46cc522b82ca05a46db5229800e0e2a912c06300ca3712908c0a7013e3502900cdc502ca36928f4c14323b947864318746a3bf012c90851d5809600b404e80ff23a3015c04991e10e3d46a6422875e9d0339540fe8d309c1f1ad45428a8b0c722a0a3d0c6b5060a0a6417941098212094473841098212383c36186bf04c6095c12146ff85ea0a1c179410984b647543d0811f242a37649128e0f045a394474081091be20c1c8f68dbd02ca4742084d2251c1e08d47388d4b013e08b47288e39034a01348ea87a1023e48546ec803d00fe019410886b523d246a417982f504d6477c3cd8ec70e02102c1fe86ff1d4e3afc017832f0212005a8fed2010ef547569128e0f046a39c412d91d51c7147ee12d82b28f4347ec14392251c1e08d47388d4b013e01243d08df1045a39448fe819504b6050c71c8d9703ee47ac015877b0e021c7c02b8e8101fa0a6c6de51fd8f4247f2905c139242947ee3d08df10d6a47ec17947a19a964894707825b1c7208d473886b523520bcc17a87a0a353489470782351ce207dc1168e51034a0a1c90591a8a44f218c3bd52259c1e488e128921ea44321943ad521f8d861afc90ec257048d486e43187daa433108c027816901261ce438487df07111fb6049875b0e1b219439b400982221d6c3af87050e1a1cdc3f6809300120f32707ce0f1d01485e3b7818ea42b1adc08c52138e021c7c02b52118162483e04992078e72475e384874b01dd383e8eb82571ca21ad412d82511c7239c410982151c1e35c401e807d023e481c17982f5060e37c46a587a18f42040407f8d971b7a483605980f88f4307dc05191e9031a1dd438687a104e1481e12b8e5123ae094473882131c1e08546b8803d00fa096c71c81a5050e0a6c9038dbca41701340f0877b0e021c7c04f91e9241603fc0018056a40f00f40e7801f239e37640b280b1240e050c6f88d4b2417013407f81f701da0784904c74d108a1e02903cdd9016205940268d971a9603f401581f7013e4816076805724071d1c900c8630e3d1d0e4328742a3ff0f841e651fd9be247ee1838e80a3f321dc42651f787fa0f6a8e8d1f7015202c48e851f780961ad4179828704b603d471c874f034a07848fac70f0f0547ce43c883d90d620f28f8c29b01f147be3c180930e1e1cf20ecc6b723cd07460e8801b03b147b635a829b060e0bca8f4c6b702ba057c8f451eb834a07828d4d1a91b7947a66de8dd923cf02ec08e51e584d6478e049879b23c3218c39a51df8d6e029c135879b0e021cd40498421084647628eec03b00f9476e35b842f0856476675a91811d7d475e12d82511c7239c454391d583ee352a8e9c01d0046073a8e8d1cf1bb11c7643a871d10cf219c35d51cf8d6e047289ec67d227946a614d8e808f6f139c8d4471b8e361eda38ac2cb0f721eec38e87150f4a21543d9827f0d4207d414651ada35a1ee28e6c1af036219ca38cc47b10121a8c38c885ea39713c40c08530a39319fc2f5869ea38f042c09751c58cfa1b928cfd19f0f71470e42b91c190d61e9a38bc8590e2e1f2c17c51bf904a1c643e682faa37b45a401247c78e3a1f1a8ddc1a9237300f40e951b78d0a1b928dac18905f546ce38e87c705f51ec643b87b0a36320144358820a35f060c17d47a98f520bec38b87caa35b21dc3d251ab850245ae35d916b0f5146a6229847aa34f077414647678ece201e42d8806a34b1ad434486e8a34704143aac7190ea94686401880d90ee20328cfc87710a9467638b87b5051d466e8ca8672a3331d9c8cbc85b0f51465600f80210ae1453633386592299464e16986d8a323142431783730829463e297918d90b2216c411518b8de21aca8c4c68505c20a328c3c01900420df28c2c0b701bd460e1a083d6a3030d041ef517f8166037a8bec0df003e07528bdc26d0ef645e6431879aa2ef1ad437a917585a21b628b9c7e122e321143a6516f8732170e2dc85c30ce545b62c5882f8d7620bc8b5c85b10d945a60d581ad0ce5459e3198b4aa2cb10842205163897a1ad48ab915e902f218c40b5161816603822aac505083d15362a2844e8a8715542a686d88a73150c29c86d8a2bf34f42638d42a2bb06540cb86fb0a761b628aac33b22a9456e1d8915986720e628abc5450a4d45561fc83d6a2a71aec17c886910d61f228a8c50d05aa1b628a7c6690cb64536169850d0db1452e43b8866a2931a842c2914790ae20b6435882ca28b19a432d86332287141436c44d38a2a134c21686e0a28313a41e484d0a27f02e40618154a27b1a8489dc6e32273215489bc87710e944d62fb86a4a2671a04351446388c2118c01251318c4e2be2897c2db0591) (q (ReplayFast.packedGroup 6 0x1c3c30c879d110a473c00f8019039e4af43864885a53636640ae8d9a8f3b042412b82670e0a1c3c30c81db0cce197c0ec888502d205746f68d1d094a07dc3ce488583b61adc333865f1a3637440fb91810f3b1784707470f9bbe05740af8dc503b23692382c267011a0224084825723da1c149008d2903ee1e72382c1db009a1adc333865f0c321c140fb870d9c1e169c384c5e1230245ea382c6b71a3234f40b283df1a3600848e7426784c6099a380c20b01261c343c546ff90c61e2231fd2bb1aaa356a31ec53d0a4d099e133810903224a8c31e863f085a10c494c463f8212064495182670c7a028c026825b04ae34a4032809304d21cdc39c873d0e0a1c24387878b0efe211c31f81f91a8e1bfc13287011a7a186432085a703ba16cc69d9239176a0ae41dd860c8e031adc333865f078e460494c85e10b6649ea37fc1a500ca1adc333865f0416186469e91810bc2492a31fc1a500ca013435a8211243e082c30c8d3d2532496c2d9922f0dfe079a31ec25703ee028c02686b5110a22bc213842d08622f9431f87010e3e458c6d880ff124218f448e51638d6e46046b38daf005203fc02b4be58d6e391c8c08e44910b019444280ff1b4922be0fb80a3009a1ad404987350e721c04384871f0efe09a46d280ff00ae248448e80050c72078a134c04d01261ce4384877f0e6a1c043cd826884cf0644026810904b61adc333865f04ce4a8468e81f717ca37a48c085e11bce10c42d988af15e2095c6ef820923c52f960268067085a024c39a87390e021c243cd877f17ca095c6ef4be5809a09a635a91eb050e0bcc17a827084cf4a8c35b86b5060e095c1798195050e047c9238267243e01ec90583db258e4a7404f92111a52346c8b1861917ca09a456a529da44a4a72963d2251ba236c469e80b1013e48c2923c6b70d6a022c0478427085a10cc2189247253218fc380872b257e3adc8ab8eb8a57f1adc1ed8d6707c200a403742678d6a0c1c179828704ae013435b8267078e46041ef92a50042473c91280930e721c243bf92bf03ee34a494c92c5834a16cc0f352bf809a47ac0f285b31c89099e35a830705e60a1c12b804d04ce34f4723809f03ee0194049923523d54916429877e84cf1ad418382f3050e095c951804d00ce4b1490592450c32099c94ed2bf03ee346468d9289816248c2133c6b7013e484468d916315aa099c59f52459b4a4914944929ca58b019c02692c101261cdc39c87050e121e2c3a5877f258e3694922929d026e4b12963c067009a06948f5861903ee082c10a8d14a58b36946c08d29258703f407652c1813e026468a52bfa44a013404987390e121dfc8f58da5248a4a7472352bd83e207dc69052bb843608546fb52a38d6a0a6c8f682f305ea095c95081d9244a1b0c36092a31b8a377c07c80b31b020554694812103ee040447752b98ee61c8e4298722a54707649518dbf03b21adc07c802101660f7c6bb8d1b1ba207dc080861912394a8e0ec86c30d821adc07c802101660f7c0aa863f0e021c7c3b792bd2546345c95d8d8ca5474ae495152bd8d6e34746f492bb83ee186456a810b13a54ae635b8121020234f430c849922be291a951c8a51a3a04840c6463f809a1ad439a877b012610b4218929903ee497431d863f15f94a6635b8d3d230234ea452c04d03ee4a620c8c10904b61ad495c92bb25460a6c8f682f305ea095c70980f903b2370c6ee815d25661b0c36086b70d6a008405983df1afe055471581210c3222945238093098e1cd471987010a4e1dbc2948190a547096c95d92b902121adc6d192a302be05946ee8dc3239e482c12b8021243e356470983df042a38ac30c8b52a577019412b8e12a573027c69252a384b6368c951804b02124acc35a80930e721c243a592b91bba0c1c179828724614ae695c80ff1a494ae695192b7809603ba95ac0ff03194ace35b842d08624ac671591811c4d48c60259230a54702a405892a2a55f029c04952ad84fe4aae8d682caa55321dc3dc52a78aa2066a952c09f0132484492d8d14a547473c6e14d678d6e46041ed8d6707fa3ab2950c0a3013e347294fc27f2387470c350529d80ce4804918528984ae4a223cec257239e02d46c09215023e482c6ad803100da1e74396529b82be05946df52538f161e763ce826c9cfb1adc35a8dc924a639f26aac2131aa94a660158056a4a7494c90a52979c5616cc754523da47a01c294ac8650e59478e8f1826ca5271adc6e18dd10b6646046e7514b8ca61aec8a5884c8e3b1c7437252918e3a4712947cead094a3b028b1d1631a3947e62c2865323f220aa946c03d00f94a2e0339289009a129472586b502d24a2c04991e50e720bd438482f30efe0a1c0f2528b894a392c263816900ce013494380932513027c69452878422019c02687370e721c14384875b0fd21dfc0f18011002a04441e6811f07c201ac0418d5aa50b019402681a524ba082c941c77d250321943c55235a46a1dfa93fc193065149f6026925ca4f70824681517b9c5634f492e809f22f549e6049806f24ef1cd4431872aa4eb10b42188ea8a4e71f94389c0930e261cfa914c77b0f061c04387871f0fc648a2938c70924df1ce4049526d81261cd439c87010e121c7c3ef9229a452016a935c32d24d3024c1c5873924cf214c3ef52658f0620743f152638f46) (ReplayFast.packedGroup 6 0x1af46bb8da7064a07f416c92ac9aef061c0ec86570cd6197c669c305049e0ada658c8450f1d312e49e86c30d7a0ca4335865f030e076432b825105612ede8fd82b0927b061c57c87a1176e254c3e182f903fa37723e1c7c910d61eec16547a183b21adc3d0810101fe0ba46ba47a183b21adc6cd80fd1af20ba605a811c830f346c57c8657030e371c6e4893d1b9607dc6e1829f1b3205ac3d08d7703fa370402082031bae012414386b50d620b1417a8cb105d226e43e1805510a6312c3a584ab01ea02a40724cb18d6e4b2c4db8cd300aa0a0462487af09561f44658880b0f6d4b2e972928d90ae47b643587a70501061e68d91ed25a247b432b866b0cbe061c6cc82b1062e36fc07f89b4830f372c8f687a11aee195c57c866b0cbe02cc1278253055e370c6ec831703e636fc6e081610082039424c84a9030e37528f6c65715f209448f6928d0cd6197c1578dc303f6375c35882c4a51b195c14f8dc8a3db094412792d2a3af1ffc3e28732976f1ad45db493d8532094449e4e7d846a4a326f1c2511b8d261642c87ca8e271c4c3ff47a19b92346c3d089850cae2be41628ddd01fa366414f86b11b8607ec6eb4ddd8d6a26e44a98dbb85be4ab23d0c9850cae2be435a8dc91a3607f40f98dc71b861e8414f8dcb1b3203f45dbc9b905be254a4c2cd1b0cae372457c89b501fa04046cc8dbf053e0c5c49ecdc303ee371a474c8e9019e034c51d48e9930a035448248e78742373232bc657127a2edc4748d7711ce040468d4bb78d86195c49e817111d22be436086b7176e04640ad80691b76239c8f68d169b772be432b893d176e03ec4734bb7976e05c46dd86bd0d864b3416c817125c20c926ddc1d90d7a1b0c96682d9064a367c0df827516151a863508da98d76215c4358868996706348eb8772976f0b9435a8d0c97331eac3c3c84b0f0d24f632b92cd05b21b0c35e893d17320c946df81d91b360a241278ddc973323a432b92cd0d861afc5cc8d7703b2482c6ba8d4f0512361c6bf831704aa360c5db8d809733195c17292cd15f22e640ec91cf2416007c00c88e719660c5c69880fd1b5132ce36186b50d7e32cc68c8da703ee07f410180551b46367c6dd8c4b04aa07bc2ff824703a532ce36186bf01fa0a2468a8d2d1a4a09546948bb7848e08549674b998cae0b9435a8dc9176e2e646594bb78cae034c4734b99895a0b0249ec93d0d6e2e6435a8bb911d2195c9668bb71aee04640c98ba10a22149c6c84bb78cae239c5db86b517724b3457c80fd1b520c5c6f18d991b8e07dc10180f91b86375c00f849903de170496a4de38d6e2e6435a8bb903b204640c98ba10a22149c6db4bb78cae1ad45dc86b717324b3468d811903262e8428885271a8524f64748dbf1af207646cd8d1d01fa24f2474c8850cae4b3457c920d1b32239c68d80ff1b9236fc18b8dc70406375c35882c091cf1ad449e82e51371061e6df8af90d861b0435a86df086623a447389b919de14b40c081871ba629b4049849d02ae1ce46e7925b10a637443ef8d1b066601541c4471988a6139c38c47b9a31a14c238ac6b5060a0bca32bd2e325ce4b2c38a865704ae2dac1828af90d861afc1218b0b037e4ab232bd2cb0e2a2dac57c82cb0f7221dc3d288550cae2edc49e8da925b24b7c73e8de28caf1ad45dc86570cce1afc33e86a104fe178c2f981b90b3e2eaa973ce750e2a1ad45dc8af90cae199c35f82cb0f7221dc3d2885504fe06e40e18bab0b3e178c97286b1176d4b9633e86a08e2b1c54971c1b925594b8635b811d02321b0c360801f003202d40e7823502b506460c88e16998f21ac40747158e2a1a1457c82cb0f721ef43e0887710b61f443d287b510fe09fc14681c303e6077466382c11a61331e8db86570cce1afc66392e10d6e332c28884b119c9331e35b8cc70a2212c466e52e18bfa167a72ac3b908951c5657c86b51caa343c34087149cab2be416587b910ee1e949718e7504b6094470d92e11ca94b8e32b86670d6a1afc13f81b9038633ec358859ea5971ad45da8d0d05961ef442d87b50f7221dc3d28af925964624970c1f104fd4b7e35b8b990d6a2ee428884b1174146ce8d987b890b3216c42c52dd8e7a024a96dcdcb03b236aa6d4cda903b23722402c86b10094b6607d8dc9110a361a96bc0fb050145e617a92cc8f131e248bc826aa59f1ad496752d59bb21b7c6ea52d39b9619ac32f82b725994b461828dc8a59f2d5c1728b0aa59b1ad496682db05ca3022966c6b517720b7c5b552cba4724b2617c87c78f8e1ee2963c19306494aee92e92b18b4e192a951ce89085a3a5294ec20f2537007c8e7527b833e083a6fdc207062e482c31f8d5f042e37ea923c6b7248d492e35b8029005635946c49247816a04f408d523985ca0b2a8f6c0ff01fa35e49058d4ea2c721dc43a91c48e0b1c14543515f85961ee443b88550d41383e6e286191ba11c1612d87051c3607dc6984df5a2be346a6f6c10d0a2e3752382c2630e0a097c0c84d55885e10ac95848af83fa37d2442c0b5239d1e760d381ce8e0b097c382470d9bd2057c6d8470584ce023402682570d6e1c1459f8a8503ee07e495e810d1a52351c68d81a5239e082c00f8019004202a405a878d03a60f7c68b88530b3234f43838d37065e00dc00b470584ce04240ed804d04ae1adc333865f0e0a))) (q (ReplayFast.packedGroup 6 0x4cac72f407380e63a7412a825b1c813a7693c80731d2a077c8ed816900c61adc74e8257049a0f7c9828e1f1cae0cec2d9809f03ee4c847424e9582123a52039c1df24f2476c0b4806300921b0c35b86bf07b60f7c1f08023003a0cac19d807304aa093c9818e431c7a486401783a1013e4c3404980690e6a091c431872b0fa601c41ad863f0ae6074a039c1df0d6e0f7c0118e9d049a083c039809f01424afe6af925b1ccd01ce10892790d6e077c8c083df06760f6c8ed816900c60124049873510c61c7c98486df263610d492d80728e7b03e4253407380c60124049873510c61cac35b83db07c2042c03992bf1ab216cc39e531b8d821afc20f807b02161ad45385309809238e475a8e711d4e07dc01783a100b53a760ef86b707be0cac93c93031ca2486474e809526193af601480709d3b49e48ed806302d20124049873910a61f7c39a88630e561adc0ef93031c2616cc085931b261a00a4980806e83bf131c93c91db02d2018c0ef8e471d3a3a2412d8251263a4cb274ec4c703be0b1c72341dfa4f2476c03181690092131c1268e63013e024c39b88650e0609547158ebf04ae3a2436f9329021e1cf42d385ab252e456c75e8e9d077200bc1cc832b002e077c24e923126111cf6049873d103a211c322531d813e4c72994d279098e12fc26291db02d2018c75b80a12652391c1638e8904b60944996ce2b1cc64cae0fb8268a653476c03181691d6e028402480930e7a20744238ebf04ae09541268e891c56398c36f81f70c8619148f185b10b5e189c8a55325884201241999324a64f0124992c3a5071549c6024842f24e24c926afc09f012a357a992c0490fbe1dfc1c583a11c46396c0d281f703c54bce04f842f0b5a4bca989d31301254c8e3fc843ea6430e84936531fa56247ba98ec2511cc54c6e02483a5071d4c661098704a4f349e498c825f1d1d4c6616382591c9549e698c927904be4c1293cd319098e042c086806300921adc217931b086a097c97692791d114c6e26393190d821adc35f931b07b60f7c195833b083e01a412f921925d94c6e12f8e88a6330b1c98c825926054c6616384c70216043403180490d6e10bc98c843504b2391c986927987b6025401483e124f14c6626386b7262a0f7c1959219262f0964724521980c602841d29218a62b096472353138e721c8c02d53118aa2113a6b5cd6b24b63b02987cd7124b63b1a976ce8f1d1a359426392eca61b392c6ad8e49098e496c723530b8e7e024a984cdb7098e36c2983cbe5085a39428ecc6b723b14c1635b8e871d1e46042638e88a6072f942638e4a8a3b1b7c28e530187c20f6a97fc0fd01dd4bf602480ff01dd4bee22b8e0f9c1e376297cc61907a54bde1c3865f0cd2129a97ac7230ff94bce10183a724db012493648e786560cec4738388a5134a246d252f1a3023ae26e4c0ff1b9149d693a8eb508523afa977c73501254bb692d8e88a5d748946e281a523dd490e35b842b085e490a974ce6d0b7e397a973c6b7085610bc74492e3a3023a1a924d2491d714b7e108826ca48316cc92051efa3de078a6f3c6b7085a10c46f352d98d620afa427c86b109e194a5cec2db17392d8e35b86b516c60b945f552d58082037a969c04903e600b402b52d18e461e7a659c11f19654b3e24a8e86a59b03fc04e81f72409491e014802b1ab2491c6bf52c9809200bc1d680589aab1adc6aa52ad85ee09c2920c3a1071548160249235103a1e0c0f08011000a481291ac0490e4e1d3c92051db8866476a6f4d23503c92e7635b86b505be2e726f3cde92302379a93bce570512369a8fdc15f242a1adc08e80a9023e069403280ed0e8e1d3443188450ede1cec3c0818f0126079c29486b70d6a18ec293825323b63b2a740d23b0eb91e4640e8790917706a445d4dff858e39423ebc8530fad37ee0ea8df78352091a6eec24d1c25367e05991f09af70c9416247e58f8a1f926bcd277012535de01e822d19a706a40e74c4b8e6e024a58ace3d127b0b1c72b4929930a0bf245dc227041d1d0695c818c8e0f1c8c39744578cae061c22b874103b21b0c335865f0d7e482c9118706901f473c05a815a88af203c22b8dff030e076422b880f1b3e1d0435b8119026e35ec07e8187253a37dc4948dfb1bb9203e0c3880f2536073a43ac26505f9203e35b87bb80320472383c2b704aa093c1234457830e2be435a81b908ae1d04905893d037e2d5a22bc4570e81116616f82f888af2be40df81870372482c49e86b715f2080422c92e510aa21dc43a885710d6203c3dd867d005a012459f88bb03760b2c16782e70416115c028892888b32be40dc818703b2195c35a874124161c1c0df893d16ae2d5422c82b9162924f636186bf1127092c3c6c24d04911c1e335865f05620944740445985be224a22bc78d0f16214c43287070e6e024c269845708b2005a449d2ad059607f496447418cae24f462582b905ea01240c381d9050e2be435b866b0cbe1ad408c91cf023e02a405a87a11372224c4c989b71aee37246bc91fb01da1d049508cd31bc147ee0b6816b238a375e16587a790f21e3e43587ba8e8300ac02487470e9a218c422871f0e821e3c02c80d90bee139c972885710d621a43d387bb0d7609fc16782190376082a6e4c049013a057c0c680ed24761dca6bbc93d1896061c0ec8af90d86) (q (ReplayFast.packedGroup 6 0x109c210825323b1497e701849504a6018c0b3804901261ce442987df252e497c713529780920e9494b4e03886a01cc03180490d6e4cd49a0933f1d1e387c743816923023a241298e9501261cd439b873910c62194429871f0eb61fa43a593390656004c00a8e0307360e642d3849d23de36ac02a80eea6831adc212842124914cfe12982c70d6e01cc35a8e09267a4cda757c6b70d6a3abc75a933d8dbe336299dc04901261cd4431871f00b600148f75339a5f21cfa701c6b723023a24039806300921b0435f832b000e004c197805b02223a140fd81f3023e3a4c70183b50b32011473e841b06fd4cde1268e4aa66b018c0248423074a094c99b8e8f02d24cd299bc253074a108c031804902ce4cd6049873910a61f7c94bc38707120e3c195833326364a5c75f473f849a3902264c333058e4c52039c07309921cfc04e809f01424cb412892eca65f02c497e532984be3a5239fc73f04b64ca239fc73f00e613249978e952652094424a93058cce197c35a8e27260a397a997c25f26531cfc03984c9259d1cfe03986b70d6a149c264873f2652096c997533381261cd439c886310a61c7c3ef80592663001c1c453298e7e1324039806300924cc474a84311d3a1f7c429873926514cb635b86b526594cc639f80730d6e1ad429384c904be4cbe29e8e8ca65b3a348ab8de48e7f1adc03986b50a4e14a4031804908460e9422187ff0f8a1cfc994c10d01254c861d284230092097c12c8e411c3e395c0d281f726420e24195833326363a22990c6b50fc620743c192b103c54c3e2d3930e9d3b10c41c386b70d6a149c0248e9d06560ccc98d92971c460e3a98dc6b707bd3a7621886b70d6a149c02483910b663a72987c38f261b1f6c43187f908854c162f081f726072bcc57c86391601132603984c9013a027c05092ed058e4afa976c6b70d6a37848ab8e66a57f1adc35a928f22ae09346ef528f849a3922264c2c7099149e61d5843ca4bf09a424c8daea4831254754523d9d4e192a8bcd28f1b693a9e02485a723de07dc0fd92e884d3059c03182689d33125475a4e23874a14f475b4d6b807a02126b3c53d1d8d13260b3807300c61adc6b583c723020f6c1ef83e100460cec2648dc904aa0964107824d0422388c8ec8e271cbe3a6421381f7005e359c91e826c9c471adc8c0843108463a9c9879309005e1c1c0384dc98d6e0f7c19d86b50a4e0f6c1e382d9020e1b0c36086bd17ca390c218842307423944724925b22ae11146ad815704a6377c19281231c7a0bdc4fe44c98d6e0f7c19d832b23020124264825504b2093404987350e72218c429871f0fbe4c246e492411c4d3726024838907220e842d98e2289931adc1ef832b078e01245f29273099135ae03985af1ad6125493a4d6b82ce01cc031804901261ce442987df1ad609547238dc91c8b12547224dc984aa0ccc264c0490d6e1ad42938389074a13226b5cdc900e635ac126917900e6059c031925f24e31254713525f8092024c24a92418e72214c3bf873510c61e6c0248e5f03ee09b4108820f003e067c0f08287051203e46d7522b83ee09b28bcc06302ce0124049873910a61dfc3ef838722f238ac94b8e6303ee078c00a8390a2f3018c02480930e72214c3ef86b70d6a0ccc10e852707120e9474ec53d1c5d0876199804901261ce442987df043935ae03181670092024c39c88530fbe391c7098e9d1c8a12946b54e9d8092495a6e4c0730b5e0b6435b866b0cbe1ad47288ebf04aa38e474e927508420f2c2528ec7056e36f48ab917901620a246f8810b1b913a7672882551c72059c031804901261ce442987df1d3a3ad425282691b793a7635b86b506663a741d28ea18c7a3b1a74ec049071138261268e508b5f09742d7849515fa37b621493148b5f059c031804901261ce442987df0b5e2bf40b38063094a09647098d6b84d2369257ec2591c8916be35b86b50a4e012498a833307120e9412c84c98a7a3922134c0b103bf0a2491840738d6e49e403981df23023abc1348afd058e3a3c264922b02ba497a264cecb099210c40318049034a09442d985af23dd2bf604a80a11ad516c61f0843e84d349e40398ecb0d6e077c8c08eaf0862018c72582551c6616cc2d882571d1e059c13445b180e6392c04f824d1cd109a612a8e3304d21adc8c08eaf049a49b42d7c1f71cd109a635b91811d5e0e841d28ea122aa3b020efc07303be027c73482511d1e093426141dfa4f201cc7658eb9085a077c74782571c96186413484c984b638ca134c07304ae392c03181070d6a094473481f715fa37b413441df80e6077c12a84c283bf01cc0ef84c3858e392a0efc0731c6649e4765842d00c6059c02484c30992093473481f703bd08762d9839083bf478c108820f033e06a48f78e090b6216bc10e914a80e701cc74e82c703be0254050825b25d9077e039927903be3a7416391db02d2018c02486b701261cd439c886310a61cac3fc87df24e2096c72b9305248248649765271849e3a72920c0490d6e0e9421f83e107120cac1ee5219842a4c0475e4e9d80e6077c1638e9d013e025405092ed04a24afa74ed27903be01cc1638e950d6e0f7c19d832b2302476c0b480630092024c39c88530fbe48641288e9d24e216cc0c85219a4f23a5402493051c3e490474241918322386a74ece871c4e) (ReplayFast.packedGroup 6 0x130c7218afd0dba018c0248b1501261cdc43287e90e6a218c39580730d6e13247468e9519aa3a2492d92191ac9132616384c38992095471f84c904aa2bf47248e411c86394436e806300920cd4049873b108a206c03986c30d6e1ad435e8e45173a2d8c19291570985391612a8063050e0a7c94444c38a3a130a721c25d0993391457e86dd00c6012426480930e76211440d873710ca1fa439a88630e3e2c5403986b71d3a3a347438e1f230207dc7448e4322b63a14017832f00b60f341cd83e10892125429485191d1d390e049873710ca1fa4333865f0b4e17648f783b91c853a767228afd0dba018c02484c901261cec422881b00e63a7471c92711d413a7657e86dd00c60124049873510c61e6c58a80730d6e1ad40fb8adb05be09c2722cafd0dba018c02484c901261ce4429877f162a39141638e1f1d2a07dc2d9925c9c8b132457e86dd162a018c0248e451c3e390474a81f70b6649ea0cfc19f041e08448f14e4580e62bf426486dd00c60124049873b108a206c39c88530fbe391471c8e9d1d4314747194e4595fa132436e865f0cce0e1c2f080731c0601cc19a8afd1c8a0e1c031804901261cdc43287e90e6a218c38f8b150d6e3a849848ecb22aa4bcc75f8ecf06660efc8bc4e458cbe199c1c385e10d6e38bc9868ec689932bf436e833500c61ad42648e45058e4a8c70f4e459c8a2bf436e84c9162a09645f28e1325620e6c031804901261cdc43287e9066a01cc35a864b1d4e390e225801523fd1b760b3815d265a1b72264c4c9162a018c02480931c860b1c70f4e438e72214c3bf80490d6a07dc95d44c9962a01cc03180490d6e391412c8e4102ce024c958873707360e844328e430fd24554264931522f30f3475ac3e10895391657e9316962b2bf419a80730d6e399c58a8eb51ce2096c70b8b3d1cbe36ac12b8e3d0c322b540fd8e6d077230b402a8992967b096c70b8e710d861adc333865f0d7e0e1c2d985e11996391410386190412398c59e925b048d3ad658a82d90c6e4ca258ac33500c6012472b81671d6a024c39d884510362c5472f8e571ce2059c03984950a3a39a258ac3351cae059c03180491d6a024c39c88530fbe2bf4039917904aa2c528bcce711d3a4b3a75ac3351bff096458a4afd8d6e2bf4211842708424d048ec825f1bfe460474482c70b5d37fe2138423084247649a08e871d5209641638dc89b571adc9274afd866a01cc35b8afd1b56096c6ff8ad7032307dc0c84dffa2f20cd457e8dab04b604249828dff1c8b095c71e4dff8d6e46047318073248136ae57e917900e636ac12a925f1bfe4a5c26182c71c8937fe57e8dab04aa01cc8bc8dff24bd36ae57e917900e63ad4971816702ca36ac36e52e395fa4b8c8bc807300c601249788e951c3e497c70181f70b4e49ee8f191ef042249ea978c0630092024c39a88630f364b8c8bc80730d6e1ad4978929719b20b7c13881f724e238ca978cafd00e645e475a8e39093a09a46de525f8d6e3a547438e412302497a94bc6b70d6a4cf275ac6670cbe4a5c75a52e3866a2bf48bc8e571cbe39c424a8e6902ce018c02480930e76211440d933495fb097c12e917915fa059c0b286dd1d0e36ae2528daa95fb45e419a80630d6a2bf470f82592546390257ec2c70d6a45e4971864b04b22bf495885bf075e393a971c33500c61ad472b816704b2097471e8e172547069491e517980e6199c32f8387254645e412d8109252f17847015179a5460e9403980490d6e1ad48bc81670dba3a542938e030a524c3a8bcd2a322f2095403983a500c6012435b80930e6a1cdc43188650ff21fa494b8e951c82335421f93011d114a5e951917904aa018c02480930e6a218c3fc8073074a0b1c35b86b51ca2336422186df0a52149c7255179a5460e1c03980630092199c32f85e1252e45e404952978e72214c3ef9296a59f0e1c32f86670bc21adc35a8e571c2e39c473486df0b66333a951c25f066a0974951816726414a8e1d2806300924a8c04987350e72218c429871f0fbe4b3c1638e1f03ee4cc402d52cf866a24f2951d2a3074a0964958c0630d6a384c0fb92b126754a8e19a82591c79497e74492418c3233428bcc1671d2a380e35b86b519b2334431c8ccc866b093c19a4de9a59e3a3a6b3c6192481335619992f88dbb059c0b48e8e866b094419a43379bd2024a19ac0730d6e359c19a8253254645e497143359c06359c039806300920cd4747932d02ba094c8bc80931d0e1ce425288531b561d2c99743359ace387c039806300921adc35a816904a63a54049873710ca1d6c3c587e922f23a1c8c08e89049a39040d2861925f2335410583d100260cd419b86dd0c5a044427b914aa2f33a5470f86b70cce197c1c393429acf380c039917924be094c6b384951d5b1adc35a85270a7a3ab26b3c6b70d6a149c2188d66a4bf1adc12991db1d9610c421692f11d5d45e60b38e0300c6012492f825301261ce442987df1d423a74938925f1c06059c031804904a6024c39c88530fbe3a8474e86b70d6a149c28782690a7a45e2750c6b70d6a3a829a1c5e12619497e0b380630092094c049873b108a206c92f82c7266e059c99ac0730a394c362d98ccca4bf0b1c7044e03a66a497c70186b70d6a149c1298529259e0e949869296a67f1f7499cc8650fd1497e92f93358846)))) (q (q (ReplayFast.packedGroup 6 0x2a402485a7167a07dc616925d00ca06943c18ea7103a1c9c3a783351b620a2407a43358cd6197c15b828b00a2115c36186b70d6a1af421083cb066a16bc8ab8324967b0a2c93b8da71b064ba407e81fb240918f614587db1176076447186b7023a02d412c80490c7a385c7098e27248e368c6bf8e3300ca356c07e8d550b7e024c71b87350406484a31ec28b0fb622ec0ec88e30d6e047405a8259015218f40fb8c2d1ab6332c6d88b3d1b19356e35a864a9aa736bc59e8d8a9997069403280490b4e3a9c92e842b0f0636dc6c8881d051203f491a463d8516398c93b8da70c7a019c9184c2d9b022cf46d248bb80a237446e78dc3092a014412c8dc5034a019c6e3809f0d6a01cc6ea924324791f6e12e87db03b22b5414588e30d6e047405a82591176398c5cece2b1b6236340fb8b3d851203f49024ad580a21adc35a816b02c201cc6cd85410a4d238e04e809f24aa357a45dc3330852019c35b811d016a02a40ec804901261cd439b873910c62194429871f0e061d2c3bf84551176368c97f8d7e91771adc08e80b50152076402481a5002e00ac6c18d7503ee0a248f544558d6e047405a81d91c7a36046d284551c251f6e0288dd104ba0a2c0288dc70d861adc335865f0d6a1af46e187db0a4e126429e84af0a82366415b8dd3064a36fc14483a505ee2d723edc0511b8607dc12c8dc5034a10a4033809f00921ad4039931e866b0cd47178db51b1e399c22ac0fd11490a2e02884570d6e094c1458dcb1d2a047401084550c321cfe1ef8e8888ab1cfc145c24f00a21adc145845523021e2e1ef8dcf0042047222ac28b04a6014422b866b0cbe11540ec82b7049a1e2c74c8d6703b2391c6d2816b0e111e2e12681d900a21ad403984c30e121e2c7158db10dbe0a245de47098d6e047405a80a903b2014422b804900ce10b430c8e131b02369407e828901da1d34422873b0126027404a8ddf2416356a261c05100e61adc08e80b5015207640248e511d962b5403291db0e9a211439d87090125115602886b51b9e37646e18b15117612546e08dd503e61b7c580428b84a6014402486b709860f1c1ed83df07c20084195833b239e37346ec8dc3252600bc1d0843107221f6c3ee87e310c6219440e87d30e061e0c1ad8359049a014422b86230aba01249128dc5034a4974962801703f607cc145845523f1130e35b86b50986149c129805108ae19ac32f88e303b20adc126853d095e150419a87a1167a2d8c1d28e230c3239225b1c6b512620b944b54b3d8f4207640288457009236f47288e391be20a248fd48e3870e49d402880491bb2370c6e88b150b660ccc45d83911b821f8c0d081f3103a1e0c0f144c38cbe094c33383870bc2014402486b70d6a01cc26183c707be0084195833b239e37346ec8dd525260e8421886df0716238c3ef88530e72024c04a833524b6354a261c65f04a60e1c33484c316791c2604e80950e112cf61268b1580a24bea57ec06524612b560248dbd1b2e24f471c4a9f82d636f46d889998c32369249ec28925851fa60ec92f68e1337c49058d7089870764253433580a2027404a80a11bd635a49058dd28323486c38f407382d605bc6db81d91ba9014e024806724e64c92028c6b700e6064404f80a100a20cd46af8e6724b64c7412f810904b62cf470b8e5f04ae38f430c8ad500a607ec2618c2c866b0944028c191013e014449e824f00a201cc0c8809f012a028419a87090d6e1fa46b28e951c3e496c744861913322b5402883351d2a01cc0c8809f012a02843848d6524b63a2430c86b700a607ec61683b91d25266670f8e950d6e199c32f85e11d0e16cc66547e9858e01460398191013e028419a8709013a1adc35a805125da395c7388e3d1cd2095436f8e17259e397c56d8191013e01cc35b86b500a607ec2618c3280a301cc0c880a1066a027435b86b51c124afc39f87e904aa392c36f899900a22b6a3f4c1911bba027405092bf066a3824039809f0e121adc35a87e91d5e4cdc36f824d15b6064403986b70d6a014c0fd8c330772393a3f4c6b70cce197c35a83870b66178466786df266d1c267338e8d058e4a3a261c3b91cd90cd61298191013e37fa0c8c073066a064426187e90212096c26484312566095c98381f70e111fa612f84c28c7b398c2158e688987064431e84c325ce37a2261c2c7098518f63f484c303221adc35a842f058e18f474747e989862bf41638e8c8b5f2e745b144c383222bf419a80730d861adc335865f0d6a1af426191db099216bc3ad8431085a4c1c12a878b22ae3ab41928de72302129415b8e8905ee2d8a3c5c6b724911d6e36186b70d6a1af474a8e511d9609548ab8e39064a37c40fb82f7153d16be0c891db15fa1adc7638ec1086210b475691811d6d13269288e708987064412c8e4109862f941e3842b0b5e392a261c42f1bda37247254191866a01cc58a84c30992042412d875b03221c2602486b70cce197c35a8adb15aa18e410486190e122b4a3adc4c30992096c0848b1500e6018c08380490d6e199c32f86b504ae384c0fb8adb15aa18e456985e1070e2f94945920101264a1c8f144c984be130e58a8afd00e6018c02486b70dba024c39b88650eb61e2c3f48e43098613241638e951d0e4604744861925f20f44009801507c20444105811f042208540418d648993) (q (ReplayFast.packedGroup 6 0x1224074473f99621d7a193c6c90dae0c8218fc3270d960c7a39bc16b24091cb63e287f08c770944049445790c61d620c3c0610132086c019806c8127115c0c380510e7e34f46998067242a04dc08f920b03b2014435b86b51a5a34649608d151a2e012c0b580310e8e01b439688650e6e18ec0498d410856455c6a1474780a2084410a929d1a511cfe0288d3308ae061c0ec80511a5a4a8468c8d1d02d60bdc4428d17015603ec02881d91a32012c65992148e7702ac07d80ec8e7300841c14457849e115a39ac0511a61115e0c381d90cd6197c15b84568993070c8a44457820e195c0288d3d04a6352c30c8456830f0cd4145818704aa1322387c1a703a91c26049873b108a206c28c4187830e0cd2134c10d1c05061e14580511a7a061c38482690e1e1cd42a0819a8e6b1adc35a915702ce018c17a8455085a132431f80511a4a48440268093245e1cd41088863041e1e6c0d492bd04e11c3e0288d3d030e1c24028870d1a4a115431f804d0e1e01446fa8d430dbe1adc35a8adb1aee4af2387c42d0c7e059c03180511bea350c96080930e76211440d851c8e1b067c039426980a234f40c3870900a218fc3868d1d00a2349422a816700c6028c026842d01261ce442987df00a209a468c84a524ae34ea386c6bd0d86061c192870900a21adc35a8d4b1a3a37d46a182f70dbe2faa384c259099118fe0288d2c8c7b1cec049463b88424aba264c051058e34a222bc24d1a5111560288d4a866b014468d428b80a234ca0c3c24d030d08766bc8070830f01cc129819f1c1e061a0cfc051058e34ca077c0511a7901ce694805180e6096c35b819f098601cc02880ef04ae3712077c0ef00a2371c6e181f70d6e067c8c08dcf078e0874048808900e6115c02486670cbe0cd408485e125260824541925d243e48a492d83a51ba5067e03982570d6e067c08e8019003e0764077807300a2115c19a81090c7a0a2c905921f0e0a073c31f428b843a014422b870f0c321c3210ec0730516096c10e428b88aa01ca10ec28b0d6e130c14580ef0d6e460403980510092370c6e78dc703ee087408484310b66095c975428b80e6096c039828b08ab115412888e288ab027c03980511bc50a2e0398257051603bc039805108ae012419a81090c7a10c421692b30c762f940fb820922f50cd612f8072851701cc12b828b00ca019c723428b80a2115c0778073033e095c12f863d02120124049873510c61c7c22a8619265638aa0cfc07304ae097c58a40ef84a201ce02886b700e6372c08e80210e7e0144039845701de387c12a8e410c32097474a40ef80ce014403992db1b961adc08e80b51b1203f490a811f0516238c9258e57114a1c84432872d01de05b40af8e8f1bca4cb49058d6507ca01ba077c28b00e6395c02892db1b961adc08e80b51b1203f447188a50e3e218c3a380a9009203ba039c28b00a2067c19a825504ba01cc35b918100a21e2c35b84c300a201246e392251bb2027c21880930e72214c3ef88e726350cd6028833500e701cc24c8ad4866b0a2c35b819f23020f1c02883351b56373c713809f03b204740fb80b51aa50cd6145819f0d6e0cd4261c11d079700841ef4335843a0f1c02880491bb2371c6e192930862027c0fb931b067637341d0933b245200340f1421d8d6e460402880490d6a096498d80210676473c6e68dc71b9e370c6e2802f0742027c0fb805b0e3e218c3bd92ba833f014422b8335033e095458a81d9153e0cd40cf8255162a1adc08e80b501520a2c47181d9043a01241e58ea91b62363472380fd00ca130c04991db092a3ae2261c049240d0f2e19a819f04aa2c5435b811d016a02a414588e303b2012403383cb012649d4215842d092a3b2a1e5c05108ae09543c180490e72214c3a583cb0c321e821e5c73910a61d2c02487e8833f087419a828b00a2067c0ec83cb02d601cc24a8dae87970a2c19a821d033e1adc08e80b511c607641e58b9d1b550f2e19a828b043a067c02884570986081c38484c9085610b41e584210eb63b1a384d29d0422019c35b811d016a02a490a811f11c6076402480930e6a1ce443188530e561c7c3a587090e9a491c6d18d7f00da03f46ac8057045a22ba3a6c0670092024c39a88630f36084491547098092369c6c1893d1c2d130e3848e990985067e0288dd9162a371c6e88dcf1b86019c216819f02d601cc2528d98833f07dc04f80510092024c39c88530efe12746cc8289033e078210ec3350516014422b821d04aa2c540ec88e3153e1d323edc2f703191d3658a86b7023a02d405481d9070e49d4028845700921d3403380930e72214c3a587830fb618643f4d2ff1b2d1f6e02487a1a5fe36023c1c9991b791d360248e471b62363403280fd241d18f67318e3d0c3239c210ec335051618f40ec8ad505160cd431e86b70cd6197c0ec82b711c60e1c93a86b50e9a149c2a084af0a7a1e845b183a51c463b1c717806704391d3619a828b0fd218f61c3865f0cce178493a80510d6a37646e88dc30b6618f41738d088c7b019c0288dc7013e08722d7c6df15ed0cd612e87db051622ec0ec8ad505161f6c45d81d911c61adc08e80b504b202a4024863d0b5e384c6d18d7f1c56019407e80ef0e8e1d3443188450e3e1cec19a80928b5f1ad432586b70c7a0a2c3ed88bb03b2238c08e80b504b2) (ReplayFast.packedGroup 6 0x741c251eb807e10048edc33b06f947664048850a3ab14442728530a317188c7365185900a20b42c1865108f145f622f848ca2f70b7c166517986e612328b3c69b094d457e34d82b0a2930b841474ecf902a20ec30f4ecb86e6168a763c7bd232e0a02760c50f09b53afe40387bc9d7b064c1914eb9a31a1a8a75bc56b004920464088eaf900e11ea756c67d0d453aa621f835b0faa1fea753c8570d453a8642c847b0c9e1a8a74ec0dd09193a662b585690049398e2788e629d27117c26c4e8f88ca136a725c4e71c953a364c282fa9d1303540994e878d261baa742c83b10293a0695487629ce3219c95482ce9cdb019c0328e4e9cd336a43514e6380c60184098c1830261395e4088e5190b21a8a727c55d0c3d392e22984d08ed31fd43b44e49809a1f8c93391f524de00340f14e4780ce10b44134e458032073a721c6d50dae1052720c4ff09bd362e0c68d8b00d938fe01f807e9c7b0f6c1ef833b0aa938e602081d49c6f4a543ee4e33871638be0c8805a8e7700c402580971c4e1cec715d1e10e55389e095806c9c4719dc0ea4e1f805e027c10183ad00b5384e1f380350439383e283815a9c1300bc1d0838b1c07064402c4dff88ca13626fac0bb022937c6319841c9bdb16a43204deb82d60a240764de988ca13ec28f84d89bcf02d409b81149bcb026c01a83ef00e1378e08a81190186136268cc2131a3137566ea91e9028600ec11d8239033a03a433c85429bbf0f0c5f245cf8b92173c3394ddd8ae219ca6ead1e9028600ec11d807f01d2142433c83149ba7142c36c4dcd868a0d0c3394dcb8fca0e226e4c33d06f937060a58dc1062b0c7418a86d89b8305242a1827700f61132696c23b1a5936fe24583809b7b0ed41cc4db78b32183a420c8411b6b007c06f431186221b626d8c6930de6148c3754daf80520eac1f780591b571c1c0374da58e521ffc2214da3a3c2485a6cdc6f50dd1366628486d89b2f063c3ba870a9b230cb41c44d8f808a0df26c6c18f00de362e94a877085570aac15286729b1316ac32047458e8a1cba6c1d1ad059136061f7806e9aff0bd46994d79804607526bad16903a935c695b91710e1535a6358860e9acf08fc11e86d8881b053c206807e86130c241624d6586121b626afc33906f9356e0eb8d5980460dfa6aac82726161c7c3f2805b000e0e226a9c827242d352e41393229a8f14f42274d43a56e3a040884d41903a190a69ec05b1a7747f459e4d3784be1b9a699c287057534c6196838a9a5b103c0404d298d261b9a122c16501624ada120c2450daa0902692c339076a0e02690c01f03ad347620580809a370ce41c047918f22082a3c4c0650426068c3c44d198346345e929820a9a2b1aec19fc7cf05f50cf619f833d0ce5335601e823f08260202665c6f30d26148c3734cb3a3c24ada658c851104a14ba438c0990066086c4384c2d8f0245c407a4beb81664b525f2c6b10c192e7634d82ae856b48ec07a42ad855a199415a4b63a4ca0e2a43bc0b101e921ce0b491de8013019c004487180c248fa10ec061043921be02691ee866f013419b486d8d02457a029c42900a521ae027922890d3057c8ea4865868245ba431c0a124f1216e0338cd48a3b10cc28e4853808245f239dc15f0e7521360af92fc9097057c966484988464c9a423c0611d7901460288df4908301040e7405b8092016a02bc04900ad0176024805c80b3012402c405f8092017a0f0c04d03c101c6030807084170194105411180c604421c6c04f07190e2e027838a80db018403643cf80ce0f3a1c4c04f07110e460278390871f013c1c741e7809a079a0f1c04d03c5079602681e481eb012c07a40f1809603c2079c04b01e503b602580ec879b019c1e643d180ce0f42037c06100dd0f4e03383d2906b216c41a47b590b61ed241fc86b10991fce43587f28f2721ac3c9476590d61d923a2c8530e89209e43192ee8fcf218c42047d190c61f9a3e7c7d10f9d1f063e887c08f5f1f443d747998fa21e623b6c7d10ed91d5e3e88756904b209c4124809904e20223fbc8270fed1dae413876a9077212c41f4837909620da3fac84b0fe920c642588308e2321dc38847c590ee20ea27cc7c509f121163e28848903f1f1440f47ff8f8a1ffa3ecc7c50fb1207640e88469073207441c445b908a116a40dc84510351dd642287748e07219438147d590ca1f5235dc8730d75214643886ba909b21a435d481590de1aea400c86d0d75194e42886528e23213432944f9902a13e222dc80108b5005e38880168e171c2c00b47038e06005a3a0c09d00921d0259ec04d23d52c5633a918a95ab18bc8b34a9f808246122cfc6770b3d1bbe35a86ee8ddb1ad437646e98d6a1ba2373c6b50dcd1bae35a86ea89b71adc26d44dd8d6e137226fc6b709bd136635b84d88b3b19dc2ce45a58cee16922d0c6770b41168e33b85a2891b19e424646b38cea1aca270c6b709c12a0e1e3863a9333014494c493d80a2350a473c0511a81238e0288d3a9177014469b48af80a23492452c0511a411fc60288d1c8fd3014468c47df80a2345a3d0c0511a291e5e0288d468f171bcc36c47898f12082a3c1c62f0db11d063a080568eff1eac0a9c84b0f2d05460a986d702a11dee31982428ebf028c17b826a8eb707c413647598c6610523a6c39b26211d2e2a081968e8f))) (q (ReplayFast.packedGroup 6 0x4fc627393f0a7eb4fcc67c862919054fce312862318f14fc627a84f314454fbe1d29118987b31049388c3ca7db117c26d51c789d6471a9f5c673067a4fa62b78024879b0cbc1f183cca7cf16fc1cc49e389ae149a4e8c0bb23e127064e081bf0386278a4e0c9c1038a27429f2c6970bad4f8e19684231bca1cbc9f0d26707114f7e0cb917503294cd633f855b266a1a7a9eec5b303c54f6e284848ca7b34f64352447989ce114c23c53d990ae4f4e273845327a54f5e37091390d454f1601893c4a75706849d553d586220b12921d2430a6d153e26b81168a9315242a74d8b812e362a9e9c80508f14f460af93cf81564ada9dec16d256d446e28593bca23344641d583ad2241446688c83af22354f360a486d89d2f0eb474b53cb89fe106a2a7c54f0db14f1e09593c6a79301940d28702a78f025c03753c5825636323a2c031012e1d129e1c66d09194f0625d93bf8a124ef622e848ca7430e8c9d0484b8512212a9ddc697094d4ee610d8070903f159c2ce475190ba1a9218cc519103e1d42188c31906211c4e3898440a76f082489753b58ce2199425353b3834a21ba9d8d16325c94ebe10d91e2a75b00cc10e53ab83e221ba8e1d1c305014ea601a821504394c6698c80729dbf3d641f38edea74f41e41d29074a74b07cc85053a38d3e1c4442a53a1873e3d329cfc55d0c4616129b5c5670b3d3c9e9b58f26a73b183c30685670b454e6e26b811c8bbf470414245db8bbe19842ed5399874243e23a2c12b0e894e5e2ae9395a66a1a928bcc45d0a1245e2079c28901e54e4e319807b083d4e46183819aa71f0b7c8e2538d86660f328efc16523bd4e2e0e1827ea7134a343525387838a18ac2c5474580de1d1406c5385a1ea3cea9c1c7a905014e062768530a6ff00540028e32962b1a2458a537d86b61f5439050f5874a0eac87a537b8e3e486c1c44e379c6e01ba9bcc63122ed4dde34782b925fd4dd634686b2a6e718c436c537181a61202704c32d1c114dbe975827ea04703ec77a4fc9a04603fc0808fc8a0473f6c07e9022985b30b40f3536d8d1a4bfa9b5c1f11e65481616a9204a6d30a04411d19710453c0e78181f91e0941960fd820320c94d9e28086d8a6cb400c77481fb1fe54d8e02a8f06a6c307dc0f99096a6bf00541c8535d8ace17729adc7250fc20e941c4800700b121ae43581e2a6b314040ad506f8fae1faa834d06f03ee41a29abc40126ab0cec1eb5353815a049c08853518d2a1ba29a7c09924dd21de0b28876a69b04e403e534b88ce0d1c3395349827a47ea9a3c16b01e9350e0b280b1024203ec6a1534583124d0e74686a4999736c412f8ccaa6830d1c1ec533d902a20ec30d533b8f8a1e9299bd3371202034c51b5337819e03544c0533590ae20b42c1533188ba4cbe34d8672a63b18a498e51758df645d223ec355265611f43288589265b4bac140532b90164ca63d78282a64f0d54991c55d0b054b1632792c4a643141c2ab52b38d2a0bb4959531f88ca13648f784a6a63b0d4c2f88582a58f1b5436392c6a62f1b54369815702aa00ec04052f98ace4be28edc59f0b3a01148ed47f5902a1fd41fb531589ca1444265530f85aa18cc03d8246a61b0d8c1b880248e73006439c530b85c20bea984c03f01094c1e78f90b5074242da982c567072a1772980c68b25ff1be435952fd89e239a297dd0d11f76085486f52f98bfe167294bc2d90dd140d627682e5252d3e2610d8fa69f0b40d47c483e31f0940d61f283e720694bde1298320a5e7490c29846538ca6202423c52f18a1a106a7e7cfdb1f9e048c7b952eda5da0a02977c27f25db1ebc43086a2a5d720c43d552e9819e0a02973c2e522790e161c286baa5c745ac13f52db90ae4b568e0827ea59f15742c24ea189da214440088091d414b362778800a58b11ec961c28125831ebc40552bf8052015a959c6f50dd5480e2db86729fa3159c3394f9b9f363f428cec68125653e6e9018fdd024e3e6a820d19d10f53f467e89040a5771c6c14752b3851e1a8c38dc71b10c14ac628884cca55f119426f4f93825604847c94eaf9d5e2002951d1d908f13f467e8812b1f1d480e09081231ee903b690180eca53300fc04052978c4e082443392a9059106d60d981b50ce54a4e03292dca51f020416a807e87a710a41998391267e0f4a6dec3391b794a2e21683330b660e42944c0670856209a943c203217d49ee0b7926ea4f31a0c3715277a2aa136c2438549097549d62f88c44a4e317ac2f28c3ea2c7458c42a525f88a6133292ed1470d3d495e2ae8588a4ab0f941f18f76a4a736a48994e039c060e22717c423074a38bc1c75251892a0d1437385c9073134ce1838d32a49f00a41f2806ea497131c1e6524980820392923c72b00d9490e4128850a4830284210920ea47f1864321453b815602c47b341998a76052c0cc523d81820472907c04b241d48de022859903a948d60228024a45f15b434c8672a457168c3178631010948a60d182130415489621885a9071503ce0af923701e51da627b806b07ee1da40995219895212bc1be521784760202909d1970f95051e19181470db1481e172913322721b92902c50d00f6056a900c55b0b0921f6298882510f947fe37c86d8a3fb19f438c51fb816a0452071c0e90032038a8fcc765104147be1a08398870b1db4099437b86f6) (q (ReplayFast.packedGroup 6 0x19f4976552d9a1a189c5ad552b8c9e13425a9cb530c4a189c5955529887230baa93ccd10c4e2d02a92cd0b0c4e2d62a91cb530c4a319aa90c6271619546e228951aaa3f192c888551d8c4e2d12a2ec62f28b9546ea36848c972b2e542748b80aa3306e494f5517a2d2073aa8ac3c3089d544e08384d0aa2306fc13f550f907e1f2417e516d838a45b25a9cc830c5a2d4aa86c4f109de28aaa55c6f129552ee633e86811771542e67c862b16a5542696d92e4a88f511c352550789de13946325505830204baa81c4ef1cd1505e2789416a3f313c48fc54f3837e53caa80c1c5038629faa49c0cf02fe524aa7fc6990ade19caa7ec1c503862a22a7dd4fb198613ac52a54fb89ca13c452554f580aa0412662c66d0cc653d263ac13d091931a663a84e509de31a25cbcb9f09ca2e5a63acc7509d23312297c4390a5d2f3685d81f71e7d2f2e5e58bcd09d22f8a5e5c4e509de2f2aa7cc4e5139953de50184e5140953d60f585e0a9e719f4a4154f180860dfaa77c6a30372511a640c67d0cfe3202a76c189121153ae0df8adca9d353a451784ef14a953a627b84f118e54eae05193aaa9c7538c27784f1144d539e27784f113fd539627b89cea9c731ac27b8a4ca9c3538463a84f714ad538627784f11461537e27e845f29bb0114020848ca9b7536c27284eb1469536e64784f114651c5e38b869ea9b31894a6754ad8c46497499151f384c652b25a4cb4923e61b82a6bc62b107d29de0e281c314ed534e27a94d2905f20bc9914ea181aa3a828a5c0d308f515de2bb914aa9ab1ebc13f54d389ce13b452154d1808a0e02a67c67f1cd11b8631c86830dc1533622992a29d4f213c753518586ae4612a65c4e709e613b462f54c981a65252a63c4f5294d531632a86590bad530e0df8ac4a9834b0c24054bf8d0e1c4275bc5a50b3e0ddc75b54bd838629f2a5dc0cf12fd52e60c49242a96f1a6415954b58ab206e42cf4fd18d363f42a59c1c529634b6c89954af80d204d2a56c17105f94ab62f892aca9571a2437354918cfe5242a54c1c504fd4ca699486ba98ef188ca544b498ac218e430d4b29969218ac3148b2896932d243168c76a953189c3128b26a94f0354a4a54a5a942528c51084ef1469528e27884f718a5528627984ed09ea2892a4fc03d00fd52765e484f71401526e0c18d14a9334ca4419549784c6090aa4ad2c525d9524e1709382868f0d1c2b8520183864802a48c5e50d3d523e34a86eaa3b34764240548d86820f62a45c63924f15226311883ea67b1574311933ca90f159c767c6970ce5237e76788dea8fb1ad4a3e4ae98bee17ac5745485830605fc4cd5483a88e1a8aa40c5f11435502e01280df28155076a0e8a06a8ff060c482547d8d2619ca74ec50906ea3a72728c7bd0cfa3942a3dc2d123fd51e616d942ca8ef1bc4a08547585c250b2a39d39d0b4951c608382cea8df008400e80e4a8db031c140546b86d63742a34c0d305011c6633e87188def19d437b86d8925324a4351471981a61c62727c6231c9d519e21a8dd0a8cb1a1417086e2a8c7031c0838158a8c31a5c2f053a38ac219fc9d1545f85be4b948cf82c8a62b0d1c19d859c9caf19f472b9314a8bb0dac97c545b8176045aa2cd2db0d49515e42b86a4a8ab4d2c1ef54518bfa159ca28481f8bfa207aa29c6b11e0d514634585d6a89f18e4622544d8c72339aa25c6391955512606a80d31215511e2ef8856a62b114c98a544588d219caa21c1c32831510631c913ca87f035406988f4a87b03dc23480c4a877484c17e4d4b814e352aa1cc55d099317cc2645437803a0752a1ac6550db147fe33a91fea867463435251ad859e46b413f5163a2c61a8a19fc33f101550c61b585a2a85f011420f528da51a44caa16ce8d226550ae1bb9429839a168a806d00520221b7c806542794de035465a542586ee107aa11c0d301aa23faa10c83f10ae4b92a0fc8570d3d50760c0894ea8370354a0cd32b0901505e0c1812ea3f3060c29b91f9025d50561e183b70bb5504e1dc85e10c0d504634486eaa7ff060c60553ef835207529e4c62319bd4f1e3118ca49d9f188c2ae8ece870b03541c253c58cfa39a26d4cda90d49494624d9250a40f1a1490353358bca4cd29adc097278941a6050935aa0cb4194834534f80c24d3a9dcc0a704e149ee026927a8ed318b43b44e2f814238ba6f6c4311bd9014e0508052a74310d49f7539380664ee2998c04d27914c9e1d393a0a55b188c99352758cf24cc292bc5e524e9360604d8d809c4f00c47134daf813636ba736c0a32559216e214885a8a3b05bc28e41af835e4ffa1e6c4210799376601893c69ba314349c94dcf8c46495a6e2c2e1236d211e04a88469b87018c35b80671ba246046e780651b8a09546e182591bb2199c32f8e6ca6a31bd49a8440d807610328d2c6f12349503e202823128135024040540d87b60f6422f940b86761232a04c01d07b1501e2d9886a9d0b018c03282ce8447088c4724e6d8b66178447042239cda188445e881500c201940a98223037e22ca736c6210c62237c7428e6ca80b0714111540383264c829a8c2ed26a1500600f801903a94cce9998001001e380a6cdc6931b354ffe14a81eea7fb069c0f7537f8cde17723afc2130ebd21ae9bf886aa7f706940f34fdd85b6060c7ee53f98a4a3a3a9fbc6f30dd5) (ReplayFast.packedGroup 6 0x5252b33d199025d59963b59416acc70b6c16552b989de20fa0c6c09d031a4ae402c5661820e48e2b2fc3a12239597628591928f731ee48e4565b88ca1494253565981fa03ec78656578cde19841595629a3821c4441f84e32a35571631893c30b4541a62119068a7a303ec9e8558b80f65712a6dc6232b15500e37d9402a94713d4a5154d3a9a6536aa15c63328554c8e31193229d9718bc765539381324e4a713c0971c4d496618392588dcf1bc4373502389f6408aae0c5012b8149de318962881e701340795233809648ca0a3c2d3028d21ce1de92768833018c439441788321b4c20b52658b664a2c93281e496c716cc5b193dcacab0eac0178058aca71e043928057000a078a701c0ff20d20e948b8884d0026000c70151df80c6477aa1dd43b050159462748800a82305fc3b346e78d121b9c12f9410ac9f1a4432486e8ac9b094c376564b81aa0a02b24c04306f9591e8e39645a3320a02746ce8d0d3d590e06792ec8ecf13ac22980d108f61d9c8e352c78de60bbc3748253258d55deabb95feac83060c2788530ac7f342c3128c88ac7b09d4125563b8a2246dab1cc0f7056557be86195eeac6f0b7c3d456358ad20da42ce56338b4a167c2b4837ca99b139ca6656318f9e4c2a779c10101f63bca158c66f0cc20ac22e8c5d10ce558be16981931c1d4f4e42b93d31641308661084ed09e63052b16c6990bb958ae1ee8092ac5315ac0e5859eac4f056c0ab80b52491589613d811cac4757ec0125601ac02303aab3c69b2acd08861048220a047147c7474fc99f923c1c8118eeaa6774cec30e47058c7e1c143d055fd837e57f2b10c21305f1587e1b484610919587610382c8a88b1a5ca22561b8d96056a849c2df2a753e268658f89212558662768aceac271adcb09561785be0b2a98cc63f01264c644525615858a0abab09d0c3265d570608995c0a65f11949975611901e1b62b07c20905911c1612b8705042a01ca6c0c0351b0155ae33781ab2ad5583605d80f89c8b007c722480f901e055ab05c33b004958261ee85690676168a98cc2572631581e30c820aac0b4c6c04947a98f5209fa262c78f109e13141654aa7954e06fc58c56038d0a4522b00c2db177d57fe16f82faabfb54ec909827ea74f4e9c78355fb8a0211b408983d909bd2bd62d98af4a57719f495d8eac9c5f00b471755f98d3257de8618672abcb0b7caf255f580560162a5cc4ef29714d860df91aca1c3438478a9361211557ce15980bf0ce5577eaef910cabe30e8c1d78f3aabdf1a6ca2255edaa7239a2861c2792185347601f8d1cabd70a5c33955dd893e124c33955cf88ca570a870d5dd2b9d430e13d80249e8f43847a381f7218544ee33e913aa7af19f49eb55e9858a1cd2af3c4ef2bc557961728b6eabc710e429b55e18226137aaefd1110dbe43ba3fac4390fe957760fe81f11e3d576e7a190df03ee42faaecd30d2baf1a6c234827b0ce5575603d92f0aba71a6c33882aeaba30b7c16455cfa15a4d8479755cd84fa0cf2999c04f2665572e02180e4ab8f1a3cae355c9816e02e433955c784f60abaadfd5bf215a07ec79755c58a1a37c2ae1c50109b155462338348aa9f5544276954eab8311b426d55bf83f2080c78f55bd88d60f62addc2530dd156e61aa882eab6f1a5c2ec531d8aba4c72adac67d0d022ef2ad9c1c52a1156c610383c70c3d56be16282ac8bcf179c68355ad8be217cc55755ab8cfa3362ad4c6990bb1569e64984e918b156861ab95a0ab4b0aec35954bd838a52f2ad1d3390ff556861aa8c1aab3f13a4637514189d245029b7d36f0b09567634b867327d315b49f4559b86ca12326adc0451ab5458e33e91628ea31d442c2559989da2b026e7d36f1b9d451e3119146ab2f0f1c957559588ce15b47675593814e10faac8c7d10e551d464188750a59f029c8f14ea78d023a9a8a3c69f228e4b3a960d2c108fd5596ab287a4ab1f0d5c1aa8c18ab1b2ad42748ad0a89b5134679487d820e0552372c87d0dc934860208d20aa17542c31386231695562e2ae861cab13139441f5587838620a2aaac4ed2aa9561627684e5192146868d087b6ab07070c543558186aa11e2abfc4ad192555f6a8d884eaaf712b45ee4829a6de4b3a3abc757105155e68da9577a4260a02abad1c10ea555ce0ee85b498ef034c8d54b2998ee2ca2ab8c15502ae55be01d80e4aadb034ca60556b8b3a01140e7513ba2761a8aab4c2591b35559e2338672aacb2034266556388723092ab0d5472abf00fc0ac555d81a6556e96187b6a97310e4a5c5559a61a1672aabc34b08f155562728c92aaa70dc42d05551993a13cc638554f89de3162aa6c0d30f6d4f9612e93e4aa97159c2d05549899a532e28786ea991f532c6474d8b8a26362a8c7d18f0d452c86590862d0c4a2cd2590cc570c4e2c82aa3c08102b1548e00d802306f9323e64784ef09ca3142647cc5309d2323a9e9d3d32a453f4633b8fd0984330442778c209caf0f2472b52b188a64ac2aa2ccaf0c4e2cdaa12c50d0c5e01dca12554395c617dc61c55418a1a18bc00e807706ee54d2a9fc681051954f627684e7198554ee13282f8992b139464a4737851203f404f8736aa7319f4340867f176549060339240aa6f066c0aa4b7f89de13945bf553587be1072a99c34900494506433880d228154c619d83d8aa5f))))) (q (q (q (ReplayFast.packedGroup 6 0x499c41c881d0ffa49bc2fd86452d42564c22182e30a2613bc948575b8b520e8c211879f2eb3499c1c7575781f25d5605d8f6702d212647bf57538b660cb42188390aea33b1c1655203846a34722dec5bd24055d3e1da93e69f9f18ac3148b2e9807300c7e74bb385be2fea5b4cb6905b62eca5fecbaf05b62ff2ba6c2df05ca2d9a58dc2df16d12c4624d84910ce52c165888b0505ca2c6a588c2df05b62c42550c94305b625624a1caa112855806af29600ae9744cc5d752b5813a4ad2ba4cbdf01aa283a492d449131523c647880cf01a6277a478c92501aa23c292ac50d0829405e92a9016a0375d2480d83e71ef95d261f783e31ef548961969224ae8f48ec9e8470f8cee1c3ab83c0450705576e01f86770cf2576ab4bc3e32ad618643fd9339079d576e19d9706aad70f8cb4b5365838623ba8ebc1c315c941968eb843e9fe719d41628d2e9e4f0cec1c04f1d9e3a428c85f81f31e853c7678e81fb03ea3c5278ed08b04023c7a789c90301a628e2781d5bf2bb52a8616f892e938b41947818f0c923355ac0e8490f83ea07ec78d48119232243a265c4531022132a48cc919031206044e24919954205fc4e7490f9232243c0c188ee9dcf4d947738eef03ee3fda787c0c102293b9e7f981f91dcd3b5e7938f1d1dae3c3c7938f1d1dae3c4aba2cb9305b62f8278ecf2703fe08040fa8f1c9e1f07e47875743831255daba0c3a5073a3d3ab9fc01b00460e028a0c62522815cf60c191c69d9f1174767573b89e639a2b9cc0d52de55cde22980d108f55cd6899919f225d5cce06791aaae63141c3c54ff383f6080c7f9572f85da36c28a8c63322a1526e09287a8a6ff13c4a4d5119a0e203fc81550898bc60e9c88c4fd582fe033c7ea4ed783f6080c10090889dab499cb3b4ed39daa4dfc76982131dad4dfe10a82171e253cae332937e9e23048c0c74ed59daa3c4410d8f2a9d6f18bc75b572d8046008413e572b8c5e16729e1c50906e64f0c76557298c4a13dc41f55878c46561a996d32d26453906010846b022a3902b93cbd909e2280292ec5f124b95bae51f84ed14a9567e35c95078be65baa3c5c6b50f1553dea7b84f109d62f8a65fd5072b3e32faa14c63106f250a2b92c07f04915c8e2b581cb1d9534a62928d288197032c140572185be1f0caff571f86ae4c8ab8ccd452e323b0ab8ec707108d5c6e49a80d511e55c661d28eb0ae2f047cb8157158c524dbaa80c0a1013e3992078c0ab01e1276652f81c313b135e60228d79070153aea8094eb16855c4e33b86750c0d5c4633b86750c1d5c3e0c89676ae1b0ff422556ed8c565bb2b85c1a103c55c260c8805c8fa7486c3e9570788020e0ab82c40b1c7d5c0e04d967707ca38dab2ac0a12ca920be311882e9d1b1a04746570181a626eab7fc3950cee19d42f256fd8d320adab7dc209059d56deadb9461072a183ab7cc1c32a115bde1299350aae71a1cab956f5a17e40bc14490f2a92f0b6c89782f9040e525ab79c4f52355374e33c82d51ba55bc60639388addf47ec72052978c6e4a5ab76c1c526dd356600d8d58add7070c9b755ef8c62474a858c6310b3d423eaf780248e370b9434085ed234e1c6c9724f27a11e3c9c78c508fa11e07dc0f99098a11f423c0fe90b0add31b0c35f824326310c263578308adcf012404f863c90e30bdc43856e5834e38e2b71c6790d6e13f436c56e184a24692837c32f079e41bc1ad56df807a0202b69d6050676024a92ed25d25593e3617282c89807300cb698f8cadbb18bc2d240b9816a02e426d56db8a161232601c12b1f192da660182e516d1501e2189406a6fb00bc19783e726fa5b6604a805aadaf1bd417786eaadab13d441f4f8d9f3204847c656d3824e40fa2f2c5e52da62bfa2f2d6d50bca2baa584c1c3037e2c222f2c5e515e55b562f685f319ed5b4e67e85e91a0d5b462fa8cfcad7700b4b5d56cf805a0162b29c1f72ca55b36014806cad9713a452456c9ab92037ab63d1691c715b160588110ad870b4c0ab56c1897a4d52968d01d074a40620c6c15f01fe0632135d2d104d55afe34e860ead7b16ec33956bb83fa015ab5cd21506695ade01480589f8f0064b5b4ef39f8e3bcc7745695808a00941b496949f1701940318f8a8f133dc47b587891edd5ade010837eab9b008c01095ccad6b109c10d92cead67019410991e4ad63048c019806ead5f18c42ce56ad949e240c0c48a08ad57159c2fe859ead53003c00a886ead4f080477356a5ad4a2fdc4ac818114215a96b528a5702fe2692b52c1890306242ab51c3c117c95a863138640ad3f012c0268290ad3b13ec29084daad3746648e3569989fa4fe29b7d29f0c9a4dbab4bc421087d5a5602281d6ad2713c4979569181a212022b6c56d072e177240cc66d2682137a28cc5190222488440c568f89d620fa098c4f102620b6c3b1968da5520b2ab45c0452c155a261fe844cad0f1494ae756858b6616ac882568395f25a063128abaa0831a1482091b6a79b052c9e6567f8c6609da989c049262559f68e681eeacf7171c6de567982da4f3ab3bc42906660e222a7c0ad02ba0442187c0bb0a9d0c0e18783030db159d60b680f4ace70ff403f801d07ad3f1e08080ff1f8d4fb627e93eca997532c298567185b2532ab37c09f00b5373e0e18dceacdb0db431892f8acd71c9402c566989da) (q (ReplayFast.packedGroup 6 0x17147b6816d0096594cbb4886ea5b317147b68287017e000428782b51ece030c00f93bb03dd17162e28f7100023de496c8f830b6602fc7b280a9049a09447b78f7505125e94b3a52d98b8a094c7b845c58b8a3b42724c5b32d420e422e2d789017e3d940b680011ef207dc1c885b30b5a3e0c7c085c500ca331612c8f6e8b8b02fc7b2816d1ee602a4907923101fe0a1c1448f691eea0c1c96c43919c925aa41c842b5998a0ad47b680bf1eca05940008f790b6610c4bb78f712f12171476882892cd63dd2bb7c0011ef20ad47b685b3017e3d9412697771edd171600085c51ef10ad612d82b4aca75e24949c24f1ee10ad615a8f748b8b10c405f8f6500c605940549230856b09542e24001817e3d94bd380bf1eca0ad49498f6d05123dd476896530002169cb35c25104ae3dc47b7978903ee4eca949ced12ca6000415a80bf1eca012c2e3824f04aa3e047b88f6f04b65e241018f7502d64a4c16d87a304e1594e15a80bf1eca47147c1825d1eda0a249a3c25f1ee949b68e28f82a3bf3dd4699c2571edd30b605f8c2d1ec90006010839900025dba616c2511eea093c1448f6c8003278cbcb80bf1eca05b42128ed100420e641cd80bf1eca02a461692b7241e45c4000966a985b0ad414380bf1eca03fc7b98f69185a3db41448d331ee930b600f81ee856b3b4415a8f71185a3df4010926d08d20e6405f8f65015212547bf816d01ea45c48ef80ff2f21477ebc485a7017e3d946a78d4d2ca63db42ea85d301823e0c7b3843323bd0ad6010926d07320ad41299774985b278cbcb802124da0e642d38469017e3d940548d4f1a9a05b4212923100c630b47b38f6d01821752936d34722e21c9476897a91eda093c7b883b3077649b47bb57a99da24d1c8b887250e9e47d41cd97ab2f523dc404582b4af530e6cbd481fb2f5b0eec7c057a9af52016abd5c1f72f3e5ea600281e0a68f02fc7b293472f4f05b44f15347817e3d9405480f4856b02fc7b2804b015200841278251049a3db47ba8f6f02d6019415a926f2f2e3df41db83990b4e4d1cbd2d20927f55d561278f6cad7b094c7c1535f8152007c918828703dd49b670f8f80817f02ec7b380bf198b3e0c12f82590b8a3dd22e8c317254d02fe05d8f67017e3dc41288f75049a17161638f6e817f02fc05e801f1a9e35346628f6d0b8a3de42ea80f703dd17166628f6d2f123b4400f80bd017e17147b980bb1ece02f405f801f053e17440f745c59a9e35341018f811ee60a7c0f785c52d793316b50978909323dfc2199755009a02ec7b3806324de499c96e91f5093a3de42d9935f27b91d061ef83d909fe136a2eac5cd0baa19ca2e8cd4d1a9e17447c184310b4e018c34b86730b763e041d3975724d917462e585d08a7709e466294fe800703fc0af80a9000614ecbb58740af47109c93757a19eea05bc7bf8f7502d63d940b38f67017605847b483170336147c08e579f83ee59babcec785244e1f9438f838b000e0172935c39d24d55e6e8fa93faaf3312547bc579781423b42bcac39d1b215e4e2178f79086610ac7c18f7b06824f9abc8d3111ed15e3e24e8f64af1b0fe4225578b876e47babc3c3af2f0d5e2604f8ed0ad77027cb5d5787884a4c4abc2c50309195e0e24e8f78aef70f0c988486f84aa3dba3e2c25704b609447b78f6d1ee201940d2977b013e1f14437578181424c4abbfc421065e0f3abbec39b075a0e6419c8f76aef716ac12f8f8283cf3e0c21380a70b4e12747b2804b02d600447b682551ede4a4c40e86450dbe278a008c16b00960a24616926f2462491400881e6985b002c0068c2ca773096c9dc8f6caef301940d296a110dd5dde12782511eda3dd40d2828910ef079c9048876aeeb3e0c2138431086610b47be8f791efe3dec1ca91810a3e113a919c241042607f453c476f85ee209c3b78287053e0b1c7b28f6701fe48cc95a80a92ed50aa60af81611eca0aa47ba5773842609b20f1c1a303e6078abb8c0f91ec95dbe1db8f7caedb0e9429e8f7caed7047c08a576980ca49ba91ac33d24695d9e6a78d4d2d76015c7b58027034e00bc012833d1eed5d960b597639ee60a7c7b257618142016abafc0a708851d6e109875a90874ee47b681a7014e210c933881d0862013cbae85a704aa3dbc12d92931eea05ac7b281ef053e3dcabaec3a508620e3abadc2991ee54ece03293b2ad4307dc76853b99da24e6e05381f7074a501a948c3f92a6136261fc8f76908b135c8c047c58b5607e493e8785108a362430c87c51ef536266c491c5886210cc6f6cf7913c712547bf47c58f8a16ac0fc82571ede49f4913871f291a0fe47bb8e1f1da11f167be800f1ef246044f187c51ee9278e0b781671efe135c7b347c59efa003c7bc87c51ece05940b488399eca12947bf47c589ae3dfc0b68f6513a23dca2fdc0bb273517e621185f910861f9c93387f90716564c19583e107b117e605384230c8a1b6c2fc838b24ce1ff4ac9844307c214a41ec89e300423d9c0b381651eea3d9415480f88bf30cac1ef84d71ece059c12d8f74801f5d6c00785f92771003e00785f984063b42007d75b0b520e8c0538423009e09b4007838b0fc6499c41c881d0ffa17e42fd8ded0c8a5a84ac9844309de535c43388790f8a462c93782e30a264712007c0a72eb609b42d483a30846013c007838f0fc6) (ReplayFast.packedGroup 6 0x1e7c7bd87232522387c7bb41e983c6000c7c08ed1040600040d381e92d163ddc1d68aae83d3069c0f18ed1040609547b7825d1f0600047bd861905c6387c7bb8045004a0ce47bc83a71559000e12a8f6f04ba3e0c0f18d4f1a9a000c7bc85c7073247bc1a28f7b0c3207a49fe9567035e3dca0f4cf6f04c63b447b5824103fa191a001c00303d24a447bd41e984aa3dbc12e8f830c32000c12d8f7503c65e241318ed10f0207a47b587890dfe0bdc3a68f688f033b440fe8f6b03d3069c91b40039da23ddc1d081e904aa3dbc0f1826300064ff49198f6a80073b4412a8f6f04b63dd40018f691ee61ac42a893c108910feebb2931283d309747c1843104aa3dbc032825b1eea078cbc48ed10b4e16ec0f487811ef64ad47bb802f065a0e841fd8e328f033e0c7b7806504c63b4430c833307f62ab41d08f77246e3dac120864784262a121fdc5a708625e2476880490002353c6a681fd1ed63dcc91b8f7707420e2c933849f24de05ac7b241d3af123b446f68027000e00bc01688491eee3dac3f18599034e1e8c96f81d285533b4438f921b2eb9078e7b8975503c63df47b882a9084e5af2154cf711a620aa47b781e31efa5e5c768804907f60194937924527f60a1c00082510ba33dd4144c2892ee10fee7b9927b1ee1078e7b885d11f022bf41278f6d07f609347b781a50772113c42581df1f06395469882772cfe09441088f7503c61df43c092811036581c1638f7b1ece3e0c8c08845097a14747bf41e384ee3b446a781e327f63dac14382331ee61bdc15e43fb8ba23e0457e83b903be3e0c1268f6f109639541f08d3104a241bc7ba83fb08123dec7bb842d0c320cbc1e787eb0fde491440e93fb05ca191a57ecd310ba23e047bc923f03be3e0c57e83c30896212c94983e108623b441268f6f20de0fec2048f7b1eee18641d083cf267e0e2a949c333065a3dec95a8f76a517112c425844f16c718cc8ba4afdaeaa17447c0923f1ef23b449458f7b256a3ddc1d08f790ba23e0491f928b1ef64ad47bb832d03be3e0c2188d311da201241c58b6324ce09449498f751ed2093404e8afca56b0efcbc652938ba248fc7c08ed11a9e35340f982771ed608dc11985432a294a2e7bc85d1247e077c7c184311a623b441999293013a3da43a6838b0fba4a0413b824d04223dbc0d2960696c710c45b181a525154a4e03385d1247e077c7c18f7908623b44024825104ee3dcc12682112f423dbc96e87918c3206943c8528b849a3dba944c2872eae3d9293dc2512f4148fe7bc8f7d08463b441d297971a6201241268f6f1ee60944bd097592ed141be6a78d4d06223dca6f6c3a52ec136966d297609a67186421a842d005e0eac80d906f0ae61822698c24f1eda169c2e88f8104a63e0c12685b31ede3de46de8f771a6218241cc91ef06563dec6998f7d1caa212c317841c9a6710b4768979707565a5a698c5d12f5921beb87805a8ba35d542e885ab2d79174643782531f06178c698824f1eda176c1268f6f0ba20944032927d1eea491424a91c524f63dfa698d75504a63e0c768824d1ede174493e92270e3e34c47bc8431185934c6768977d1da2016c0178f7706720ecc1cc4c2d874e21aa437ced103f65d523b7c02506720d047bb8f7b075255aa154c24d1ee10a86211839d1a6103b6bcb825b04aa09747ba8f6f1f0605ac03297a280074a4c032886f05520274024800104c6000c10181fd1ee63e047b5829f0ede069c7b280ed1a6601641508f77008a30b2699c001004e00bc7bb8c2dac1659ec7bd84291ef103b617b80ec85430e6c1d097931bd903b600087250eea0b1c95a976b1ecd000e43782a9050e3dc4bc480012eb63dd417b8f73053e0a8414a8f652ece000c076486f81fe5d8a37fc02d2f12016c38f86ff10dd2bf67b781612ed121be91494071ede09547b6449f81f2124c24f95ea83bf21bc1298f711f022bf47b9977b1ed25e241e186b1089e183429e85a70b7e3dfc7bc81df02c60e4257ec25d2d423db2437c25d1ed9216e19c974e9097112c282844e8ba33b4404e8f692f123dc4bcb8f7d0ba23dca2e2c11d1ecd0b8e12a8f6f0e4e1e8c38f87e70092093c12e825b1ee23e0c7ba9789040610b4723827105c648fa15ac1632511077e2178f7907725e4a05fc25d04be3db44258f74800300840008f79056a3d9c05f842f08523dfc7bd84d707bd02fe4378f6d00023de405f8f6503be216c2e28f830b6600447ba825104ae3dc47b796a1277249f47be87850fca4a2cba98f7b22aa3dda42dc86f1eda00047bc80bf1eca02a404497891ee230b4129824d01ea3e0c7b7874f0b665e6a2e2c86f1eda02fc7b280a904be09647ba8f6f02d60a2457e41df90de3db42e28f7f056a3d9c05f8f650152135c7bd806710b634cc7c1825f1eea05ac0ef4d3390b60ad47b385c51efe135c7bd84bd10de3db40008f79017e3d942d9801107a63dd430c8d3290b717147bf80bf1eca02a404497891ee230b4129824d01ea3e0c7b787492672216a437ced125b2169c05f8f650096093c7b8978904aa3dbc032825b1eea05ac9379267056a3d9c06180c100023de46a78d4d071e1a5c1d3886e90b70ad47b380011ef212f426b885b1ef54b661278f712f1202fc7b2825b1eea05ac12a8f6f00ca4d7a437c6730b763e022e2c0a9017e3d9496c96752476))) (q (ReplayFast.packedGroup 6 0x22c02c4d3180b61c7c9138b3d1a330b6c1728bc690df0e844374cc58856492a64ac1570076055261ec041007a0562616c04903ee47425f2c59d0ad254d25b1c1812bc52bf68fd92ae822f02d408b4ae9807601fa556d5e5177d179ea948c66817f02fc2f38aa18be22ba22f3c5e719f9278e32a865f16c5161e0e185870509250e912843124e5243e74c85a091c3070c94f487190e2432485481f31ec521c64878f2904024242435d08d03f63c5a425c3571b9d0dd61ba93da908b159c2ff955290870b540aa4587a5d6161a3f5c7eb2b5520e687990d1058e416a40dc33b07bd1fae6658cc08fcf008400e80de8f8b034c0678a3c8f37034c0678a328f130eec2e391ee83c7078c7d78fa304263eaa3c2c0cf14dd1e0636386d50641155622285548efb40b480580fd1e7d1dbe633862919911d364de89b1169226d239fca692c86342a37fc6fb05a63af2323c25f0211190e31181c52df60824a028127050517e627a80d52981174631885a28b8b45aca8843fb8146478a1e8c73f02210ee61048f8c87235bac27a84f1193d0e36a9e8c95193d0b9e31995d485c719bc33082ae855310940b788268513038c7e44271814649ba136c94305ca2a820f4c12b10e1079e169832483c7078c86682172131078e10d82152129077e364961a83a70ff4a0440ed89fe107a05fcc3d24ae3132008c03f2c15003e2009298801b0eec9f3400389660b12000c001001e03b47bc400180223df405f81e300063db476881f72f1200040ef8f6f03a63ddc01783ab01d64c4c38f800d244e078414382570ba1074e0ef8f6f00223df405f800f1ef2078c768978900920ce40e9926f04ae3dd412c8f8303ce003c7bc80031eda36f447085ab1f01074e0ef8f6f00223df40078f7903c6074c1cc82571eea09640f341df80223df405f800f1ef2078c0018f6d1da207dcbc4804900ca4ecc93785a70e4603ac7bb83390732074e76881e300063db40fb80111efa1c8c0758f77001e0ecc7bc40eb805e0eacbb04011817e003c7bc81e300063db476881f72f12012400881df04b23dbc03280eb24de4ecc39185a71c3e456c7bb40eb8022003c7bc825f03d100460078f791da2078c0018f6d03ee5e2413681e904ae3dbc13885a722b63ddc01780110fd61c8c922805701d62cf2008c1d3001e3de413885a707320cac0088f7b1f0609b40f482571ede186405f8eb5079d09c60088f7b1f06003c7bc81d304da07a412b8f6f0c32000c7b680bf03c63b440fb800124fa1df499c844b07c20f4425e810d0b8909b60088f7b00ce02fc0f180031eda3b440fb978904e24ecc13691de84e3078c0018f6d2f1200447bd80671da2012405f8f831c8e1e6c0078f7903ee169c8ad8f77005e12748e88f6501fe09c2136c0bf03c6000c7b68ed103ee5e240008337050e0a220f4cf7502d605bc41c41d3801e0edc7bc4011801e3de4bc585a70006003c7bc81e31f06074c7ba80bf1eda5e24008978e83a7003c7bc80bf1da2078c0018f6d03ee5e2412b87c51ede3e041dc91ef0b4e5de4076c49d092a3d940b68f7e817f03b47b2800f1ef2078c76891c51f06074c7bf84251efa0edc05f979083a7003cbcc40edaf06003e0e9800105520a1cbb8826d0552003c7ba8ed103c6000c7b681f701da3df40f4978910d605b40af8f7f1ed23dccbb6939081d70a1c00080eb2ee10aa60768f7d1da2078cbc480031eda07dc0f48c2d03be3e0c43583a11eee3e0493292b51ef507a62d981e884db09b40e9c429085e3dec0e98f7e84db03b47be81e300063db476881f72f120e4472481e98b5a077c7c141d381da3df476881d307360e84bb68d890891074e0768f7d03c6000c7b68ed103ee5e24a038f8303be09642d68f6f24fa1e1491387e50e3e0e34003979e81db078c0018f6d1da24e6c7c18cc500063db476881e327363e0c9a380031eda069403284231da20e940f181f72f1201246aa84231da20e940f180031eda07dc00781e10f0a489c38f979f000e372a007c16b2511000e0f197891da2012412e825504b63e0c7b78f7500ca000c7be842703a63de41d2800f03d23e047b581a7108603b42d386450c821b7c30c8f7f1ef648dc2fc926b1eed03b60f1825d1f06000c7be81d31ef2003c7c080ed17ca3dca0e9c0ed00063df412a8f6f04ba3e0c76881d32cf6171c7bb91ef1a663dea0e9c0ed03c6000c7be8ed11f02080c1d78aae81db09747c181e300063df421382551ede019412d8f752f123b441cd81e91ed6069c07681d31ef20eec7c089e31da20124000816f2f0e209c01387f90edd074e1cd84272f123b440e985a727fa0fec0d38ed10002009c01780251eee0d8c0ea41d3801e3e0415481d281db3b440f182031f020eec7bc87811eee3b440f18f7304063e04bc4825d1f0609547b7839b03d23dac0018f7d084e0124196826d27fa0a7c7b293e101d909b676880490002353c6a685a70b76212424f926701da3d92001c1e31da2000c136820307863e02136c25d1f0609547b7825b1eea09b4bc482e305ce1e6c736827184e23da417a92a685cf0194bc48ed100921f9c41382e70c850b8e12e926c84db3b44bc4839b0c323dec9488f77005e016c39387a3041209b20f4c02d03fa016c39387a32ee5000e12a8f6f04ba3e0c0f197891da2000c7c0820303d23dac68c97730c32) (q (ReplayFast.packedGroup 6 0x2e436b82d50952067429784ad280a2ecc245891292eb2f446458c71145a0604b904913858a3f244b8897b12f24ebc489496f817212ac115c4ad0c1d04c65178bd318e6502464640b98a5e02e41b986d705aa12b45d9836908ca1b4436184a9280a122c0988497045619cc78783d9255d08ae28783730ace08ac4ba897b12f225cc4a3c63927ad08ae16882d5033a0b147e441318dae3a4c16a940501720dcc2328b630dae3a3c08382d105aa12a40ce80b9091650141b98bb3095a14bc34d82f3057e3f244a3893312f623e44bc896f28ea3f7409581308173119416a86d7091a08ac3308497017108ae36b84ab05aa12b4232848d095250141158bf105aa1b4436194292d912fc62b3860c84570b543f382d1033a1b5c36886c30d961b542d2859d1ace08cc1158a9f0cc2159c162931f176e0e6429282f327fa3c0c40890731f3241b483590751e0e41c4833803507420264698452f88ca0b5436b86d507c214bca0995692c6a2fc42468e2787b22bf25f8c52f28260de436a95692c6a1b5c16a84ad07c22ecc1688e27091612a4a02819d17e2563a713c48b06f21b54b1a86d705aa12b45d982d1280a389c5f8c2c52b55267e9128bf114a205fc4cf55ab8d36430c5db4e2782e20b54168821105e60afc7e4826d21e640ac8028f3727a200ac04e874922e24a543928e2700b23ec41d7970521dd55a636b82d50a5e504c25683e11766119416886d12ad212a4246961f280a0de42c6819d2c260afcac78fc92b25566e16f8bf2ab2726844aa8183120d563e17982bf20e23f2413655698dae0b541f08afd0fce0f629ffccf127fe29ba05cd4290172037aa8ac8f713fa062450b541385aa1894a8a84b32825554e5388a53120e0b7c3e29578a827311ca098caeaa7b06e46dd5413a82629a2a99c1212bfd5456a8a862505aa54a665794c714d154561f0963ea9ff0b7c8b15491894e0eec1d9859ca90311949fc8f0f28f9514608a90228a5f14bc31486b905aa5144a3fca5b194a529c67e54518c5214bc16a84b314b63294a098c3ea8375a947ed541386a217e2a04c1832aed501624c8df51d1d4f9e9c78ca9298e297a5fed74d17f93b0652d8bf919fe329466f82df01aa55e44d44bc394b62fe467f8ca519be585c06a96650f7d14be16a82d10dae14ba411c1071d8114be31483e1095212ac2978bb314be310cb5289ad019e0a0467188232bcd2ece23285252d321a4c7498df516c75234253452f895a12ac254862914ba19f45d9852f0a1e3a3c0838ead10ae217c3c788252c2e18a435c8bc3140e2d8c4a74bb3949a590c4cd4a5d94ba26ac0678bb28a5f18a435c91631d5a217c412852f05be2f0a5d9cbfb19c226ac5d99578a4fb520452d520985960b24122920924f94f8e08a84dea7c3030408d53c185ca46da788c15d1e214236314908ca777139cb9b45b58d0616d29dcc18923bd132e27384caa7670e8cba04ecf8cf23b3a720c3d51c8108863138220a75f17ccb7c539b80ca5b9a9c8c0972d614e3621395929d1313d4744528783ee4a1a9c2c42927194e061db844aa6e70f8cbbf49e38a0a278a9afc4232f294d1e29487eaa37708b48dd521f8a12566a382d21f0e094cfe04a96b6a65f00a4b6c456d8d2e15b22a7c1210a9d3a4e27e8e92a5bf050c5744117826e045a7c5c0611f154b7635a865f0cce192c2ee86b72302097c04952d984a25812967d4130c1d4ad61ce93e2a56309ecaf9529385a258f2414c62310514a2621392ce870b13d41c2480f8d86203a93dc2ef2ad149b635b932ea4d7139c958526584f253fa1a1c3390686123218cc319279d495e1d88448a37b01048de4f11812e3c42925c2152d9948fe01f833b08020dfa91bc099275d0c06180830d0db148ce9c29100a4531414317844506d61052912d225030206245055225a8fe254a8efd5ff130a3ab28e2c5730c0d469e34391a6a30b1a2ca28825d26b945ae3009300a293159c9ae825d0bad44660c49380a19b07ac0db50c98a0a1e2a84cc6331ba521f6063887ca12b159c7655091ac4e092a846c4f3230941fe33b9372a0df035427a812ea0834cd41a5949110ae58a442a503399b2042c53850319a0e18e46854fafa2323cda7d5d07f206203fc7a24fa389fe18bc1ea8367083916d62b086390b693e0e5f080d51421373e2458dce8e0301943804dbf808636fa7c0d72d1b990396021848b230e03927bfd067205203fc78f4f7d8b2e18227bdc6810d413de616c86ee9eef070c97143d18592585c1e892289eeb108c21f4f73838a4b527b7c04b0092040a295c2df278a3ab48b188610a563dba7b8c2df1eda458a7b7c7cf2bfd3dae820887910fe47043c787cf1ed60a027b6c50f0a563a3c08397208f671a14170883f0d761c748d587b30f921f0428891491ed757fc6a196169ed34b6c7564f6789da39a27b2c4ed18ed250e02789429e97041cb7d4f29ab1e30941a98c589d7f3afc1654f1789de14ba789c0dd091654ca768c4231c053af60af818e9d6b033c0698a009cdb188cadc4e498cee50acb094e4786d65b7271bc6f52b760c82719cf4d07ca3d2a70fcf852065373e021946f0701372e04d80291c6e4c926c4c069042a3e226aac01f0046548c75b83809a9f3c4c4c1c0d5019e260a6a6c4f52835105e20f84ff07be105a69bcd370dd534ce3ee87210712) (ReplayFast.packedGroup 6 0x1b0c36886d705aa390436586d51ace0f0c20b486585a20b5405c808b03161e2428f86d70daa2d944fe92af07f221942ce94050cde2dbe34d8b67858a2eda4fec69b058a27f25b2c2d105aa02e4045818b0f12147c20e8865143b1b5c36886c30d961b541b58e471ace107a504d45d10c927f66fa8f0f176d24e653793ff1816344449c8cb490cb21947604947943e27f450e951523bd026604c821c92730354abb491385aa51fa20ec41d0f12147c16a808b031602e41688ec10c46311c4748caf06aa188c35c9443127110763c4851f0172107425d484d9422282c4a38a088f6b28c4a638c5c883b1b5c16a94050f12147c05c852f08ca0b4436a80e3033a107401085691c824f8c3da91da883b0b5405c80e30f12147c36b94050116062c34d852f08ca0b4436886c30d961b5448990c32c263a647e88bb7018a1ac408384d716ca359c2ca841d10992d9636a85a52c660d2c16a82d10daa192c5b38435279608bc5b28caf0bf229a25b2c19d16de038c5b28b870f8a05fc7f486111fad2d9e5b38907170f17e44c34b678f8a06740718b6716df554c5064b6796ca05fc7ea91f91fce3b8c1008ae296cb17e45ee49138dae0b54a02808b0d36119400c81cd27c6244c3378bb707b21ac41bb96dc92270b443c4851f05aa067405c80e30dae5014045852f0daa39242cf87b58d623f244bb478981161a6c23286d705aa1b0c36a8e8f09b237d48b3834112261e24259931f1fa22d94b55478992261ed423286d709b2022c16a8e8f1bea459c1a0869b16c61e2415b866f1c9252325b1c4650dae136416a8e8f1bea459c1a086c30daa2d8c7e8936b16cb07348614b6388ca1b5c26c82d51d1e37d48b383410d360b4436a839929220b1415849759ca2585a489c08b05aa1b5c0c580b905a2244a49ccac90bf2274a489ce8f020e244c2588bc30c4616045b18af9038636ea497c6b912ee1f1462c94951911244e35c947f10cb188ca948d0a8f6b022c23282d50dae3a3c6fa9167020e136434d80b905a21b4436182d904a2096c7878115056649b400f80190f6a244c4328bb9058a12c40ea8ed710220b2c3de878f232e1f2414082fb1d69244e1ca8346909b25d44bb47b58da21b5c74782d51e1e49b46fa869b05a2096c159846509b2459c1a0856700060e620c5c69b0d96149417886ea81171b2c4b780b90d720b54168892f01160b6c16f89fb2e8a0354a4a8aad0962038c0ce96a505763f6a045c21105a20b5429780b9125e0bcc36b9405097a1b2c5b28171031614a48118de90a3e12c42ab8107057e038c1658913205643c480287bd124a057c18c935b10b2022c7d88ead0f6a0ff45c3418b96ca0b4416a96a516ca24bc16a8465097a1b5c49c81830312062c0bd884d0596041c26d850f16d623ca426c21105aa24bc47987b58f1e1f243de87b5232e09fcb01918905020be49e781f1109924e625e893916d6143c0b18e8f020e598c3de87c1232e1ed443f82812c06519407d8433063124e64f9817f12712d9616a80b9125e1ae423284bd0dae0bec3e487cd23821e3c41282810596041c81184db0a1e14c45b280d514ae2dac4f94b6599422dac5c54b618d0a0b9436b91630d46143c42b8e8f0f1e5982497c2d105aa02e435c84650dae24bc63989e9294e2d82497c2d105aa02e435c8c8d16de27a45b0892f096203545b2818116ce143c9b4853096cf12cc34682d10dae0b54a0286cb263e2d9c2fe95a4991b0b446808d310962303caf28c8c9a631b5c6808e8f020e0b5405c82d105e650140ce8d3117c22844a2496a51b8b59148374d3185aa0b44172868524721f0443f86e30c6e038c15d89131a624032680c2d50172038c16882f30dae501428f819d057634041728913200a34c64a48d0f81aa23d2680c19d17c25124a0d4c8d85a202e416a97490dae3a3c083975098e71a0435192ed10ae21547c1878f226e0b9491c8823236d307635c8755104a04141d7853696d70b6c7b58dc496cf2d9c3118b6a97e33b1c91c4b639a1a188c67f4a5d975a188c5da484da4c61d3a05cc4ad017116065fc8623180902e616a86d70956119436886cb109a02e42929699290237d492891668263175415940b985a221345f886d705aa04c42558e410d3602e423284a9280a2edc8618375018e2d8c52e858097e30b441624bb99352188c4da4a5d8c464f2452e8bf9277233fa5b1cb630c46259c4db89b90be24b2a5b1c9ab2a5e26b252eca5d1a01213616882bd05a21b2c4b782f301720b5436b884d16c612a4a02819d1f5d2d8e5fe862316c62ee497680cf14da4ebc4e9484d826214bc05c884c96c75794687484d8dae0b4416a86cb12de2d8c179826d0e7e214c84e8bf120e22134906902a97e306746f39022909b3cdc16a8211013a2fc438f872123c24a54426884701523ec403c80de97e35aec96990d7049e42ca39fc46f08ca4f6c25494050802067439f4b6385e611bc23296ef09b2137c6f493db092a37d40ce8fc904da1cfc8769071205643ac79b840b0852027470190ee92df14943498d3692274014838874581f640aa39fc2f304da4014838902b1f6202ac3a245819a16343433e873e826312ac4b784ad017214bc23282d505a21b5c5d984a9033a244c24680c702622d8ca9796a5183a17c48408581288d2d8e4b88bcf18fa4ee4635491385a2)))) (q (q (ReplayFast.packedGroup 6 0x28c4536861b018e12348bc834b14be17c49cb461b850250ec97695790f561eb43d7864d05ba20ec41288610c3614d489a92888f4f0b6c68a43d38a1e08bc41a40c58dae119414484db03b60b4416a808b07a603143d3478996d627e2062c7890dae076c16a808b0da21b0c23284db0a1e4abc25e9405109a53a472080c514aa268c0c5c0cf0315031616f83c709e224245358b6b2af22d244fc80c714ca0dd4932940b21860312426c84d14aa5ccc4d1484d907e2084979964129d91e9e2878bf5141e13c441f88212396255a3c4c2d105aa076c117893887a70b4416a808b0daa0f4c3d387891002465c40394210bc62f7450680d509020a0c1a581b90afe16945fc47a78f4e0f4c36b846505124abc16882d5045e022ca9780c7091a501419d887b278a539c1ba884c90f719f404592fc909b1b5c23284db0a1e1b445b089e92186584c42680c527d11e9e16883d317e51d36162903e87a71b5c232828909b6143ca7f428987a61d34144850f01160b5408391fb278a19f40ed82d105aa08bc36b887b09e21e9cb21894c90f721ec50287a7a71e1e9cb0b487b8cfa11942778f7113fe1e24255848d22f2251c1a58a070be252b450543d38e9a1b44361846505aa0a2478786730ab2135c8fd82d1045e022c36b887b29c20f4c52b84ed148212ac2469179143e0d2c52f85f127290f4ea708465097a13c427a8ca1095612348bc8495033a5a944d28c3b0696338c06793350be24cb47f083d31fc521ee16a82890a1e0b44117808b2d4a4bcc4d2973314ad21962bf93e68e9b0b54144850f03b60b44117808b0e9a20d65398cf513b2303a3a6c2d5020e076c168808b106a2fd450784f10e9920d616f82cb2e421ef43e091970d760a0409694ed14a90f46ba4828085130b5408381db05a208bc04583d109560a241c8874d0f0b29ccb9c8cb885130b546fa83d109560b440ce810703b608bc04587852d4a0b140718289124a3f6a3c2d3c512ea1e223a6c86725521d34b0b8a0e8e9b219c95491ab019e585c4ab473f8f0a26ea371c4ef09ee294a1e8c6d705aa37d498f83d108ca129c0ed82d10dc60b1409846e385aa3c3a038c09700e104c636886c302611a0e7b687b28b6b13c42da86810d46215c3c792392cc628422dac9fb12ea27a2297c52f155a0b2a297d2392cc6303a20bc4f11b510f4623286d709b20b546fa84a7291a1b44361846505aa3c3c33981151bea129c20b83bb07a1105e16882d5033a076c15f84650dae136411783e123f637d425d8fc90e7d0f461ca83b7143a465211cc2df05b627ea117c6cb12dd076e365868d0962076c2928d3683b70b4416a808b03b61b5425684b3097a08e4b9c94a30a5e08ba11cc2391442280451a8a13297223ea11cd4a125c6219c35d91ab0b6a44dc95487cf019a353c06994490d0623d416f871d0dc61164aff81630c720f420edc08b05aa0b4436a84ad0962076c11c97390b6a13b447f9423082d16d6b9c92e30d7646ac0dc87cf01a65124b5588f5266e57fc0e18810847308bc11c852f8d761f3c1c2c3851482280451a88fb05be46d21c2c0cf124a25244bf826d830657fa11cc23909e252ea11cc789148228d447d823903121ea40dc96ab1396070c51b422fa3561e241178a41146a5d0c47d422f89e225fc0c58ca083b70b5425682d1011612cc34686d7280a12c498f850f03b64abc1e3822e84730b7c3c4422f8e9a08bc11c80cf2e66062c3c4423d819e5bca11cc86501a646ac140878909da1e9416f8a4f14a2513489b9278845f5a941178a411eca295a117d7392d2632820edc22f09621a3436b82d50d965014168808b09664c7c28786b3095a119436886c3020e135c504894513fa01a411e823904da076c4a4838511e9076e0ed88112e4224820edc64b033a038c76b81db053214bcac98a388a5f24946a788e90c721b8443d887f106a1f3c2da82df08b207fc852426d85a20b54071826d0a5e1f140ce8a390312105a51ccfe71dc6080c7ec452f90221f1429749fd89ae1b544fe426d8daa09b44fec44f279509b616882d50f1201a411e826d2dba28041a58eb523b1251634682d10d9608bcad2492f9fce5964812426d8f121aec3b680cf026508be16882d509661a3423286d70da21b0c256940509621ac4071819d125e17f498f864b1f9209b411784d71e1e19cc2c6844f1c8508be287808b08ca0b5436b92af045e0f1c4a2426d85aa390472482618cde2eda117c2d105aa067436886c305e659f41368f9b045e08e4130492f85a20b54045892e928b240c4828b49121524be258819d095a038c35886d7280a12cc720868d08ca1b443618fc9125e143c74784a71e1e45ba497c4b30bc6251449789fd1d8125163c4894f128a2524736895294133c3c8cd811493fb27f4504958713a928264e98a5103860b7c91287a893fb27f4504818309e20b7c68a4a0995c23ddc0e182df293636ea4fec9d92b0e2b8a4ecc1832d2524be67f892f14da2764414492fae7224bc2568ca0925f13c47bb8b0090cb28ec5a48a388f135c9c27a84ed140914beabb91ab083b32dc2768cf2882f33cc5f98a53031705fcabb408b883a12cc04540b98cde09ecaac408b811602e429782d5125d022e16a86d7083a1e2428f808b03161a6c05c82d10daa2824432860706d6105c2d1866f280a2d9a20bc41d06d6) (q (ReplayFast.packedGroup 6 0x134e22985eb08f74e8c482443788ba1234b0f917906f223e48618fd11206536448243d385aa23dc2f8936528b10e161e8808b0422033c1e989a9018e0a341e884f101aa033c108808b07a610dc0c182d100660b540ce869d0dae1b4436186cb070a11ec2b382c509761174b0f8ecf28524f8481f810b2bf224da23dc4f1018e260c8bc89730872490c31289ae870b477c06385eb23921ee49a1885f10c2143c16c88250f9e579c23d9179126a523c1c2447b9266523c4bd44378dae1b0c4b1895d1262587c8bc845d091a256c1bc90c31fa22594a6c896687a725a427881830be21a94a2c8da92686215c42f8861037a070c31182dd0eca1e3c41287cf1cc614dc17e84370876345c8f182cf021622321e8c033134200cc16a80cf14a50e462b09572851b0b4416a828d067f28340678954851b1a0416d9133285a467442b885510c24f443c787b10f9e1d3c897828d05f21e8c051875b29610afe17d898525c90a2612a824f048108e6a248925019e2902117c10b01aa371210ed2772ab1062e08595650501061602285991a4905ce04a92be821f1e6c06a897c818b5124aad40338a52022c16a8211096212bc254803302e61b6c0c5821d0cfa1a8c0c2885710c223f447d8883110223dc11c878f100a1f3caad847901ae0b7c7b491df08b2043c1a680a30189087652594272ab628fa0c2c67d0d46215c8e0827f0cfa1a8c42b878f23820b7c140897523be53fc16480d30f3604340c28515097e068c44e84c5278a184c380418b82e600cc25884a901160b540c5821d284e03544ba810b12f9087610e952f1311087627a9495132e1edc08588032552585a0b9c033095212bc258808b05aa1b2c0b9821d09ea0354a4a822f0d26148c37582d90512265c3db810b1d7d0a2606a84f5292a022c0bf828918620a043d68755020a015456c428982fe035419f87b6845f26fca088cda843b087416c8db10c36262c64b828102fe5a6a10ec98703b705fc067938282e712c416a84a9011605cc6658a4082e714a40b98a4b11fa1fac0bec0d325d905ceaad942709ce04c6a4a80d3120d031616582c9021a068c6cb4033895212c404582d505a200cc0628a031402283c47a84e72991031625486cb018a531c5eb894917c2033c34985230dd6042c14082d9255504962878e86818b12a425886cb17d22f7ca138c0f0f6e1a4c29186eb0216200c16c968c80670b4416a8211018a00cc5f48bdf284e23244ab84e70216114c9dd87671d5e200c405817302fa20343b687af09a21334744828308560fa49d64033818a19f4b21894b11122524273810b08a6035423d8eaf1006202c89b880d0eda1ebc26884cd09a6471c74482830a2e0fa40198097043903165018a01141e1c6447a408b85aa0b4404581db045e031425481250262284450788f51d6a54ba098c4a9045e04c414484f512922f7c067952e851320048cb93c507a104c65f0823d12b1049606284a92046041c16a822f024a04c414480cf12ea2492144c23901a625d45204177886605dc0c2870882630b5411780c52046041c092808b03b612a425781310a3e54bc5208a1f25da0a0434087ab0f4a1ebc4fd88312552218453682cb0d4a4ab416c85e316c6297a11cc975121504c62549023020e04c48d584f512ea262a098c17f095246ac27a91df196d04b6140817f2ccd049616a81db0dae031425484af204637d428f82d1045e022c2328785024a1a6c8b3931f058a37d47878130824b038c17982bf2bca4014092898901aa2422092d0051bea40ac07e8f36818b0b4416a81db0116031434d839104720494295812504720b4416a808b03b6031434d83910cf62d8497e89e8824b08e416882d50116076c062869b07221a5c33d8bf30c3e0b7c734812d050255dc3d281252d1904b609681292e4108e616882d50116076c062869b05120e4434b867b045e08e452b8bf719d22e9c73482db095630ec2f591c3025a3a3211cc2d105aa08bc11c852f142108e616882d5097a022c0ed822f018a19ec34d839107a608e4297c0c50d360b4416a808b03b619ec97e839087a70f4c5088b7109e2494a1e9d37f13f6494c97685b5285a350c8ce4391845e0e445398cf5181e2efc27881830f4d0e461c88a5517ea2e94a4989a28723579436b8391141e13c48d580cf12ad0e4625e937f0f121a0c4fc4289818a1a6c34b867b03b60b4416a808b07a608bc14486d70a5e19341c88a0f0f6627e2326c64d09da57b2326ca011ee24f12297c22f0dae13c443392a90c9a1c742878e8f020e57b4297464dabda57921e9c0c50d36076c16a808b045e19ec34b828907a65ce452a861f949e27cc38d89ce87a7031434d81db05aa022c117867b0d2e0a2464f8c9b17161c6c56142898c9a1e141448f6714810a2627895ec818b076c16882d5045e022c23286d70512136c28780c507a61e1411786d50c3e193652b97391941187e30f84f1107e2084750964117c1187e5088a4109da3d9c41f92e31b52533c32788790372178c53392a326d6219230dc0cf12490f4e06286d708ca0a2426d850f255e076c16882d5045e022c10883d3092a12ac30d96a5033a0f1cb498bf7134a30ec0679643050219343d587ad0f5e470441d875510c21f24677861f020a1a9417d82c7074e410a30dd6a5078e119452b88a9115628444858a1f2972) (ReplayFast.packedGroup 6 0x8ba0bac0cf086d04b616a84ad018a241caae8a3c818b022c16a8a49095a022c649807108f6022c01982d5018a0b4406a81830d9612b4a69868d033a038c7ed84b3025a1ac47f3817502660b720bac9910bde245a096c0d50306257cb25957723820bec6194071811600cc16a84ad29a611ec1088cc1095a294c0858071297604b44bf40718216114c06a822f2c9605d43d287ad101a4aa43b588091c961334b0b8e8908fe10ac1f3803500e2146c40b872a88f711ec04582d117cd11ee064847b05a2302a23dc2d12af60b4416a847b10161ebca1f828088f7553468787b6824b06043b340c585a2032409280c518150f4e8e082fa818b0324045812519ae03140458033019204941e983e9086f5914b9e43e987d2330a1e9c0c5019e03244dd8125818a049401982d107a610dc06a957a886f2fccaad82810f5a1dac8e38181095a25221e9c125018a042c01983d307d25914a0b43e985021eb43b591c702fe26821e9c0c5019e0354256898687a30b6c8d9966284670b6cabc412581160b440928be68267060406782812aea53d2092c0c50066022c16a82d1033a04cc660817f019e1b2c259869709e2049416e81c3050a1eb43aa94f5185d049634b86cb0466049416ec2812aee470417d8ada846712cc36a8c2b2d56207c25681b90696506460f412580aa0492099c2d100660b5404580c5033a12cc36a898d122e257c0c18133131e17f4b5584ad0466038c0878a38826717d40e188291325031604582d5018a2922092c4ad01c61e6c77140c580660b5452982d5019203142598a6e818b0b540648a6f05aa1b5436582d1141a1a5c06284ad1479031623780c510422014aa684790f6e23dc1a58355103e4cda062c0c5100a553448340c589ca049428880c505f6241a092d119120d0326099812501924e242fb82d1154909b634091c282670324019808b05aa1b2c14087a5101a4aa4099826d05ba4b2c8e1864f0cf61fac275810b23560b2c16784cd09a20b6428786150dd633ba16ec6cb05aa022c0648125026609b401985f715c509b614091c10f921ebc43087ad104a1dac7569417235e4bb4b2082d90cf6143c37590328267032414087af10c20494019808b05aa04cca699135292a272a099c0c905021ebc430812500660b5409982dd0d4904ce22e80c905021ebc43091c1024a4a341cd808b05aa1b2c89a8ead25da1a948e4867b026609b453382fb120509b62f182d524fa0b5436886c30daa58d49b58567039a57e44e1413389ca2922092c0c90066022c16a82d10d960494099928d07a209b4255828123821f2450a89eb09ca0f4c8da88f687a71a6c14087ad104a0b6416f8a1f0dd6143ca8a853084db0a048e087c90f5a20943b586cb09e2060c8d7826d2e7a0b642558b7518661a6ca6543d181920494099808b00660b54a69949505021eb43b58a3d2e7a324a099c0c90066022c16a82d129ee52545e284ab17b90496064803301160b541688211024a53dc5e08be3140a230c255810b17b2114c140822f0f4a1eb440692a90ed6202472584cd059604cc23f842b02de025c70941258192022c09283d102161fac97643d1819200cc04582d5142e12aca6994951469049606482810f4a4aa4406803301160b5436582cb2cc6585c16c83d1024a285c4f98a5709561a6c37594d3146a143c92f43d18066022c660412581920a043d292a905960b64b0b82cf0f5a1dac40683d100661b2c27591ab026601a421b84ab07a60fa472584cf024a328221bcc3b0d261bac28784cf0c2a30da1e9c0c905021e9495482cb05b2585c406803301160b5436584ab07a6314c3da84530d2655221e9c6d70daa0dac5f28df10bc60f1ca9591c287a30324019808b05aa0b4436583d117da293461a8cbb09d6042c14087a5101a4aa416596632c2e0b645cf8ce30d361bac28784cd08a612ac64c43d187a2188c0198cea87a30324019808b05aa46aca6984ab142e13ac61440c985a20b54064833e851b17fc9b540c9851a033c06a83d101910afe16f82be87a312ac4c34385995e189462c428d85aa03242558a3d00660a3416a8a5285f720843e4818905f646d2146c0c9051a022c16a846f09da034c47e88f311de0f4c6a783d110ae1a942f185f3070a24021e8c46f0d3a4704402827f08f2070c1a583d087a7114c2f6847a87a31b5497c8912870b1b4436186d524ee4be42b395d885f759c429842dd8bee273a081c7c305f50326146808b05aa08441e8838507a60624064843714921394081927d2685040e081927d0d49040e16e818910ae217c43091c10f1e1d5441287cf04fe3a147b785370a62040c17e443787a603241e88189070a0a34063803301160b5410884370cfe1a8c494885710c247043c787cf04fe3a148da82dd09a6534c27284ef22f2288a269c1890cfe1a8c42f87551ede209429b85310207029c21291e3246207f4081443783120b5414680c70d3a00cc04586d70d8612ec22e848d2c3e45e41bc84d30ace10dc76790c313e1134e50c8a292972189453044378dae117424683792c3e0b541688033033a022c36886c30ace0b147678fc927c2126424e903f20f6131c83b88732bf24e9c4f543d385aa0e141e8828d018e022c36b86c311fa23cc47b84e507a6240421b88fb09a6353c2b388ef226a17dc42b9459100a06e423c834b0ba1))) (q (q (ReplayFast.packedGroup 6 0x129a539c67d09ca14448c74a6da37a123251fc69d147e12bc4264931a5ba24c251fc69d147e17cc4268ae309562b2c514891e947f1a7442684af147d062e275818a94cb13d42738a4494af09fc9098458947f28fc66f4a4f83d658b251fc69d109a26a451484ab194928d674e80db004928a627694c8943f0b7c89d4a1d8d3a51fa50cc2e71ba201147934a1788ce567250ac07506fd284e172963b0216375a4afc4e708a64b04140495985aa251e03d850d02ad21b620c8c4c88a30b9489b92a9236e143c22882ca8aeb1f3c4c84451820e4fb220cc84d083211442bb8b7b189e0b9450a93b110ae143c3c782cb020e4fb42ba4419909a1144285857708320b4c4ac895f189e0b9450a93b110b2143c43692cb2b66041c0638b1d27da056403d8c2f128e594460c495f92be2df24becb7309de2dda4acc2d30a1615dc6218b7905ca4b9443692cb2762217c08380c70a1e20940aa93ed02e2064c61591d518691066228850b0aee284c61f8a1510ae21548e0878f0f622dec34082cb051e041c4ac92e7276210cc5e28e8d0e2e4b5c051841892b31a045e391c32dda3a340638b1f02e2210a2baca1b021630ba2adc6fb0326079a228cc4d184a256461f8b7b0ab611444ac867d143603548e14451984a256461f897d0aea11442add2710be60b9433e86a325da4aec42b885501a61e3c3d892092a7d1146280895905ca19f497293b110ae2154287878f0f6248e47c6810709b61144427855b0aba4ebca598579a50a54fa2bac959187e19f42bc8c2f08a6139c2ba497d987e25644afd3af151925662bb8c4e8af315dc5bd86810d3e25642bc82e5189d15e661286810aee313c9038c2f0d3e215c402847909ce13142bc942092b3215c6638805184630ac27384530f6e11e46d48959018e0d2c4be850d12bd285634f92e50d022df24acc85910ae251c41f8959183e5944608497d92fa30fa509ca131a322d72509c2db05be2df2081c10307b1282e0da820e941313a460a4a058cf25972501c55b0cfe41024c2c20929b515de2bb84ad109a30fc62686a510ae47049c58aae928f251c4c28c1694031bd418595ba93fb27f450083e507c63eca500d0f707de3eda492c9251dbe0f8c1f78edc93fb3ee488483e721f127c608e815893d70474b6149e984fe0a040dc89d9818e26424d7c34b134b546c7534993ab9a0dfa3adc2f10eb5264690291f31065253616a894c931f5834a9b498d843629e24c5c17f05f9256e1ab895a930b18a460c497d8c562c724acc4e709e6304a4a5c5212d3a56f426e457792b215dc49cc5250dcd1a0e16c89368ca7378c26e45778aee31322bec63322ed15de4ac85250d0515d62bb85750afa194a341c683184a261461f895925662dec49c8c3909da262c929493989fe25f449c468392b214946128959130a13fc61f8ccb187213b43418b7b0d2a11949fc84d9188e041c1e38623267a219c31b92a91295262e3118c468d072f1489982db10ae2184a16878f29ae1f3c341912f163a262617c820704c64c3a49cc521256624e24c2cc25187e332c6108c19189a3ca44a38983a546193c734497f8a4a4aca4bec6912dad25ee319947a92eb4234a0f4973a8ce14da4b3c4e708a6034c995914a92cb096412b86e892bf0b5403d958b02b20f1ca894959984a30bcaae8968929b18cc03d824892973de41654949a11a515a4a3c629187d02160429309007612324a2cc272b42310249cc6931d1e583498f49378a4a51da1e9c0d307a60a0249ad1bf0a6d24ce09b8194926307acad449259c663b6a490c32d06b1245e0dc94b092271bec169927e920b07c469149039e0e3d042968f3e91ff45c483448fd85820c7a0c6c02d031923e627e917c91ef108c1c448f58c62374a477c51f263d232616d9621225d20ce16a807b0c66092a2bbc577254520ae24595ca8f33010caaf4643905620cc95487990f5e190a461c2ef1c6d22364468f5f2cbe4482454c67f0d022a52446d3a127663d5a444c7b703724caa440c0c32a8d21fe35c941890f715ac0d3859e90f321e409381231fc921e600081211f391cee8438fc30e764072426c84d10e756b461f88658bee2baa426cc4d2da22bfa41ac25b012520862138433085a449a406c2131f3d1fae1ce87848f8701840338f908f732d6c1328c0c8c8b109c32247b58c324dca3d9c26516b1132e1e484ca8f13118c2464785865a1d9a3b6d567211d1d9e027843124d11d6e379964e88d711b423580248e9b3e1470f8f8707de40e238eca690c4a28b238cc42708851c2632380928dc700f40ea46d789de5392341cbc51436060c61c467b8916038a105c1a50415193607f81011f89187e29e84468c375134675461384aa095c15745b58dc628b42788c708a5f19e46cc452ba26644e4a32451b82c605b481245178f8a03544834515884e352a267c4cf02a1134e0a8815b0a02047202bc02b013a040402b447b874211ea268c27721b9133e9ac91e6899b40c4688447b9b2200bcb844437973208121f4d1cf00424c6a16ec6650cde1762096c62b0c522caa081c7e7281903160dc827e81170bc4b274071820e040a019c0c905aa01c453780330192022c038847b018a0fa406789a2818b01c4064808b19ae11ec085818300660b54045807105a204640ce874c80e311ec2568071018a04b40ba89870306) (ReplayFast.packedGroup 6 0x318684493271e920ea47a94c43abe23cfc1d39100948b29142748a2690e713ac630464f90e6159c32785e31886315605c8567216206e46464c438bc642c40dc80b90bee52c454b464f8c9e309432785f7159524c633b862f2191193e439864f188602e45bd8b1d126206fca584c438c9e17dc43989318172178c621893109da332c629cceb17e62e8c61a8b449263314c3408bb5161a189c49892e2988702e42f195b518a61ae462a94b125da06e423b936b0c5e310a62ac0b9152d314e3518857238239a431080c526d5193e3278b1d01722deca588c41837e2aba498c1b913060d2caa54691807e58ba327cc5310e6159c05c85e30d2206e4a588c55176a2c3431389310c9e332c95184ed17451a466208c530d2221cc2f1936b258e2f1a620c8730172178c2b38c4103724dac3108c9e988331546204c9fa6d618bc61d94c924a624fa64dcc470c4e2c7264bc0b916f53236a588b7a98a702e4ada8c53037224c64988c73a96224fa62ac34b06a25caca588b8498a721cc2f180b926d618bc310954b0696310eada89830d4613cc42b8b8519162cac641878f07713106a588d4d13ed30ee27a84f3145930de232959c986b0824b9a4c338d0244cca6394b125da218452d81b9018e1f3c4c88c7927e65cea265c0d3099530ae340817c98470a04b0180fb28e930868cf83b8970f19dc2ca8b86983f0b5483f4c1786ce5caa609c25518692f0e56585ed195528a601e804102b51d6e34a8a290dd102e63ad84ab017128a612e82b681731d6c25780b9182e28a45658a3fa992247a05cc75b01721a5435a8a3f0cee178c2b3945d072a12bcaeb935d03d64c34aa592f90372307c31086d307b22f645e14c119a06189463f4be589de1394633490f81b603744874a6da6822f623adc5eb01721a5435a8a3f0cee159caeb875b08ba49945368bc186d22f02536c5670bc6552c2ce95ef14d92f8e1b9972a8eb702e45f28be301a659a43ad954297cb2b2c2fb8c2497c7247c2fb896897b314946ff4ba58cee49b42b596229733141c37d919295ef11ac26c4af18c6245d256fc9a109da261a0d7c9b50c4e24aa05cc0b9095206ba569c4f318cd06be0d785ed15a632ac684867d0bda05f44d84ad3835e28fc56986310bee28fc5ec8c2512d2313c58e80d329e52b4e51f85e30ace06bc2fb8bd9184a25a462780d30cfa53bc2cf493181a6520a0d7c1af0bd612bc05c41af926206e40d74ac7956213dc4e54ab989e62722498ca3f0bc64dac317862115762c0456584f32789164e0118c1e843b18c410e40b9926217ac25580b8835f3da458040b9926228a405c40c98b2a1db205cc93115f217ac51f80b906d65a040648931182e06e497140b9926206bc49880c9037202e460b8a3f0bc6164c2ce866f0cc20adc60881cd01ee3a620d7c2d9035d03262f180b912621a7406482c515720b641828ed7035d2ae651f85e3126217ac05c8c170b26167c2d2866f0cc215ac15b80f72619164e3108c33184506be58093032275032605c89310bd628fc60b85e31e3a03241b88e47035e18c493b90b1173203dc5bb41af96a6308a064ca3f0bc624c42d28621184502e649885eb147e19dc5d281a704b602e42ca930d2da6575a05cc0b9126206bc12a8ba5034e096c1278be30bd6178c1e281b91262305c2f58a3f0cee307cb028491092a2c445f28593291a304460980c9048e527cae18ab90cfe247c0be8aca95732bdc5788ab915a62b7c72b8ac6817324c45d281a704b628fc2f58c2112622e940d38be30bd6178c1e281b91262305c2f58a3f0bc61a6c24e8bb7017218849714c1f804200748e9863117312e9660f8c2b069628fc2f189310bd6391c12a8c170d3a0b145d2863105a230d61278242974b2d4c5d24c338bda4f146844ba5a78a2e92615c931147e178c60b85a50c424f147348c278cfe342260fc25b147e178c49885eb1c8e2f8c60f8c2124ee305c5a98a2918474f14734867f15ed30861b8836321864c3407b915e983f0f142d0849d05612f8e12a8be30372093c2268be59262305c6098c11261e2f945654c17982a17b465584ed19cd30466098c1097c724c42f58a3f0bc62f8a514c5ed136232ac5148ce6982b2b8c2768aca982717b47b48d0898234b8c607d131150d3036681862716a12f96a5389d497c7391c22645eb8bd62abc2f68c448bd717dc2f58af297bf34343128c8a926328fc4988bd98d32178c1ca9148926324c451f8bc70cee178c2b390b1039a18c4b1a845d2bf2584c2ce837307ba024c34c825f04b617625ebc495229124c651f85670d3219dc2f18bd71c8a474c5e3845d14da166c02296952bf221ec4984a6d8cee178c2ce86bf0da629b217fc2ff1ac92f5e51f85670bc6167caa586bf178e0da4767827917812f1e34e84ba9787323c9714bc18ace0de45a44b5d96ba024a5dfc0db2db52e96734864f0cfe4a8c6564b998bc64c3474c859c971703dc15b499dad5a05fc0c1899c970f120c3394b7da93e091a5bcd0c324e92dde3378661176d2dd60da824296e718a495c4b7189f61b625b5c4f718a92d9e22e84a696cb325404096c295fb13f457e4b63a4ce5da25b0c6790d6e117c3394b5d8c761c125a4c67908c657e258fc671054e129a56dc03304912ab612186e3048d2a5615682af093a3caa546d7292ca228ca53cc66d0b9a)) (q (ReplayFast.packedGroup 6 0x245634e82c301d61c2e31195068af741f4255860e81d70674408907d0c1e181c1e183c10776169c783907920e641d407581910541116e340869f10ae470419f43318d3a0b0c20c845b06622194307870b0d3a106425d850b135d116e20c8bb908b6541c4d4445b8d021a7c42b91c1105a246c991894f0af62452198c4c908321a0434f8857105a29dc2558aa32a160cc47bd939f08b613b4a754aa395be30cc9e3950694ef12ac60a8c97159526be4d78aea8993106434e82c31546255426488650c1e1c2e02a8f42899312ac20c86810d3e215c41691c114ee20f4264870b17b52a8e340869f10ae20b48e08a77107a2a8c264cdd709912c4e9e18ecb0983037406d8e9886631064340869f10ae1e3c2608330953b07dc86b4a9b9ba2582c1734a998386253c48a92e9139502be734894f015d25d68e0957c899315743118681153212ac2648a9d12ea2a6a54cc55d0c46132454d931d153129de53b8aa32a222c4a53bca77273d2ec65d88bbd05be522a721c93f1722034c9c44a078a161064340869f10ae1e3c503817128f114ae20c86810d3e215c8e08e491c863dec2958ccb171d392620c8e490d021a7c42b91c109520a0406391790b693926340869f10ae470435087c58c4a371a28bc5170f8a261a6e3c281018e45e451680cf12ed0cfe19f8280986f1a0420c8c53186e35545ea81ae984732dc61189868a571064140852b28d211cc6e3452b996e14ac6554e43aa8a51a40d74e4182fa2552719c627162d387e3128bd0986b1064340869f10ae4704a3489a8929f188c89988550d0211c4734470b88321a0434f8857238251a44a744c1986a0b6c9a28b4288b710647bd86810d3e21543d88857107a1e3c8e0882d264602bc9cf4331a76e249a057c039231615743408281037a3a9cb4f8331015e1c2c22d84c12cc5384e1d08f429baf188c6eb4e038c5a13cc1a889829bff18944bb4de38c4a2e126ebd1470aba52b40dc834b0abd372e2778f7a9b8f4e8c4d84bd585b64d122bdcf7b09c615ea511cbd514453716506818914a52fb64d88d4314c526964da8d4314d115eea58834b0af62692480c901290a50745f64a798cc229e258fc665163d1c6605387189b7702549254da7813a3b426cccc171d6d17ae2ff85ea9b2f0084afd480f8d82203a60bc569182d1f0e03187c288c3118490f4d8982ba371c0af81d91b4d12162428f129acb01248e84c2d813e30b2470c5f311c1355627686a08a3305a428c4d4b8bfa4612437c02f10dd350e34096429a6f098c6c44d3187ca372a526c01b1aa9157e4a695b12b150d3e1a7855f0b05281e0aa81072cc524065038901031229324d7c6a510ae4704416855d135e4c8a49dc93b019e27d2692c01d00f2010ca9a4afd87b22bf268cc4191a2f323c6d44d0f84b2176a686c043070525b61aa835312d9342603092368e230d2c99144718aba52b4238871099332e8c2768b90986f2f745c88caf186a2cda5cfc6b7186d2e3665484ed19c5206e40d8092960f2e342768b9e93b7276c2788b0698df561464c4a4798de291c2748a2a98df13ac27b8c6494a3543452884f718dd340620c8da899df0bbc6cd4cdb8326141cb1780b52d85220636986bf0ce657244404c3399f22fe46198ca4997b13b456e4ad38d8e1b2c121492989ce2b4a20cc419095624a256fcc9718562b7a64bcc2b1772494a295c6390a552df6089902292532df45228ba1185624a25bec4190bc62dac5be4c55846a02025becbc316fa30ac62a4c5d89d62e6a297c6210a5e4fd2494c91f0be626a2351c6a31252215c1318765295e092a522cca50be62b2a439ca4509ee21ca62ac9b10bda247a628cc67187718946684c2999d618946384be5818e23e25ebc4eb18a12f562728a2494772f5451d84f314552f5627a84f718ad2da661d8b68977f59341924b7d81722df454b4ba989ee296a5d0c0b9175a17cc54b4b8f971e28f42788c9c971f13b427a8a529703531c4fb4b7d8bda2ec25b5c3950ace4f942f54b6998b213dc51e4b478d0219fc5d44b1b96362da229aceb90a692b1e1d984a6944f289c5634b2f8cda2efc74c4ac796d628da55ccb2f09de2d1a55ac2db17a928c65d084ed171d1cf623295c10e7927b64f684f109ee2e024ffc9ff148213cc51849ff89ea13dc62e49c9a93a13d427989fe8daf1b5c55a84f11391289e27a84f3144d27ce3138cfa93db27b427789f294a354345284a09958e13d455c45eb8d2e4c1220cc4190bd525f627484ef197917de16a86310bed193e5be82428bef20cc12580752c65106632785f701721a742f18c550831219634e84188c9f336c2fb869d0172325c2f1864f083221946778a0908be1adc34e841910ca25f42b386790d2e3b3cb9695fb04fa45a49b586d517ad28265f28a0918512f5e34e841908ba1a5c340850b10ca159c97694b1018e06e4b6d936b2ac22f5c35f960d1d9e2d9ca4695cf2479328660c84f71435325e2fb864f19de325c2f180b90d3a10644328ca1143533be64b85f71936494a64bc5f7192d33a6319852e99b712a43274cc7998e5b2c5164cc789ee13ac63345f78c9e12a42fb4cc3a5da1a8c063885702aa1e3c7a54ca18d0213dc64fd64312ed21962b38be28bef17dc32780b90bc621942b38be3152e2be4aa18abb0d025a04a814c8d89de494a432c5f110c9) (ReplayFast.packedGroup 6 0x39b618380929caf10548f7888c9ca3188c575438180420e0239bce491ebe445c872901d20761cdc8634e4995c610e455d4e43a1023d3c07f90369c83142c286837a9c3f596477b4bbf85de2efa6ebc4470751328e65189a0991b323478f4dc7808a0dfa5edcbdb188d328e21c8976992f0ea44364c91992216ac2d69106992342dc2d490c0991b42dc1d290ba98e7111c4464c6f86f62f52636c095013a3e625d8cbb120f1318e8458fa5042e42aa630d421159d314e015802900012236630888c98870e948964b7f91ce22ec1ce88e287532dfc62183af07523ce2621cf43075643ea61acc4318692f569198bd527323cfa61bc373088d30d67a1910f074a44121a4c66f069130ce1048b5098472af41e48ad897db17f49804bdba89e313a5ebc43919112f5687a839d1e712ec61d59072972b441c86085ad22292e4e8508f3f03e642ea5c1c3a120b92dfe8878f3f075a43e23abc757020920c640a883106aa160c32892a296d70ca4597c25106452c5ea298f0c94cb1adc280907e925324a4ad34a439d322de2510c37901ba23e24eec373165d1e263c493c292fb25f463184e518d9273627784e909ee290a3c4c3730a1218bcb0f9535007a1e24b91807c8f0f1e1c5eb8a209297252c27b84e913c1252e4ee84eb1645194e27d85210ca60f644a580210229272e4e684e7139528de5328c9109d628da512c4eb09d228924e7c9cf09d62b4256fd22f27d257e2551cbd927f20f540898024951b585ca998280950b579c8c69134940f27dca638b9093d32e4c27a89fa935f0974374498b9bc636a24b9cb7f1729254e3118625170524764e980d5159111fe328847e90eb4f0c1b99723039a1e22411d2e70c223e323e2c5610c7255ca3c3c62515191d4627786a08e8b31bcac284e719751c2e34e860c8a575904411941688b71264375433f86e623e2102c62f273a5b72075c6252ca102be0578bb5015e03ac4a9891d08321a0434f88550f62215c8e0833e81d703ac05789a481d7081407584190d021a7c43087cf10aa1ec442b878f238202bc13f8419067e2324542420588321a0434f8857238202bca348caf0d3a1064340869f01d6215c8e088610f9e0814161845b09521c2a22dc0af15f10cfe16d89ae840b03ac20c86810d3e215c8e080af28d2081414080c705aa281a102cca327162b22075cc05015f02bc49f80eb015e10645b68a97161a1a9443087cf10ba1e1c1328875037e0814080944681d7106419f80eb015e1a9443087cf10be1d544fb8a9702fe262c067944703fa0412075c0af0832390c07586310cee106419f86a510aa44dc42b91c105aa02bc22d97310a5618943a2452b81d619dc31882d52e62106419f86a510aa44dc42b91c1015e14ac3a2cb85176209fc0dc90948a570f84075863105aa106419f86a510b202bcb2886772e621064352885723821a741618bbd1736365c07c82f30502477c16f874488b71064352885f104a116c35c862517462e140c4837312e5116e20c86a510ae470441f845b170a0dcc5d184e505022f945cd445b89de2e8a075c419015e2a5c0758bac867f02bc5b640eb8aba188c0e18750815f0cfc07580af08321a0434f88572382241cb94897708b6592c4c3445b98e60a040dc80c727850cfe07584190d021a7c42b91c10f1612a422d833f01d602bc20c869d058606744ba907d0f8a12ec2ff852a9203159c76747c58d021a7c42b91c10f89116e075841908b50cfe07580af08321a0434f885723820cfc254878b8a2e0a0219fc69d05861a0434f885723820cfc4ba878b09761f163e289008f17067483e86810d3e215c8e0833f0ae621843e7839b0f160f041e183bb0c4a41cc83c8f0720ea0bf4017832d014e108c754497582fe3712480c6810d3e215c8e0868125d239a452984ef1b8d1e2e340869f10ae470414085172cda0db45f685610d0239a4271897481d703ac05784190d021a7c42b91c1123e1e2ca88892a8f17255448f86770d021a7c43087cf10aa1ec442b91c105aa18c448085070f1626f417089af8d0209fc38b81f12a7d24064d0895513d225dc3128c8c81d703ac20c86810d3e215c8e0890128d22b2ca888b36920324044d780eb015e19dc28382d50c621e2c20c86810d3e21543d88857238251a4611490181d6240254cc833049a253253bc5ff16d526be07584190d021a7c43087cf10ae47044809469186e27a41c2954f1cd124063408e4117b903ae25480ea8e1709fc14081b9018e1c2a075c0eb015e1064340869f10ae470448084190d021a7c34e82c310c21f3c42b91c104fe0a040dc80c70e162f54629470b8a160b54318898f1f9205c438582fc92032b8c13f82810372031c9e196811b962aea075c4a901d51c2e13190e10af7095412140eb954a142c05784190d021a7c42b91c12a222c5c0758e1f050209fc1b980c703725712075cbf3015e1064340869f10ae4704929828104fe13bc06381b927862f42057c0eb015e132620c89a90d021a7c42b91c125d2296a075c0eb083202bc340869f10ae47044168a99273d0cc61e1860e815f03ac0578c35194903ae25480ea815f132420c86810d3e215c41e882d26464e7c31188550f621e3c8e080ae81d71a7420c82c3066203ac0ce857b01c61c2c48093371fb5245628b8fda8af71a7420c82c30662067448a89010af5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ce4b98631164125ce98491872a4610644b9859728a2083c0f1894b186125ce075972f230e1a74306859f12e64c24a91834b0832083c42181e316b525ce27d8abc908719f49728857100a28ea147c2ed0d2a38da075c0eb051e10647b3884312e636a2421c8430e7a262a421c41901d60a3c7b38842940b1bd45024843970a2e8c5de87f389de5082147cde3176903ae14784190d0203ac1fb96830d41179e2f384ef09ca2c8a1fbcae309de2aea147c98b0a0e1a0420c86770d3e21543d883f70c621fcc0579609032645d433380930ba242c416c825f1d2a54fc39a80ef114a1fc414783052d46019c216815f0c7e169c9d547f39ed60fde4c580af08321a0434f8857238203ac57c946d03260b4c3c7850702aa041cb7d8a8681d72c943f9898b015e0fdc2858681083219dc34f88550f622a1431891772c123de447a8f6d08321a0434f8855226e216428580eb1086319c64f8c8a9677142c2e884c12b8903ae6758cc101d631c2592c3f713161adc3f980af0a16106433b8a850c6223d48bb8f6d0d021a7c42a850b18ca210c2288c8a90871a0434f88570f1e13bc4214a858d021a7c42c8c6114e72d4c5a292cd16551fce25483f68bcf2cecb288b2487ef262c0578f4f0c6219dc5ef960908321a0434f88550f623de45cc8857100a0bd416a811f07ee1bd42f3834b0ba219844b282750485179e6288d1887ef1064340869f10ae18c410883f7069617442ac85670fe6213a1fbc4190d021a7c42b880507ee179a3f9c4190d021a7c42e88370fe6114c65b8a7318b11fce66c8cd10f8a33322f3cccf18cd0fde20c86810d3e215c4028f7118a2323c42f882510ba20dc3f98a7326e2120423c80d7198233443e28ccd051a30bc2f38f17150a362c1fb4a7388321a0434f885d106e32bc64e8c930f8a29cc655828d2ac531461c2847918a13de604982d92a7e1cd495e87150c7d3dc666c8479196d3dbe3188e9900ea4a4a5efc98b1e9e140416a8a651ed619dc31880af22ee2f7c7b6c2d5063a090c12a8f6c97bf553c20c86810d3e215c3c788438d02470c92980c71086041c91c8bde9edb0c7418d90e09ed7262c28086b70c6219dc8ba80ae9e9f10646308f6716a61a0420c8d55966e35545a2452185a614847a74f67931602bc7adc69d1e4b0b0437f82511225327e172963a940f03544f6d2c52385262e4c58a0713162da420c89ed070a3dea4f6c681083227b434f88572382592c38e49ed93162da492949a5966e592c4f3498b895210644d289ed13162ed24d2c681134a327c2dac5b51b51384e2ff954a9a8318c41254afd8fce2bf264fc625193e28b2632cba308a233ca0b9d71d02e5260e709898298c306fca2c49839412260c6304b3f93ce4ba44954b219c7e4a4a50fca1f17b928ee51d8c65164211e45918625167d168630685a096e31bec5b8486baa422ed23a7cd410e9d04b6096886a950319f497286a110ae21aca6b862914f521ae540862d156d173e435820103ea3c9218cc16d063116f635a85bd0b9e3d5e44683c50aed39465a284ed166d1ece3d98afe970f2e1c47c4e1f9ca22be2231c6952ba6387c15b41b78ce606dc2314be9aa1636a255ec1151031116e34a845b056d082e59e92830415265e4cb83c912f1275e4eb8abd00d62a223d9c7b318152f4e5e98c0707922fa27a9c36704090d7e1af844e9bbb45a46ee4c3d987a551a39ec6932d0e149439e4f4f83261bd45df4c55807a3152559cab32b191e263c48aea9e0b1bd4177964e9de7031c19f4e878c5231623c4c62915750cfe19f87889c272a1c3168aba9583418c81380ff1e312ace27284ef1565272e4e584eb09ea2b02632cb210c5a189c23c8c649a1f343c5ac4d59925618b44bb4c5b9a16188c67e4b55a20a384c87d494598b6251239ed48d0e7926be12d89ae905f2d544178b4c867b356419e85709bdb37b44ab4e1f88d212848f886ea9bdb0b6c4a04d0f8c5a3222667c47918b132b67798fd91e0a03f48104ca3994625a262ed1dd2a6928ee350869f0f0f28ec9f8885710b21e1a618cb531b512cc60168dec94cf52946d449b39f9e30c2403d42110021a84403867f199e26cc65693bb14cd287e65b8f27143d277e4ef84f509d62cc24f0cc5d13ed277e4ef84e713c131f6aaa8cc109ce32721fdc43307f5312631486ba97ef566c5fb4c3198fa18b45a74c1ba5a23bba5fac95717ea283a4aecc4918360f24618492584aa343a3a6ce87124a03f43a6492f925e387c777495b92ba256c4b14b5f85ca0b7c5af4f499e4e13b430d4f27996e512c65743498ce20d22789c6b726cd3c3e7878cfc97ef2fdc16d8ba69e1f18a46444c5b98b6329c1a8835518f5316e1a9835518b52fd60c0817f17e92dc635b8b7098bf13c462f4bb197623c1a4a8c99d12a13bde9068527094d3b7e53c8a169dbb1b2418e96c29db73d0c83e80ff205d3b46768892a9d8319943388ec09da318ac4d44ec18776129a75fc4a305653a9e3078ea6988744946218f629d73181461a4eb78c962f6c88a4c978c1e325a75ac69727d21782757c1930fe207642ad863f1d53097c13341d982ba057c19a81d90fd13a9e42687969d271254a468e9298470b944854afb98462bea750c4c71eb53a3684383a5210924be497810101fe3f2a50bd445142e0092743d01b202e40525c1c3ab1705) (q (ReplayFast.packedGroup 6 0x216448791c106f20da486185e71b2e3a645b045a18d4616d45a9869d053a51cc2d086d314da3462351c04704ee1a7430685b509a6548c107834b053a106435286a310b229cc0f191eb2d0d1c7607b8bb68bcf36a42f3951115651a8e35293d31a310a762da84d3008e1a7437e86a30e3a011c2da84191862220414e8bcb05be31a2440c41909a603ac3518d970d6e1a9442b91c1028e201ea3688f88e3b142c31882d50c1a27aa351c69d0b6a011c20c84d30dfa25f416a8a65191e1a9442b88050c6236a4628834b28e516d666584a9095e134c02384190d3a16d431894730c621a8c16a8507230e572c4a589f08d470b5431885071bd229942a9947301ca47ac0ad45b5943e2d4c6d484f319022af2269c41909a61a8c25485b48d47134c25584190d4a217c41286b90c42134c254804716a6304440380330cfe1c746388bd112ee060c06786a2900f18946238ceb133e579a130c0f7058a09823c3c6670b45134e20c84d30d72201a260c6a50f0e340205dc3630cee430c440930c808f011c25580ba88eb19b426096da817703ac1758a8504ea02ea106ca650d4a215c402954f1b520e1460889ed18a2532423a93a3136902ee02380bb150a18c41698243049601d412a80eb0cee2bf42e8836313164d548618093041a1db257ec69b0cde2e2c7b74abd89e605f44bb4a85808e1064257897c94cf25fc5a98d16948710644becb5312f9262e1b88363150904c634f92e5184d02ee02384ab1316106405d94a5070a531c098498b895e011a421c5d1078242c2403c38513da035438e414786f20da45214047808e09d434e88071086011c0a380ea836f142c00c80dd13e1051e0db83db028e4a6404080dd2235051e533814723ce589434d8bb6828f142c16986771dba5b0c0ac830b0c76037406d8147049e3a6412982ad13161274a3085a094cf142c16983172d86056c510c0db023906de5108abd06d251cc90b8abd08be0da46cb8a211d32142c74995510b421a64a3986c72c3e1adc12682d30cee299c0db8de709ae0c8c15584a6836f5b0c747830b049e06da55eca21150b430c5d24a679b2e288474c845f0d6e142c33b831706225b0c4c585a10d321a44afc849f1d2614ec26b955090871a7442188070c6251cc8c38a67097527b64f6838494cf18c416986770a0e064c5cc91cf2ae1210e5a9841912fa011c403844b1086159ca018495049e28ee1299460942f064c28382d316c9210e5a98419108625f6aa78da89087011c34e88070c1a112c16986fb0a0e064ca0189eb0a3e23bc90b8019023a3252403c04704ea201c20c8a3a900f12a4023827516a6134e20c80bb96d236a2023c0eb0176159c34c804705a6134c31882430496174403a878106d209548618b6126aa201c223884312fa1cd493a497d86360c1c04988f49087169c93a863f114a03bc3f888af11ce019c0ec84212755201e12b855a8f031a641be833904aa09642f044d3808e03ac05d84d308321a9442b91c103661174a3696da83670de41b486990ace19dc8618b6126aa4c645e081b30d21134e023869d01d602ec269947309761b4c35f82d30ace19dc48981930ab60a4c7e8913f2ae249b408e44d3808e19dc07580bb0d322f1c8c382d30a0e244c0c9855b2ae20a4cae591cf09a600fc6e440478176159c023863105a2092c71f85d0808f10640238a3a89f72bf447c4047895203ac05d8807008e0bb49a892b30f024dac2e081b789320ab2023cb530832299c20c80bb0cee03ac2b3880716a606dc35f878103661a4407184fb0106011c42190e105461db2421ca091b51201e075869d100e5cbc25d480796a6201ca528d00900f03ac37d81b70daa201c1758324900f03ac05d85670cee06dc35f81b30d2213ec07186990106011caeb8541093e14ea348c279219914ee50b80250ce20e5c25341b38d32095c12a820f04b2282c0d9853b09465bf227dc0e308320d2ca9193090b2e260c10781e311e23fc480181fd1ddd06de05d856716a610642d1834b230e514442189ff1a0102ee075869d09f6201c16980bb0c62090c125807516760da486182550c1a42c43308f6f04ae2e2a05dc69d100e13ec169850b01d619dc05d86b50dea1a549a886d912ca0974306890f06d20de486181b6853b32fc634944112f902ee14e88070d3a03ac27d82d30a16183454286c728e6167c34883791d32036c05d9560950b1a7440384fb05a61834075850b13d6262c487429d900e1a7407584fb053a0b4c5a9850b08321a94306885710b220fc4878379131627ac2cf831b1d32365c65f8c690bce19f4661498b8d7e0da41bc859116f10a76169850b0df6244c2ad8293053a0a6412b860d13d606dc487c5a10cda243cb6d41b78d7e19dc1bc8591036d201e34e88070832262c51dcb530b6927ae33b859f0cce1b624c5c4a909f525ceb04809292971834a39803f2c65201e3188b2128e51a465bb859e89f72f1c075869d0d22201c489855b053a0a6ca39862109f610644948da891df064c2838cdb13d5206607b84fa900f1a74075869112e620642d086610cee1afc318866d14161834310972f010610640f1880690331a7434885a10cc225cc36988191bea13ea403c94b100d13ee27d88ee92e71a4438585a48d2303ac33b918712e60b4c28389130326156cab88293053a572c8e786911b91) (ReplayFast.packedGroup 6 0x4a44c58c650e2d262e33c82d10c661bec8a2978516e2031c94689e082532e4491c812905011d464c186230ea1260e972885723824e2c57c497d8386274a388d5b325ca1c4442b4963939e13c4a7c47178e2e13942758a528e2f33042788a488e23470459f46d78d0254641fd44f78ca617cc27b8aba8ca70fec321c1b928b1179e321939e89ef10641fd81b92e29130642b886123821e3c3e78a8c87f713dc26084a907f602eca718d008b6b033c4d644f787f602ec5138a1c85af00cc16b44e995d2224a1fdc3fb12c6130405c95070dad130605d93f487f712a426094a507f513064b180b909d20fec35c89ff0ca613021fdc96307f602e405d84f727ea541c8d580d5156113de51586231b5113a61fd8963017213a435c85b489d34b9442b91c12842188c62b964b14550fee314896301720fec27b871709d2179c4e68a510d4a4e2442b80c7105a1c422f3c0b90ca64d1c523869f295a15742f344f787f61c5c27b84e909e652943298a328e2f25f44b143fb92c602e409683fb12fa260c38b94ad0cfa12a4a704717895229421fdc6290172262ca83897d2dda13dc27989ff113a227c33e82df057e4ec489e871702c60fea4c5c629139250845088be118125c7c975964a93070d2c25494e1139a2f94965497d8c5225b605c8da892c704b405747118e2223e24adc97113020d444b1494392da256a487c9cd14451fce35a8a048f77139451247058d6e1ad48ab80930c761c149058050890b036c2424737873e250a31ac2f51339043e08f810e825b04b43dd96f7025a3c1409680bb08321fcc3dd82ed0dea4acc9a881e704b2156c226869d0c0e097431a93f50482050c76b897f1a2e12ac2bb84990e6d18d6176855b08321ad431a8a0514cd211616088c285d30ba40ab47bb825a0bbc3dd42e985d2056a3ddc7bb025a10643f986f50d3a09d414e47bb817604b420c87f30d6a2ca44228635140a34643dd88ee9103094c14e4845825a106439e87f290870b0419147bb81021eec50b46d78dae36a23f9c0bb0fe6210c36b87891b51210e3f9884303865162421c0bb29c64fd46d447f3999604b230ec83d0c391e060df8b4a825b106409646a3a95a179e42b8855069658a2096c5e7025a1a8ca838b008d4718a464545e7825a02ec67f412d817604b49fa87810bce1fcc3514781a7ea337c3f98c788bcf4ebc571412d8bce4b9442b878f238204b405d869d0f02064c28386fb05a20a04063962f02aa041c16582d90ab608ec6e984b51d4d1e0697288570f02210c34886a290874ebc565478181764fd463c942109e63292348c4f30d211a8e9d78aba8bcf02ec9fa85e70d46541c55d47518cfa2754a1c8a688d47541ca1084f713a9179e63c8ba90bcd1a46314883e8bcf19f49fa86a08b6b541c504942089a70c14120412d8176134c2f3812d136602e4b769507151504b62f384d3017204b4ad985b5275e29ea2dac0bb095202e4ad986910b6a29fa348c0bb0d222ca405c92e510ae20b40e185df0b16031c1a5911a8d2312a405c93af0d2104b626980b925ca215c2f380bb2b661a8c09688808d472ca4a8345e7817633fc26980b901764b9442b91c116961a8ca8885e68d4702ec25480b925ca215c8e095111089134e20c84d301761d443c0812d0d4656cc53f8a7b1b9629d23c0c0bb09a61d443c089b303865bb455c92e28f0302ec26996f90ea31d442f386a28ea3210c972885723821d44a888b268ea34b9442b91c10cfa1e0431687510f1b53ac13f4781968613bc3c044d38f1a02ec254890f159e2a2c5778abf06ae134c4a5d2eb270d243e09692e510ae2114ad9888194f629f4279883e908b2adc56284f31501210e6308b4e8f1b1e3405d8cff2dda2d6a3c6c4a901761e34403d2e510ae4704a88478da5ca215c8e0938b16662c9c279878196525082351ca8b2dda2bba348c6d71501179e56e8ab70b6b13bc540429d85a60a72269ca8b29522bba14ec2c106410a3612f832481d70b4c78940bb8d3a03ac023820d01760a342b394290ba20da486195e912010a36106856701761744318828d01d600cc34c8893007e1e041be82430672094c0f685e083670b5453240bb817610645a9829d036602ec20c86a510ae470440341b3841a02ec02380eb04ee06ca14ec6a510ae470442c84a90bcd02ee34e8047058a1064106829d0bfe03ac34c828d0d8e134c36a89650ace1a4413b90df2146384c4228c311e8607f405d8a088b43392455744d3841a0a7414688450bfe384c023869d01d6106413b82c52146437c34e82c50daa0d2c2ff86990ace0ecc7a1962d03fa07ac05d8982853b011c34e820d0832159c075867704ee0b14618892909a6552caa7926d1bd2147ca46829d08962f548708aa909e62aaa269c419186224a45e395311bd10a762e38b1e84c3582c57b420d89a60a742d0820d06da2cea106c4d30b420b54318804701d61a74106869504c21744609866f058a0bc4157420d89a6168416a85b5008e106434e86fd0419098602380eb053a0dc434e86a304c23a62351c29d10861682130c66104c1168614e84ab0b4117de0df90968b4316d4521429d89a6011c075869d053a16842fb8b3b06f21a5430690b104c23a622fbc4d30b421a7416a86310c1a252c3c685f68b431a7430685a10b6a134c5a980eb053a1a5420c86a510ae))) (q (ReplayFast.packedGroup 6 0x354092928d1899194609285730aee31345e48c4e824b04944b443918d162afa092c4b10cea30e40928bc50df212b461280d309da5304aae8281235630bc3d687af0c4203ac3b5839114362c740c08a7b026a0fcc60c4125824a313c16f957901a62ea21c8c21109da326c35d428fa79a4572092c6890de212c461c839116f604944b4828f095a2f5c5e243918aee19442fe8c450bc62abc34486f112d215dc35a8bcb0f561e9441b87b1234e0b6437486370722311a328c651175312b461246518d6a15dc3788b1517be2f1415c8b7b155e25a45e587ad10121e943d884b118721a2427680d32aba452c9b88c2f0ca20d2c69485250c6e1bac6238ba905b22c748d38631103e31125efc4b118721a243788969095a2f5e61283d389da0f4a5e5d46917963092092c969143612c461c84f10de21a3c2568c25024a30bcb2591c112fe0bec5e2428f85720a3a5e5d51105022c7406788f514352f269d78aae978f15dc627867d187e23845574bc1a382592a5dfc1b902592ef606781812c8d2ede17291a69753189c104933b0501088613282208eff06e496a4221837e08843bf9510957b2af45fc4ba79682099456b4ba58f9e1ebc3e08a8c839707340e580249743314c02c4b799d1a3c325b2c09d00bd2d5e7a38b57040607ec8574b579e6207e47904af5a1423cfc85d9101222207cc57a4b3f809e019c214926e96770fbc599c39d0e5e1f5c933832d05420d6c2d391c495e716ac0fc8af2965312b40714635ad5a18d40c08bee92eb37140c0897517e52c9ea618b32964b011401f8892964709545564b219e7a3d042638efa963f18bca184a3580f63e8c22f88752e4628d24e2c677138914e61f195a3079908fe01e928f2dbe08fc29c4b0b81c63f6a1f1c42107c6218a57ec39d1ee92bde6b38c3c92472bdc491826512552bde132895495df09441214ae98336056a1c0c01907012716317914281f732b44978ee7138a080c0fc80fb1de12b9e30280bf20f92b76024804f1e752b461b996dc841b4f0c106442fa16e10bc85e4ac3817244f255bc04d156d2afe2fe86b2957b2bac1328b4a95730dc41b18a8126192ade0d2870095670b54848487990f2411443c8f931fa52ac612d825d23492aae31888928647065c191476da18600943b6921514c92aa62b4871c951f0b44185864e951749dc01281cd1b312a1631881cd00f24a4a38ec69b21861c740124a8181ee56aa53fc631039a0de4a39473b8e7640ea53ec6310ad6072c2d14a7b8d6e13fc4bd4a73a3aa46c43db4a058d362812241c6950d6a19dc2c6848294cf19d45334a6d86e62cea32bc6571ba1299e35a86f122a1299613d943c863f0a3c18f441781aa468420b428f85a60a3a528c45f14a1294e1b9820494a31adc33c94df2a2d291e2c68474948b38cc6024a438b3a167c022876c94674a6cab84a2b8a1a18bcb0847838a1a1e0a513c36706ee430a241c37909060da4afb4a258442301a511d1990269287e6788a1d89da32d250bca171586139c5684a1789ca5662508cbf309da2f72504c1c52b0524360e281c312190c7e9a882ed04a6065c18f4a0584f658e23f3c7e708c127fe9a583dc86531b1c36a832893f7142c06e87992db527b667a84ed1971278667884ef1911179e0e285e68a5713fc29549cd888e272405f8605225527266788bd71899243e0da97248f77273448787bb18bd267eb0c8ae6931718ac8b64349872e0d223e9c7d31241260e1aa835317912196338876c80ef143403b942e8caf01ec16a850d240a27240ab45f3812e36322f8c579015d162e92489f08af3262c2bc85f30be215cc432891f095617cc2b98ba12266215c40291c1148a305406993710afe0a0a2bcc1290d3a15cc4c1899f0cf215e43198657096a162a32bc6a510ae27ec4f0834b105a4c8c3c78129130614344cf86790af218cc03d82d313da05640838657062a4c3c10382ce93f7260c09485790d4a215c90289ed818e47b24f0c129133e260c2bc8dd113b712ac22747118812102c4078b988b173a9c5cc457993b6267c2b9950b13c21a941a58857105a4c8c2c58f730e22070c2bc8b0a93c3267c4c196f1277d276e09486f50d3a276c177869314020a724edc12905de210e34e82d310852746286841318e9273e4b2930e933f1a7409482c105a6267c34988c2939302d4ae548438dea210a4cfc12905a6260c4cf86a510ae09d4286807b0ae64c3c4198207280249240ac81070f1e0b3a4e1c94f237926ce1e083c31ba1267e4c585732a1656d4b768d54933b197ca1a45238a46064c37d82d3177d262e7ad812893071a9442b91c1018a04b24a7c023286d1a8e140887d059515e697288550f62215c3c7867d05ca1a8c5018579059124766b396268ea3367c4e8815489ef07440964417821649aa094c0af083204a427b87510c46247433c8509129e262c319917713061a045d3841713f5262e4a787510c465bb44c1868113b636a24c1c751123a1a8e2ae86230d461a7a4a7c4a9123b1d4448e8983129e561c56549838c465ce4a838a8e923b1d4448e894f1479247641481c313851d4609487170ea219e427b86330a1245dca2c81c316011d465da868128b2470c0e1891c8e2f5bb4ac194588e235bb45ab41298ea219f44c194ad06961c4497284f70c46215c3c791c110aa1b6ca1096d509e2) (q (ReplayFast.packedGroup 6 0x553a2a3c159040e51c2208c4110c8e28742a346358d7219922a3c4111ca218d42a3864719da475c4144665aa0e285a323c4111ca22e3c31a85470d722a640dc936e85931a949c494590592218231acb8f0a6a09a22d9cca709da33822a3c419143d11ae14087a525520b544a68833040e098c167943b020e05c44a3445585b601c220ac46b2bc20092208ce51171e553c5338b8f05aa138c508841109da0b2c679441185aa0b2c65b4269994a13b466f424984a608a612c930e844f0ddcb09419f8a6a2b4428b819e83e321c41298ed6833f5b74318804d0cee067c16886d908224a4a0e4cff11dde07cc7fb419f8cee18c40268c1721624dacb6e83990a6a2b44071834b0cc219b40cf828703e2072402382270bde2b2c2fc89d4844f32ac2fc8a6283935b74318936b0ae63fc477782271fe23bbc0168211203208a47fb81a103921de491393dd167a407c12c8ffc84532ac412e8289203e102c60d8bda844f07f40f99003049e3fda0f8d6dd06ee305c93b82c50e39067eb3e82bb015e3c743598afe821b25d4ac941098c6a254204cd0c3173901363338535242a1adc318804d182e42c45f1859d03720d2c1b5809926ae102c4738797008e0e8c471849500a2324c6a68a4881331adc1ef8b5c809b1b0435b853507c218c4108810904aa01341138599045a095c12c8df1083e0f1c8c084351332498445d96b90c7e1e8422a8431006a1b7404c404d821214d490a8dc30d8619ac333865f0cd218c448e83672d72229402692d90495013612a88af009a1adc1089357081608a404988e70c7e07c43239289021a2b5a084c66728561b0c35b85350c620424124922b0ef64d5c31d41098d8614d43188109048e5ae40398251033d04262cc86b70d6a14d41f082110a8e09a492d9157012622ecb5c807301de24f412f825b065e331408488af0f221fba134c53504d25ae4039845504be067a134c53504d2096c35342698d6e1b042cc8631082a460429a8e7d07c218dc32f86670bc2498490a8dc32d7218fc13486648a8f14d431882110a8e16cc353c70d2d7116ce35b86c10b3210548c08e7d242a370c12f810904b61a9c72f8e671bc2362472d8e170b6602943f546a782121a9c0ecc1d90fe11a9e35b86c10b3210548c09261242a370c1f0866596fe145447345479cfa496c04996b900e618fc3f880ef04be0574051845504b618642168ab7115d14d633b82d500f614d45158535240a0b544a380b500f6151c33286bd0a6a481416a8947016a01ec33b86a703960d9c7d1958b247a4d2a353c24d1065199635e8535240a0b544a380b50cee198c3328661285622a46cc85d10d4e0dacace860c915314d44c445479152253229ac5350a8e008c010801d0aa22a6a2a3c53500f60b5431886770a8e150c91196048a8f01ec31892f10a6a0b5431886771c7a3c4c2a395c10396224a29ac19b0227044c29a85991ba227640c989b3089d276629a898980f60b549028947016a22a60e58fa3023914d616a807b1555044e03d86312526305c16a8a8b0226481405a89468227044c22cc275261d044e0b8807b182e2a2c66d850d0cee0b54113825704aa58143c1897b06363c0c22c83df146a044cae081590a1e2814906853528d612ea29ac435089e517457f88a9083214d4b7a8a9088b30b9cac5836b089d0b260dc87cf13b101c603880c705021e948e092a90f92262416440718a1a01ec16a920502b205c403842cb85be01ec22c87c923821e3c140946305951166aff845902e2098c4a38833020e54f2511c4f1019e4ba40c08a228b130a0ca4c87ad0b1211fe404847e963b181c519c5e522290f4608383d0945302746a9491d8cee168c35f867290ff5004514891d1466075223ec0d310fe11f248ec91d03a12bce99b85f1284d2bb62cc837a87af135c1eb4a6d805202545364aaf865e0f9c536ccc52b2201ba1c5c01b1b69001621885b32f3a4f7400a80052e120e2a50dcb7914360e9c1d18f0a9437420c1d78f08940f2eec2bc8bac8a33131c28c49f383a21c0470549699452073a498cbd5008d1c06a7e8aed037e2d32328c9f3169d0a2e39a80210ca2097c12c828b00e6473c16383348ca31944023801d0d6e199c32f802100461c0431d8a832302582c4cc85e116fe22ec1cf89308e0319444578455009a011c35a863f12d2024c07782f304ae0c1c21680732dd21fc495081a50c32474c0ec82110e0125a622a88af0d6e199c32f801d0042008c8c0960b0bc22dfc57989319bbe1e5a328c047003a1adc010802304aa093c12d80730c7e0a2c049825d254a0f1c8c0960b239e0f6c22a899916fe22ec19a83e1009e10c4b86816727521e822bac69d1ea602ea0bece811d11049616986770d6a1bd43c14047808e049420c8c4c808f04946268643024a05f46278047178a15dc3288a1b189a02eca2c896905aa29b44988c25187259a435280c70aea21824b4cc411639011e0be8c4f0aee049462686770d6a194450d82d30dea1e0c321804682fb04946268bc7024a31349728857238203140928c4d0cfa02ec96580c7278630940be89688ca30494626811f0ca20fec0dc8ca125c6194460c8625188d19460928c4d0ca2309427a8a07024a313432880b9155e2dea328c125189a106408f8651187e049462696f1067d2ea627a8a06957f360c1404aaf984a) (ReplayFast.packedGroup 6 0x131c29c44039c3609248338099029638640a486d9028604e48238405281e2bdc85590e1058e094485942e78142108c6d24145a16e59dc9ab90b881d3026421a824920ce386470d8f1f01d205147fa92df028647a431982e708064f7a173d1e90076050c96f87470eb105160a28f1e81d30264124906701d23fd40a2c0fd0ac103a60a1867a8133051404c90290492419c78f80fd1fea094485980e9126617ea074c2e7216a051404c90291e3e03f47fa82510916010c21086ff01d110860a2824920ce02648148f1f01fa3fd412890b3032e04dc2fd409981320514b069047030f094421090b281333e9417390b5028a061c31a811f1fea00c404d8061086a3c7c024849d093242dc64690bd085e5c0c85c833b049a0944859809902de01144138c63248d18d6502824920ce065418590b3022a17ee8238421858e0934855430f9e3e00a4021843506760ce485c90b7191a5c5c8bf418785ce16cc85a4145886a0514814818704e71274646418784e6047c7d28f1f005242b4187908b21c2061c3839760861f09cc08f8fa505ce42d478f8029215a026c022830f21720cec21084150e424a546dd863500d9108602283c10b3207441bf93ef261d0c3e139811f1f4a3c7c01483e508420c3a0a2c273023e3e9417390b51e3e00a4856809b0492419c07e8ff5008604dc0a2904702ca17ec85f8f03075e5d843909295030e36ec036908b0c6b42ac1088cd28bf7122c7d285fb1e3e0124856806110b60614860908b21c25ad22fdc3c11e3e3e9421a90b7191a17ec6df86090676169c69890b88bf742b47d285990b2e422c870824b131916ce059882a84e70b9c85a85fb217e0f0478f8273087f015402342738492419c3a590bd084a17ec85f82e7216a3c7c02490ad1f4a026c030843504e6323442d90c1032e14a42d992891a121c4c108908b07c216646ad42738052026cbb089c70e4e1ca43d187ff087e09cc22145fb9e3e17ec309c3af008d09ce294806b033a0bd413945fb873642b417390b51f4a09248338f1f2b7e00a4bb087290e960ecc3ff842f0c6a5d7a187c09b20ca01ba173c35f1f4a0b9c12890b30c263c7c024809b00c20c3c08f8d810e561f441268253104e0aa485590c102d6059c85e87b52052411c2fd90b8861f092483382512166184c78f804907de026c03086470ff61fe499c824d04a6209c15490ab218205ac0b390bd0f6a40a4823830f2171191e43186358a52065a173cf1f1f4a42b417387d71e3e42b47d2863505cf0fbc39787fd108e4e3410a82e7218118d68568f1f07de00d403092670e464cbc20a90e10c6a3fd4323935f216e12740248e191c3640a432d851521820034195846709360d6c2b989c28cb705b411446479fea012401080b3016a40a482381650a2a4304006935f216d18d607e902926be127485b461d8ea60412309c42704a64302124cf1f02e23dfc24e861d02e209240808ff51efe411c21790b7217a058c04e80b300c6184a30ec171049210bc85e816302023fd47bf809d26923e9485b80610166184e024882b04d242d493785eda4ce36422d9c16d0ac312748144459892a116485b446d884242e222cc4991b4e40a220ecf1f21c22cc48454415a50e4cba1c6c12b1b464f421afc3ab1e3d0b9e12c90aa84d31274059882b260d092624c8f7e8453125485e4227a17a088624c9028840f36546c986d88227089c0898a11040e088460a4227aa9e089c114824901720e34089821104d2267cb769509197a2c9a134c2270452092405c838d06be4b9442b91c105cd089e124826928ba159c5c78c7d0cee044c108822723a6584c2279424844f31f4134856728ba18bc33b82490452168c2ba8226849308a420c8113082a28c4a5881bf049110561c681130452107464c8c2125c9104633b8782871b3c14134c26918290d7eacf8b8c85cf5444089426985ce08a4acf826885cf2e3c092841d0452044c1738ce70bda201a173cb8f024a10747a4811304521ae42768bc319564b9410388570412158430e42298452287c5c78c7d0d6e19dc16986f90f06553a114c269040e044c1048c7d038a138c11491ad0f56041c41d95971c9d092657084ed159108a6a548112840f32bc2768cea8227191c103838d08222e3caa78e51022618d43a24207840e3944aa78411171e09249a88275045109265c784112a9e394431981130c8e092432a865904ea4c3c419822904aa06a40ea807705ce4b3c7a485e51d990b9e32c95b68493138c5c7820708221adcaa78e5100f618cc1698f1306be092433786610c261162124c4e3171e1044728954f0c6601ec10386b705a63c4c1af82490226191c17383d50d36584c54c827500ee4c3c12a95b7259e3d24519435f86220c6c55942e789c6081c728954f08222e3c17386630ce211b41af827510650d7eaa78e51171e562c35b8411246a06a422c42e7ab160b9c35b82750d364c3c41981b5008a0d7c20a4207840e10445c7954f1ca2044c323838d0af21d12103d54f1ca210445c784e3040e15f437a865504ea273a103c411171e553c72881130c8e081c5c6857913d9081e3238411040e15e450f420788222e3caa78e510226191c27185b3160e106433e869f10ae1e3c35b863305a60b949d8850f1f1a48e41038107261e251c26d865b0629191e728954f082229ec63e44118822)))) (q (q (ReplayFast.packedGroup 6 0x2ce01a8fa50286419c09e904702ba047c0418529001242ec052818f0eee1ffc05990b70846323422140b39e3e00d47d2814320ce04f4823815d010614a4004811f217602940c787770ffe1dcc391814d0a0e386c0598b652d9e422c66a86f7026e315478183b51b6d04de1f0840108da10f2059c339006a3e940a19067027a411c0ae80830a52002408f90bb014a063c3ba803b073604dc1d790bf091614fc6df9649030a086c0b98024806b00d485a80b3208e065605a882a82930ec422540b38166419c78f8029012a00d485a8083023e14a40048f110ee61dc43919295267e01bc1cd83e101c904de9908495191902ce78f8029006a42d4021811f0106002409b9047016640a42a890bb061e09cc07083e1243102ce00481650166151485e82450e924884b6284bd098e455485c40b3816205940048cb321763c7c01480950e56493c03790b907c20cec90c4035806a025478f4035810602cc81480350696047c29480091e3e36bc85d855120ce3af43b987710e464a5499f92c900de4c1c85f83e11ca902ce041811f0a52002424c90bd1e3e36bc85d855120ce058c0c787730e4609a499f4083832a0d64004839b04d6047c05983e101060ff47d2835d216a00d478f80e1a67e02546d540b3889a0d62041c35d216a0d640ca839b010642e40a480b31e3e0f0c85f83e701c200ec020835f1f490f9e1ae90b51e3e00bc85c81950736002408f84031f4a4cfc04a83e71b55100e0a48499217a42e41ac8009081a04f482384dd098e26520a4c359032a0f0c814814921710d7e8458f1d0afe4df20a4c35d216a0d640ca839b00120edc78f90b7085203a4b3b847b1f4a1f847818f1d22e2052473e435d86b20ef40ca4149827a052202fce2b0489001e85f83871e3e0024933872300b2017c0038f031092094c6484359a1760d6478f826b00120d7485a96550e4a1dd483380a5023e36bc7d2813d208e05740c7852d08b242f21aed06706ba16cc814435d832a0ecc85b8da71e3d0d6685d81950736020c0048359216a010c1d98f1f216e0d743a580e122c242f4054902911fe4ef21aed0bb1e3e0284004811f028604dc7d2904700524cfc38f872108ae4a54037924f07c242e441585b3015240a40b296c102210d6678f808301c6002408f814306b109ae04180e2832b065485a844f04d642ea1accdaf1f4909ae1af804684930f842244231885e3642113cca3217506560ca80830702089c85b84bb0012386470d868d2b923c7c2c68595217e3c741d389108437386470d858d0435089e0ca80830086346c113856722b1089e70c8e1b0437126cae441958106572a0b9c731013a012403183e1211629349c8885b1f4a430420591eb104218f20b3d35f006a0fbc3e940838956020c85d8167010642ec24590b506be11bc00489611e3e00bcb2a871f0e4247843ea892106b20d7485b80130ae615dc24a896b093a42f428992b72051059e24590b5018e0fac1f691aa8107020c25584468297086c0b94149848a411a041c3e108de002470d848b1e3e42d40178083029242dc98389210fb21ca499f80591f4a027c6ea90ac82930edc2274083a16a3c7c041906681d30ccc214937b267d020e04e844f005e00241cd83b700b242dc39087d51241002604190bb0492419c2a881970492419c04190bb0aa2113c04190bb077a42d41db90b7065a0f0c85f839b023e0924833855100123e9478f809500c2052420a90ad04a203a4859904704a604dc8608ff50e6e03f40b78226829300247d28f1f0052025404190bb0e424a5403783e1089903a685b80091f4a3c7c04a806104a242cc1298167218232443b34099a23612ea004cf1f010642ec07483fd2172103c1f0824920ce026409c904702863fd4056814b023e386470d80fd20524a9c2028499062a42f4856842b098e027c00440e981d2020c85d84470492419c04c81431fea3c7c07e9029010642ec9538499217a4e041e190bf0292094c185831d18aa43043768c91282a42cc78e85ae8293020c85d824920ce02640a18ff51e3e4e041e1839b01fa40a424c842f0272411c202802b00c642b4781809f262503a612490670106154485d4099810642ec1248089a0ce15440cb40838106052412490670a96065a041c14901d242dc2118099086a092483384030a5206541188c8d0112020c0a4824920ce100c0ca823101121bec17a8e1b1c32026407490b704224f7c6b3823b215a4384135841c85cf12a40714231880614a40a480e9216e108c04c84351e3e323405082310107020c03e83e1007e10f485a85ed0ff908c670d8e190492419c04c814908063c7c05086fb05ea03a485b8423009e359c9ef908b046208ec17344038492419c0cb814981d242dc211804f013210d41249067028604e40a58ff5208e3c7c64680a101fa00ac81481490336101420190b5065a0e240319272880b05a424c90bc88070bd478f80a100c6386470d840306060c5485982c721565e0478190e10b3246ea201c03f19aa104c8459299242e08c4173d0ad21c25acc8554149813209248338f1f014204e48238149029603a485b8423009e386470d85410aa642f436c816905ce42d401f8cd50826485c040841d04621c8cbb490aa85cf026412490670272411c0a18ff51e3e150485e85530a5200ac0748435191a42dc17384032172) (q (ReplayFast.packedGroup 6 0x42e401590bb009e40a402c8fa5012a125485e842b02210166205844a809f1274018402b806215840048f1f217e0ebc01a8ff50056028402c871f23c200c432d93ce806300c40069067216e3c7c04880351fea00ac018805f000e42e485b8333009e003483380670012386470d80e92cee34cc7d287e502721ca4823805d2bea02b404f8703215a06ec6e0908b007a34b2018cc8d217600c400390b9216e59dc3f28729006a3fd400495f51e3d017e85b8007217200d47fa8009011242ec78f8c8d0056028402f4089801a0222048c3a72ef642fa041c545089100c60508f1e801b00240068163012e42ec01880a50a5a3e9404190b501360f8471f811f031e1dcc04880b28137026c81480a3093a02ce04b90b7191a001c85c833324ce025c47b90ba8147025c00690bb0a5a029400390b90ffa459204dc0351fea003404b90bb0a5a029400390b908561104ba387fc8107025c00690bb0a5a001c85c800901063c7a04bc097012242dc983809a8123001c85c800d0856058c033849d002240a48b8804b012218f204dc00d02c6001c85c80911daa2cfa04bc00d012e40a401a8ff50156001c85c842b02c6019c0048091241d025e0519047012e12f48f34097893a42dc00390b901363c7c04e80490736025c006842b02c6019c0048a29189614a499c82492709028e78f809d006a3fd4024800721720034215816300ce131c3f6854e81373c7c00390b9001a00d47fa8009009200ac04e8059056a1c7a04bc0351fea047c09597051f49004e0d19606801b42f424a800d191a42f40098d46801b003485e4031806a3fd409580308123027478f400d892a42dc00390b9006a00347fa4013892a42dc00390b9006a3fd41cd800d893259dc04d9028800f001c0488228800f004c7d2800d20ce00d47fa812b0062001c85a80370012028c1f08f1f260e0382048c00d20ce058c0098fa5006a3fd40958031012e00241db849d002240a43a4838d252a14a40b98448802702441fe8012813745cc9e840918026003483380a3076e5c32006c00d1f4a004c1fe85510899004e00990ba80df12f41ef4013800e42d400480130e3e0522009c007216a486c8f0935f00de42da006c06900c2001c85a80351fea002478f809500260d0424a849d217a40a400880ab02da45c4907872508664b24860800d217d004e78f8007216a00d47fa8009216e4c1c5d0871f243647846c88091085e4f3c1104007800e004c7d2405fae1e0162018d0bb013600d47fa803100123c7c02f90b907ca493c070872f191a48ec037c495002242f202fc013217642d40048daf1e3d004601a8ff500121274059400788025234200803f0676002490c80072e1a089a003d0b7007e100471f9299067600d47fa800907360ef41e084ab1e3e42ec1c1802b014249dc02c800700221c7c3fe80a9243604dc0a2902909325702009c33b0012018402f839b07660ef41e090b71e3e2b7485d90bf01424cfc21180070e3e1ff490d8389071e004c64881372052126410d90bc80bf00d47fa800900de017c24a849d217a40a40b693cf22e21c9499f8f1e80df057478f809b024242dc21180351fea00c419d800920d201648d4871f0e421ca490d92950ffe0e2400981372052126485e8187208e05a4093935300de12f41f09354830f0cec85b81210136002401a8ff50062016439487ff08461c7c90d8389002604dc8148499217a124c02780612c1a061c10dc25f0435061e85b8423001200d47fa80310136016438f921b071e013c03090c1192242fc0c3821b855242ca0c3c009006a3fd4018809b00b21ca43ff87231c32386c12882ab215a163438c934f0aee144c4b54137801241a48b88423048a4ef482390bd0b620f5a090c4351919017e24a90bd00be0e6c0909183097a04dc0aed78d217504de01a8ff50012109424e9029063210ec296811120ce3e9409c8e3e82430fe420090bb1f4a026c212811104e640a2088c061006a3fd400480ab02da483a02fcf1f092a0e6c01a8ff500560024823811107c20fe420090bb04e63e9404d9029024e017c0374111a3de0cec8c1902327da3a3c92b837d06f61b4c85d80452d5602ec4e440a39e3e028c85b80351fea0274088871f0e4a486c3ba8121023e04ac7d296732e0a135c85a93070461048622680090a5214f40c781632179044604e80351fea00ac00480590736112a051c0351fea002482380ad0242057478f802b013a028c3b987710e46488402c8111026e4c1a051cf1f013a00d47fa802b208e05740908009031e14a4224839b00b21c8c0514173806a3fd41f083fd1bb23e92051c0a3030e42b2051c0351fea02b40ae875d022212f405190c102e6460485b417382ba018c027843104e1028e004825304be42b405190b2826f12f48aa40a381461f6a059d6792051020eb2a92f507c500d604182e7010614a4004811f006a3e940a1813d20ce411c0ae80b3216a04dc85d80a5031e1dcc3918149acaa3c7a09bc0b3216a00d47d2814320ce04f4823815d029a020c08f85290012386470d8f1f005e02740c787730e4601641cd844b081e1522059c0351f4a050c833813d208e05740a6803b023e020c059840b02923c7c29480091c32386c04e818f0ee61dd4391813721165aec8568d2d0a9104de68e840b1c32386c901822d047e42b4855842f2735) (ReplayFast.packedGroup 6 0x5dc57186f107a60d12068c91f1596034c0bb8ae30cea044c5808a7315ae09a454b80d1154a1be41ac80ed923e05dc57189d5047a288c2fc844f0c4201a41f9834b01da2aea134c17715c62b2c023891f01a62c045398ad704d2044c19989d5033a4ddc15c844f1dd608741d585f8866719d41ae86f906b109a648f8acb01a619d47ed86af0d623f9c1998b0104d20ae41aed577154909a60bb8ae31596247c0698a7315ae3f6c08982bb06b227541348c1d04790d66075862123550cce56580d302ee2b8c7ed86af0d1a0ccc1e989d5068b2a94004cacb2aba002456b43339596034c0bb81131fb61ac47f392e929821eb41d691a282cf0e740b343298b26253a18fc56f149d05960b296c4863b1a5c29d43199d5e244a187c39b1cad0b9e35b8b86851719c4231426b89fe2a8a0edc0d508a6042c0c596712ea105d6067817482ef09ac2548acb123e076c5528ccb1602034454b80d30a5222cc45880b923fa0afca7f817700b109ce259804683b709cc13582e703b62be416986fb09e6139c55d8ad70a4212bc35b8b01008e271433e925d15d5076e173841903b65084580828b2e5e2a5a173c69d05530aa448f42e186a2011a0edce1f05c2076c0518c0e85c31414b4141db95f2303c026968082eb05d425882a882eb2b8c4ea817f055255dc0ba81db16021a0c56b42a993aa2bfc06782a9056b02e49c442b1819e13c4a8242a993aa350c54b428b850e12c479240d181a206245718c2b04d712c457f40d181a209ac139c4a9159509ae1358ad709ce12c4a648afe81a30344565930b0f9621647568271895a2bfa135c51f04e2524c4ea40d185c21a142378ae302260624372850f0a222b5c232826b04e22754068937f26165a4449a87c90f9a0fb43b288250a562aea138c50107a23a3a135d631101509a63d6964a84931adc145962a848b19dc9bc423f930a4a5cb0742319d821832114c7b91601026604c819c844f248c48f4221837e10dca88421d8d62402a10dc50910e9085679786b11e6507c6069932b26e1079668882df181507866a281ad9d620e84751418f96b23224537873f0ed1061e13a855a82e73b2c05d416994d6292c1e48a2e82c7265c4db415d808221020a4c2e5128104ee09d91d3073105164ef8c61139504ee1cc915b068a168a09bc5690b4504ae54e8f36824f1a6cb0a41218cee521a088cb0914ea07145494029921a00a2074c701214503865f1837308e902ce160809a814719dc578409b83ba001a04bc50d05aa01ec2a3894c812b207cb558d4b008a357a048c81f0766352a044c10b24710176308805985be2b0a014c927037e246a00ac1d1002a2d2c1628028802b016438b801480b3106400a402984ee2af42fb8aea802b09dc3d981d10e020b1484b4011aa3a33aa004c93905de149437a86ed25662202000c0590bd600c4259867707360a1c5028735000e005400480b90b26341c2d68089012200a47d38ed91f6a2cf40089227004a1c7c013804100ba12ac00080d3159902460048059000e12cc2f580b91a0e16ac78181fb04a63d12044c059140a00c40048593039606a4107402980b2281401885eb0012164c0e580b909662a240038d070b5600a47968f45042a094c79740298012016400384b30bd602e468385ab140a00c42c981cb050e0e6c04490d304a6192c8658ccb063e1eca008c69b03563afc8b44009802a0164003828707363d0c00880091f76022486840158e6a01640188a050d3619dc01e8e99043a474c86195dd056500260088f4300b200c400382870ae60e6c0d48d7715723eec87d8029265e4df438f87212216489c3ea81e503c200541ad83e1291a0964004401181221cd40188677002206b40d595dc80230164502803100220734554821c802301640488f030e6a00c40dc81cf04ee00f402084ab201e145cb1782d3099e0c7420880108123016478182510559022669d932e80b329dc01893fd034e2ae40dc80590b3a188425584af0019016601893fd034e097412d8255049e12cc1588aa901ee00f402081cd0956016405c8cb513762d6406980011ff608547ff40599f763d0c87990df21a2445480792fb11e2047c6dd82c70e56416c40b811d093212f428e91128063391c05d84b315fe29dc02c8e47017612cc0448637099a00c413b82511b3500c62598e470176022426686930c6e3b5c018825b0dd100c62598e470176133436386f50b4a21ec16280308113022402fced704ba017a044c253049e21c202fc05f01123d8c0fe90a88113080c0ff8f1a80bf439c79a8201213501662598e47017600cc85886310ace304c57f8f1d03e218dc2668cef0589013e0198892806b1b543638b2f065100c655c81ee805700cc6a0401196a6003608992e280135a145ca4007801a0e6c78f8031000e42e400483b7076642ec85a80a12caa1ca43ff956a801b00d485e802b216a3c7c018800d20ce002400891710e4a595498890ba806b1254018402b806a3fd478f8031000e42e4004802b2176125424e90bd205202ac0b692408057112c70d8e19006201647d28007217200ac42d90c1085a003483380351fea101c204804f2052129425190bd09b2113c294854300be411c09d945a80bf02b40938518809f00c402c8fa5000e42e4015885b218210b40278d472179013e78f8095022100ae78f8031000e))) (q (ReplayFast.packedGroup 6 0x5d2118cdd3032d078e337863104f619ac019814311ea09e40129635095a19e48ae81e3063a08c20a1c4a92186065c33586c90d8e19e40cd8303062a12b413c82a5006611742558143091a1184b0f834304c22c8c15642618d921b1c13d827900660a9c24c826113e22ab4223822d04b204b475a89c915e9050e15286790d921b1c335819b062a09e4255830304f619bc01981431bce091c12a82ad089e2a6c24e84991d1e0f6c24242a5863612b4162428b8172194a0f1c2a5052e0c8a0d7c9c9221d054e446804680fb04b44e48447214e3d7c86381f301a1007e25681528007149c13d80f70d360adc1278003003219ec5328255242a09ec93a84ad020e03dc34d801f14a201f41b9804701a2213412a81af125e015415a934d1da628245a541af937600a4a8483d6831f310c023407d869604b44e4818e803f0064019801f06e60b9c2c89724803f007c7e38633155900c661a80468007008407b80192b56000c1e081af00621a6c23480f7158e12ac1e083bd035e19ec1a587390516299426b84d5095e044c25980f704f6006434d82eb056e09540f6824f00fa106c14485e50c4234040f1882e851719ec0e6c11914c906be00c801f03aa19ec0108019003e19dc2ca876c82a703dc13d8b6e819319dc51380c88003054c17686f526a20a2c000927b051e094c959850f096612ac0d7812503ce02ec5a98cf102e2044c97941af85da1bd49a8825d04a6065c19286d50b4619bc22d41538516000425982c502a606bc34a86b50cee0734aeb85a30c421b1c31786eb095602ec292811d0226066c98b94272355073625982c502a61a545bb82e304ba126437741af806617443188c1305c5054e00084b305b2054c31882570399054e01885e30956044c0a98da9035e00449a28a44839b00cc5774153aa4a1ecc0a99153154d000617884ab000219bc25981cd0dea4acc24c875a839b06e40e68113065200341b8d545299206ba194c1132a4a4b8a0e6c56b039a0b14554400185160ca4255800112fe12cc0dc827f0f5e21841b8839381721a921b8c1b9137632d44b38cd68003073413b84b3008200f40dc82c50002178c1dd83c328b21ecc86c8fff21b643747d689bb02cf034c0b34363abba457a194c28b0d6a19dc0dc84b30d2a0d8c0119567072655448e98329082a093c153829506e2596c25583db28de14d4210441589660d8c8e9863100660ca401181b90d2a0dc420a86ef09560964089946f083a08d42129459081a4b8a212c2c5084351640ce94271fb640147ff82f717e910761298246882b12cc24c95ae86e34d4412c81cf051f4acc37a86b50cee0b4413a8631048e0a3c19243638d6a19dcaeb86952186009433981a72c2a0adc25092b2851712cc14583c10061054e3d9881522a6054c5128b1885170dc41b190c30d6a1a6c33b859b0b3216545218673034e000416286f505da0a2a206cc5b2c7e14d4a9244099b0a361c36c440596763792201c1a70dc51006a758029030227020fac1f52d4d0ff607192491c8a5004026915087ef252ca5443f3ae36033c06989ee80fb01f403f80330ef50fc6271897a87db308c47943e7830253d21abc4f3038618a41ab858887cb500492443e38812111a1ebc90b125a26b42f389b887a30f649f143b984b6093c19043b58fce31721d9c45f11f248fc26f43b183fa427a1d7c2532dc10e7676b80d0871b06741c68046871f4e9479f438d9022286a1c4c35508f90df6256811286bf03541aec1c3050a161c23f87ac86b3454c97186bb04c606e43e0961d04850d160e180d08667188c9e242b580aa3c62154d0e101a109c62838c1e84d306e406393c3017508ce5689095095618320bbc02904fd03460ba8009165203420bac009055104be00489d502ee2b8c0978181123d04be06880c70502002406880e30f5e218411981750f5e1eb400489d502ee2b8c27883fb15fe04bc3c486ba825f03b437c80d1018e00244ea817715c613c43b5812f05a218c4b71826884670344063800913aa05dc57184f10f5a1dac0978107026a1ebc430882502ea2aec11983f10a66143c9f6826982162b5a119c1b9001227540bb8ae309e24b8a0bac00913aa05dc57184f101a2031c8d58e1f0cf203b4284857d160218cc168804d23fe3ab457f40ed80122a94076891e801305dc00483f701a2031cb4191aa80130344063817715c605d454b891f05021ebc430913315fe08cc5528009095a2b2a004c91f02ee2b8c0ba8a9701a2031c14087af10c244cc57f867509da09a4aae8ad70d6e4544543846f0f4a4aa40048af907722c02134c175152e034406386f9154a1154138417581a2031c0bb8ae3050247043e4817515fe09a437c86f1154a2c04aff8189123d09a60ba8aff0cea0344063817704d22b2c089955b15ae1adc8a88271981e46aa134c27102eb034406382b481db05d44ea40d181a209c4076817707ee09a405c8a9724a652c43c481b9017509a66d486a50f1208f642b877f017503b606880ed047a2bfc05c86a510ae47043c7827f03724f0c5758a09012e0aa211ec4ad01a103b60688271152e03442f88aeb122e4f0a068c0d115fe05dc5658113147d03462598acb02ee2b8c33a8113123e034c068818903022a944ea86f906b2556c56b40d1923e2b2c068823d04d203b456b4269845e275211ec68d1596) (q (ReplayFast.packedGroup 6 0x3dc1158099053248fc03d809300063b7a115c6330a1201e401986790e6a457c674830104ae2b4a0dbc09d028e007c07984ad00f2013c254869b08ba19e418d850906ea06dc39a8a0527d506de319869b1d4e0bfc5c593ea8133092c7538310803f051c07984ad009e12a422e801f0da618cc24683e3058a2134807910f1e86328c07e902f093a00c200fc14701e612b402784a908ba007cb6d93bf01320fec78793ff04c20b14839907d0afe418200fc4870066027403c84ad0d36117433c81b7049600fc11586bd003e4faa115d5e90db106de01980f30cf208dc91f81b70c761b620dbc09d01e600fc0a38079095212b434d845d0cf21af493a922f27d60dfc07b840b00f608ac0db8495049e176a0dbc0790d7a49d453c81b6845717242e5822a846f093456d41b78d36176c24e828b2cad06c650a96da813b03cc256860b009e12a407984ad00f21a6c019845d0cf202742848633277e11840db927519d215c40da81b115b6090c4a6840b073208ac188830d05c508ae1628f1d071906de07984ad017e1e5a04ec04f095203cc25680790d36117433c80bf088e1e5c93a809d067a15dc5ed96db0c9644b41fd89c8813b013c07980790d3600cc22e867924ea0cf4b6d848d111a1b4c6e6809c834b111c0a9404f834a013c31986bf01e601e422e8679036e48bca7884a9088e051c0a941b781e6013c2568633034a181402384a91b9e31ca0d2c67908ba1a6c03c80f3009e1afc93a81cd095a188431984a9093a1b1c9288e93036e125406381a5242e08ac2e1839c845718cc30280bf1dae4e2456c8ae5160614444e641cd9b9a47342ea8570834b117434d8079095a03cc02786210d7e18cc93a84a90cf2373424e8e93036e595c15b81a50ade0e620d2c1a5004a036c1fd87bb139208dc67841b78cf2373400d80dd007615c41fd87bb0baa27246789657056e08dc0d2c25709a5013e03c81a524ea013c019867909121b640d796570d3601e4019829a835f00cc60941a581e612b4753404f8916013c07b803309d21424a02818d01bd063e22381ae809f051c25480f701e612b403c845d0cf2037424e8499034a013c0db8adf2b1602fc2238f57111a192c5ed818e836f1cd48f88092809f127403c869b0cf2013c03d91f713fe2dfc02341a581ba142c07b80f300f21a6c22e86790d6e2d845cf84d927da0d1c9a481b515b506362848d24828f08ac079c0f309560694318818d01ee051c0db418d806618c403c80f3034a063434d81cd090e41fc14dcc1305170c2415b41cd8956069431881b7895a51ca0d2c07901e649d42ca8569036e069447c81cd039506de2ca8474834b063425584ad058a01e407992750b2a163c22e81210c621a6c019867917d612249ea82ff056e0954945864f061e011a0c6c4ab00f203cc93a856b0ad212b453f871c82372f640b1910881e71cd425484ad0236024c02680f316ba18ec96f81438c7e0764754411b823612ac02686b70c6212b41ee860d2629046e254804d0d6e12b42d383db0e6a0a1c049829b05321fa445780f3110a0cd412b8877034a01ca079c735012603bc541863f05361fa403386b70d6a0a1c3ef80ab058a0c1c0ec92a1246210ac293893c813b15c46ee801b121d01e625680f3013a19bc31885a30b3a178c0dc80790952117408d96db018e511cb1f89e12355046e079809d0cde18c42d184ab0b3a50a42f181b900f212a40a1827b09f6037c08d807f28b2111c0db40f3895a12ac03c809d095209ec335869b08ba19e414596db138603cc0c6812d0569063607980790516117404e96db04f619e4335869b1386047c2548143054a0a5c16293b505ea187c307884d1392223484390a71ebe063481d40f380f20a2c0a1827904f6117404e96db01ba009406384a9093a1254a468e93072e182c05f938901e60b14959844713921334325912c81e73b6c0b1910a80f3027413d827900f203ca145c28b063a09e40ea803d10a602742548143050e084402382e7052e183c426844713921cea091c12302d10c7604e84a9008e0b9c14a82c50c1e0c6e426807c85cf183c6eb407980f24efc01280df0682562a11bd3ff248503ce04e814304f609e43378079277e009406f955112b20f54b12409d828609ec13c866b046e582c012814706ca0ce41b084a905ce12b44a7812d088e183c15289c9109a0a5c14a82931ebe44a488b9121210e40ec863809d00ce10a407f80f285cf12b411b827904f60094335814709520d8419c8365056b0b14152c4470c1e30d42bb82a503c509860238bfb19c231eca5c89aa846f050c13d8033095201e4021804506de00fc59286d3095a0f8c0ad83fb022a06de4e4887914dd050e0a18079036e00fc11b41b7828601e40db84ad0cde50a42558605017e12a422e82610da65374144807d033509860a1807900662c9411b407980661174319807906ea010444941b78956050c256866f285200cc11b803f04c206dc749860f054b07b479542618952065a11bc143095219bca1493f5003a117411b848d018e037471387bb235508de28581968463183c1d441438952050a0f1c0bf0c0a3ada0a1c19b0cd6050c118826103c612b43358033028633a42558447054a08dc096860f035f21340d742a58066050c13082eb0641098625681e304f209ec0128295062e253c255860f1dae) (ReplayFast.packedGroup 6 0x325a012c4ab0952122c015807f088e00cc22e89fb01b612b4001860d004a3a6443682c107510096001848b095a12ac012886d095612a403a848b00fe111c22e80db095a007c0018679004a1834446849b1f0246f4096804e804b01d406d84ad08ba00cc01589fb0956000c33c8a7d0b3a009413e95950c190266001803308ba19e434b8ecf04fa06ac5ba407f889e374203ec48b095212ac015845d00ea12b400f80030cf20b0c057960121d23cdc02383ab074243bc8758449093612547c087412b1501d6015801f0956000c22e84a909161adc32f8ef711760cd435b811f070e127424a918113321fa4028958b02ca11243b088e70e5a0f32015c4ad005604f406d80dd0956000c22e8679007601d434b93e90e6a3b3c13e81ab036a2a6456d863110da264c03e823080eb01f42558075008d01f625489da80eb12ac03a860d00760ea203ac48b005500ee00182c080571174b6d802b06d2118400e80210956000c33c803b0d2e473c4c9403b80ea12ac254802b08c200cc22e96db06d201fc25680032c1a181405f803b027209d407b824a8077111c4978ca3007501d622e96db00560da44a7402b895601fc22e96db095a12a4001960d0cf2026403e807506fe111c01581cb0b32165406082c10e6a2c44018402b8c6200cc01582430272095c47e40758006583403f809900fa1174b6d850b095a00cc03a94dd164a03de12086c704ae0a7203ec45d2db6142c25684a9003e12ac00180330cf203dc1bf860f109a5374127807c81ef0b0439a84470c620c54180815b1f9208d465180bb013b43bc0a489be813301fc28584ad095619e43198535240a026475383148133117474e807b0a6a18cc0198dfb106501fe00184ab006601fc00180af095a0b0c254801f05e6580473a809d0132066c902409d895a12a400f86fd11e90266285845d095212ac01981b115d101fe28584ad015e0b0c254845d2db60d2cb06846106d23c3c574806902723f240238979134613bc3fa4079873224c200fc4ad003d010e67381dd1745007e00186930066007c42280ae803f1a4c35a800308ba19e400f80430e7a3a7454c916904d5010e00f850b023e12a425580030066117402182c300f2113c03f89c907b6046c884895d01325b6c87c811725be0cbc82c8fb913fa3cfc5ea8a6d092a443204cc48b0a16263c3be407f8c6601ec9788dd106ca0f7a03cc01f00f212a42558447240a28844ac4079803e010c28584a90956000c03f89c907b60b0c83c8079023501fe902848b1ba101e68848bd3031233c2021c01f0a1612a425580030cf209142be84471392213401dc60f0582443a00fc4a90d6a12ac019801f0dea33a4223800308ba1ad4019801f0dea33a42558bb307b601e400d801904fa19e4254803b05822724884900b02d2033c0b1403ba8fa007400d80330086010401d8aab0ae216f4677407980060b0435a8033003e1bd467484a909562ecc08c83db032e2724223807f20b2442404c81231f71007e001801f022a12a49ff819d058602d403c401f89524ffc0ce800305865a6400f809d095212ac04c86330319027600f84a927fe067400182c3095611741ba8098803f1a4c35a8679003e19bcb6484a900060b0c00f969929f64ffc0ce8fdb013a03dc0678ded12ae01fc8bc8c5b1a2903de16189091f9202c605e80f8813b300c4fc8a0f05b61ea43d390710372188412b8ada803f5a6425493ff033a000c16184ab013a007c3f38ae7095212ac1ef844f2321007e9ff819d05860f6c00f907712ba4d8c57d409d89561ad448085770952000c161819d27fe316c04c8633013a10d403c8dcf1761027635a86792b2a2404254969929f60b0c0ce93ff20f202742058dcf1806490c52a409d8a1253ec428876b2a6a4efc03480c7248604d452a4099888e272483c40798e7e3f6a027c4cd0c960b0458e403d9bee092a00fc2c3033a02bc0b193ff20ed000e255867908ba1a6c03c80f30006007c256803d017e182c3cb403d929e377200fc00301e612b403c869b0066117433c801f24ea013c04e80270952011402094df29ba00f41ba96db13fe1b4c04c84470c1e011c1d4888d093a0adc182921c81330b140ce96570932516c601860f109a026487d409d88ba19e400f80f30d3635d4001404f88ba01e433c801f245e000c079804f0a12371c22e869b01e6007c03c867924ea16ec02785090a0607340d240999e863eec889910b20b631b4557404f803e19e434d800308ba45a407994dd03a9007e001801f095a03cc02786b70cce1a6c39a80990532206a04cc60f0bb9013e36086670d36117424687352dca35a42ee401f8d821adc35a828708ba0e1c1cb91812c0a007c254848d0a4e221424e8dc3245a1fa44cc8735127a0cd421580b116ba18ec92c863f254248c200fc45d00061b04a6e80f306fe1adc8c083870d6a0a1c25485271b9e12743f489990fbe24f4055806702da10ac5ae863b081618fc9089230800712ac07984ad00f2117402784a9013a051c00f80032db64efc24686c124ea0fec0c783fb06360a7c42689c90131000e00f8147013a013c25480f3095a01e40db8003025a3a9c93a884d13920264223829f221d026653c861f203a3d7c81d80fd1375000e04e81b703d6051c00f803300f2013c25480f3095a117433c85090c660dd4230857d004a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce2588cd9132a1bc43448cc10266056c5f34133998226540a08cc915ae05242568c9319b2021c099956d14920d440928c6682b70f4cabf4149aafe11bc0a34141895a05040a3c4b10225050604381410bea03420a0ccd9095a324c04383550ae6262c4188b410ede299c524835f01a104665d38be6810f3364043827319ad021e0438119008d048ea638c928233046409181358dea1ad40928cc9132a2b5c015959f29922d0484c8c92823312bc0968c67198213bc0dc8c3b25c5021e35a8087008e04649a386f3028204d405d81b925dd0506633876f0c5a2d0425a8271027b324ca638a48823304f408c876e827b319c66084ef25c606e405d81359992541c0764087810e33245f380c10be202e400f8c93298e0b245244087808e517466684190cfe1a7c42b91c104fe06e4043811881833324060811a82472924a6384ab1925046e5a096ed1991046600080ae810f021c05d856907be48a208bcce9146d025e04b87c7132103de05d954113ba05ca067c0d323d9030605c85f0817b3e2469b8217212d0276690924881331274880408f83023f6a046d1d31c8a0f42043cb1f017501fe2548cb52e02500c0c982d30a0e1bec25484af137632d4023955b19ae573c747970d020e589c03f975105b2079c1318275049e2bfc5ac80550b9e088203fc50f03261bec03f92b305025d4468887a505b21b7c95481e7059e2bfc4dd940303260b4c28384a9095e32d4023955b00aa335cae7970d04ea094cb138ee116b2085c78d407f9776332c5f88d1080fb01ecb1740758bd24802032c0c7012d002e032800b08321a92032c8570f1e3a12027c0e30cf25b22005c07d118e013c00588bc809f013c031c1bf01a1013e027806184ca0342027c08700c2019410f8795232e0a1406788948017002c0318099009e227c0698882809f002c03a804f00c622ac04c80c71d0a1ef48cb878f1996228447586f10d12220c17d807f0436228c9c5889680c701d4475808f00c6023425b88dc811b026466580cf1121018e047806300c20274665808d1939027603a806300c2023446b408f80ea013c731876325523a12027c00b00fa018c02788991d0a1efc3b582b1111501d603e8075118d02360be8e8480eb018c0328075010e398c3b192a922f5021e00588a680eb23ac005807d00c6018403a8899118a3a143df876b1d1212dc460407580c601948bd87bf0ed623ac005806300c2229c46d8e89096e234a005c8eb00fa12c4005406781a63272005c0670016018c0468075010e5c82046c00b116e018c032808c80eb01d4033408da35a06fc456407585be01d2043c8b9116e0624443407580c60194166878f0f92424c004406780ce002c45f806300ca4d8445a40678dce02f403a800b00ce02747c586f10d121ad433a806300ca24dc256811304464f3481e808728aa5cb41ef408780ca018c7c5893726ae413434486b50cea3be4032806320963e2c043808f011a51540e9918107be0a5c8278b8328de193499940bd80ce1a2435a86750a4a51541ef82f12e590276378868912c901d603386e709ae130a033c6f10d12018c033806500ea25948284075813a1bc435a8675027e050403a86d8813b1bc4344806700c201944b28fa88017045c37380c1017a018403380651f52002c12b8fbc8017019c05e8061018204647e080f7013a1f0c8f38f87022e3efc005808f011a018c36f84ad1196236446788d705b6114c07a91410e9d046606080bd00ce018403282591f5103de060806700c202f453380651f52095c07b8fbc817b027406080bd09863e2a05ec09d04b2095c261811729560274060806300ce01847ca8f971f1e1b7c25680bc822f0274060811707b61a34033806100ca3ea429386f112c9045e5338526813b12b4089809d11ca14d4033806511bd03de07b88c6813b0b5433a84ad0226027437882231e2503de16f88ec817b236405e88d6813b027446d40c180f6030204ec09d04e50306031806511b6233427788e50c4a39c204ec8cd087213bc031806700c2019446388ed11ca18948bd83f50fee1efa03ec07d096223aa03ec07d11d6027406084ad11a503060338063017b392c40987c11d09027644784ad11a2034c04ccec71d0901f603e88ea80ff13c4277889a80fb01f4031806511b6229c47284f11ce2189c31288bd14f6233203ec2d30df219d4789807586fa088a027c8cb19962312015c5730056084401dc69d002900ae2bc80b92dd90096019850b005600942549537009e00ac2858033004a056403d84ab08ba5b6c0aa84a9095a007c0018679007601d43188567088e1cd418a8ecf0606026405e807d13921df404e407d817608b42cc8419107101d6015850b00660094255804f0d2e056403d845d2db612a400f800303623f1c1d9834301f2149c5b3403b895a00ea027c4ad00060b04027802b0a1600cc01284ab02aa12b4001867900ea18c4306873524ee0c540f78f0301a101d6285802508ba12ac015803302b201ec0d88343095212b400f84471d72078a027c0250056142c01984a92a6d009624584ab00ea12b400f80030cf201f41798025251618c4027407d891612a425584ad000601f401286330c62111c027c86d058208c2012c0750056142c24584a9006612ac22e89fb01b612b4001867900fe111c01293e91d9e026413e831114fa) (q (ReplayFast.packedGroup 6 0x1d436786d10d8a1b340d281b51cd63a8c758802f065a01b410380051b7208b471a809d0e425e7a116c0750cee1b4436680f1834e0954054caad03a1027603a8e6b013e3ac471a81f7280e3b3412c8e4d1a7a4cc414380a901f101b603a8e6b013e19dc33c96e5013a038c71a92490422047cbcf80a90e424cc494a8e4d00da08b46b6400580ea39ac04f80fd2bea1c7c8f08005050e03c2002ceb104d200149fe8e34800b03f403a8e6b013e57d438f91e1015607dc0028deb1d9a097c74842698cb219540f0d4c504ba17720dac3c3031906960c683c31a890636023971103c209a4b8880750cee1b4436682711a8a39ac024809f03a2253c10883990b4e125424e8ec91b7205b40da85d31c6a07dc0c6842b1d765c3412c8246831b06946bf818c836b05b403a8e6b013e012436786590caa1b4436286cd1d9a17642198251036a081c8b880fd279d09c633b8675109909b602280750cee1b4433c86cd03a2253c7118383081600f2134c6770cea34bc13483311cfd09a603a8e53040603420d6c269035909ae017802d1c0907860f0826984d23a5c69c4269873e0e9c69a425180821c3a126c6cf0da21b143668d451bde040407f82070b6636e2088c5dd0bc901d6127865900ea044424e8a3a84174ad46b14111849e044410580750caa197415983052df90446126820b049e0442126c2750417094403a86c52c9e19d410582bd1ce619dcb0085f117f9082e32a865d0cea0944127961480eb19dc33a86070cee19d42f2820b00ea09d433b867513e5082e33b86750bca0b1473f4075849a19e409a84190c963b3472680751a0619dc67b8679026a3c9c20c85f10726215c416971f18fe082c30884190c2e17c41c98857105a16140dc9323069620f42af8c3284172f0453140758832393433c81350cee19d410586390c2233fc2f8839310ae20b403a8174841719fc33b8cf90be21064b7682871c9a093c71a88e1041509869d78008822319d433b81d10cf20b046978dfd000e1c04088802903e615e46158ac4812f031c04b425783ba026c3588ff684a7373c9024245a8b209a41364241857e05c416f86a28457044c929415b84461bec0d982710ab631540ad414585aa0b2a09ac69d026a017c0a2820d81c60b140ce810d122905160a2812480572cdc0158ca483cf54440684145826a05140cbc113017205720a2c13500be044c0a28165817214d432180ba828b0e4c42b80b9107e4fd41648580826b04941788db0824b017c05740e981a2328c5e690dc817b3e2405e880d1f5902fe0e880e880bf0bbc092805f017e091434e813505820c9a09ac275017d049637a805f017e1a544b282ed051d02fe02f8241017e04940a2972f026a044c20c815d86e236a20a2c24100be02fc0928145026b0cfc0ae8134828b10640a284190d4a215c8e081651b52303c13081bf0455059620c82571b5104d631790950a1208341b983b481872cdc5d489e6817f017c05d808783721064a2c405f826a13dc349805f0dea021c05f8a010d3a0bbc14e40bf8482017c05f81350a1a0b4c174819702aa0474061816513a21fca0cbc24100be0b4c28682e9032e031c0438579017e017c120841905a61bd435a956f0a5e36a49468b96832f017c05f813501b60596089828a826b02fc043857900be090437a82ef083204d40b88d9b0d261bac2878259004a044c0cb81652b764c3a0cbd4330a61059665d8c6b133633742658c9c826b0bbc043884300bd045e11a812c817f148c02f408780be0b4c37a9351010e064c1464087817e017c959935104b2021c34e82530c924c3c303812d089a253cb8384951ead02fe043839310be209442b91c12566143c02f935105a61bd43c6828d022605c429840878726217c412885723824acc287805f0482009427b878d010e05c429884e50269021e9a882ed0dea094c0f3405f80be106478280870af22d1c2558116810f0e4c42b91c126a2094c37a82ed017e090436d805f0736021c0cb832505a21e34a859588822f1a7457991c2817f12bc02fc05f022e1ad437a82d119d205949a885791e0a1a7405f8a5b1752329208bc24102ca4d442bc86b50dea017c16881171e0a1a7405f83fb037209aa0b2cf052d7e05941fd844b129e0e646e38f5682cb017c14d81650a9a113c4f196d682cb017c14d869d054a4acc2a08164854b017c78286b5054a47bc1cc91590d261d643678f80854b5afc2bb869d058230d214dc05f05a21bd4146c2530519017e78285771542017c2bc8f0528b22d1c4e09643005105de2bc869d0992281a02fd6bf048202e41c992b326a2215c42f863723822094b9796f7032e074428781770932017c560896329d610042984117822e21ca145c41917d109ae6d494b112a62eaa130c6271349095ea58886a84831bd44b7408d89fa117c0464237822605060e2814084631ad4a8b422b93ca2ea459a42238a0a013405142218d720bf417c822502c217ca10fc19305a62e640aa929b12d1002e0058d708437002c3c2421780161d9a0f5c00b1859078e0058d6483a7002c28a41cd80164c4a00bc00b002d06de0058702836b002c31e41b18016209a0d2c00b066d063e0058868831b002c8f2417d990a08245964169a0a6432c16390d682cb000c25d4163a7fa304a0adc631009a25ca0a4c3910d8e5aaa0a0c62b25c5) (ReplayFast.packedGroup 6 0x38747188423054205bc5b1409d873638d42d3809d1c42595438f921b05420e54712409d8cee19e40c295db2e0e3894714807b264a039c3f2809f1af901b601380750cee004c01680050cea399471d8e151ca601b4735860f013a0f0472c409f8e5257d204ec5a700ea19d41ca8e5d05421f8c8fa82c1050e4fea013c013000a01d433b8675013e07440d48d770422388c0138045013a02847328d2b1c2a357472c806d1bca0fbc1d58e6b1666011c1dd8e5c8143027404f81a91c460114013867703a208446bb8013000a19d4050820303ee38b46ab8e211c6a37941f7860f16660eec71240a1800a027c6bb809d0352388c02280270cee0744108802d002619d469f8d231a2634d40368de507de35143998b330c1e1ffc69c839b271a16fc6a4409f8cea004c0ba802f805e027c68f81f71be5027e0fe8904805f01d46958df903e63852016c01300ea19dc33a86070bca35147358e3503ee05d2009c0750cee1b4433a86cd0026181c2f282551a8a39ac016802f1c16090c0fe8a86805f01d433b86d10d9a069c054402d8cee08440e880751cd6382c1098e4c802719dc017802d03a2004c68f805b81a2014e50487808027027c01780a1005a004c002805b00a5028600286770cea0e6c307971880b719dc0e885a700b617047618eb11c1607f4717405b808e196432a83c10bad014e33a8677005e00b400a82f503a2004c04f85a7000a016c2e0860f00a60e6c0788eaa80b75c641e2804680a7069403a80052a02169c33b86590caa19d42eb860f0736014c7598ea51c1a0a840c880fe80a7109c06881fd1c0e38141508e0904361f8c93387a3103a1ff41378645271a1c6431683eb0a2605e4979402f8026027c2e38d4501a207f41168e0a805b0844009809f0b4e001433b8675005a35142e0860f1a920f0469f839b1a72108c0538d350542086c3f192670f4620743fe826f0c8a19049c687190c4a0fac289817b25e500b6009802d01a207f41168e06805b004c04f85a7000a01d436886cd005e17047619719008e0f14088824b1c16576c01680ff00b63aea017c2110026169c00286770cb2195433a85d70c1e0e6c05080f100a63a9401782a10fba1f9494a87291bca03fc6b784031c19014e2118075000a540400985a70d9e19dc36886c50d9a03440fe80531bfa39dc20182511c1235840b3840880a7084433a82c1084619dc14c829f00a636746d6840304a238246a881671ae5014e33b80531c023a0c201820a80a701240b581d3042e086c02983e106560f6474d40f180ea540433a8ec51d3e086c73c82c105320a7c745816b1b65028603a86d10d9a04442bd405b83224c92009c09f000a01d436886cd1cd639942e38e5d01e215ec03a80050b4e027c6958e6b0b8e39742e08e6f1cca052c6ae80f11bf219dc33a80150e0204b41f0805b01423964aed8e61264a09543ee8e3b2502004a050c0a10542499c3fe8afc80b701d4695802d000a399472e83a5008e02842d383c11cb20cb415087dd0fca1f54394835b0382016a0a5c0751cd639940788df9074a011c36786770da219d4366806904960054380812d0782107a078c0750cee19d4088870f0806074472c80271aba0844202409f80ea19dc36886cd01e201d404f8d2b0cea37e4100817482230114387409f813e080c04e409f80ea19dc36886cd01a207fc0788d1e813b19d40ba4005800a19dc33a884d076e00142f186770cb2195433a809d0bae179204ec3b704ba00142f186770cb2195433a8110800b001403a809d013e0e6c1db83bd078606947518d451cd6382c75880ff0e3e486c6c8843104be3b3207fc1fd2cdd027e023809d000a01d436786770da21b1433a86cd013e05843078e6b1c1637bc0fe802d029606b40c6818f2d76015c07f82071cfe367c6dc418f8b4e1c7c913970b04b638d20c6cdef00ea39ac24a91ef093a3b2475d8db90a36096c21580ff03d638d20a5c0751cd607f433b867906f6102c12683e1029635b20b0c6770cea183c6a2409d813a196432a8161076e0f0c0f04161ae2239fc03a86d10d8a19d46bd809f8cea19e42a884ba813b063404f97131d223b240b0844500ea39ac6a280051c1607f42a88def013a47bc24e8ebb1b7210ac0c7409d9bde35140028e0b005a02720b0c0050d8a027cb898d451c1600b474880751cd61b442a883251bde0bdc0da809d9d6202740b041b58cf22f7433b915b076e3a8c023835113062f3a04fc44f0d8a19540c686eb0c96001433b86750736181c03a8d451cd6382c7488ec91d9a027c0fe802d02de10cc0e6418d800a01d40c681a52e263a8c6a28e6b1c16027c0fe81b50a9a1514226839b07c2016c3909295272635b4b448ebb076e21bc75841b5ae2635140028e0b1d2206340d28def092a05860b080751cd607f404f8eb1035a016c0e6872708621e8c766875f04b239320d2c26b1a6a00e468f418d8cee19d48ad818d077e18120c6c00500ea35147358e0b1d223ac404f81fd005a02742a685450736113402d83e108161c846b69295272502766a2802d00ea39ac0fe86cf0cee1b4436286790d9a37bc0b0809d08523aecaed833b07f235b468681e9040d02766a280751cd6027c12681e2800b09b4002406d80ea07ec0fc8d2a800b001403685e30cee19d413485e480db0014b7f818c800b06341db818d0736))) (q (ReplayFast.packedGroup 6 0x12ac03d83cb0b1504b618383050285028e0dc86b50a6a028c0968093060e0c1412d81d90c7e099c32585ff25b904b635b83da814701f422388e704fe1ebc43080a304920ae41c989c881471af41698307060a076431f828d04cd01f6283807d01461bec0d988ef02b61cd4182831880fb12bc01284b100fa0b4c28381930df60644096837b1376213430789451c8643ec3a8818680934b8c0dc8048839b15645b041c181aa5d4203bc07b006618cc01e824b00ee500454d41b58006329208bc6330a0a045a0d6c1f701a1019613f828103720192002c005043d06ae0028230835300141fe41a5800a0d8a0c8c00510fd03ae00280ea831f0014aee418d800a0bfa0c2c0051731060e0028a0a82f700142be4179800a0aaa0bbc0050ba905d6002849e82e70014588416f800a57e20b3c0052d8d0586002915082bb00149e64159800a575a0a5c005256104f6002926c82670014b094129800a5722091c00524c9046e002947c823300141884117800a45d2088c00522d1043e00286d881ff001433940fd800a19b443240f7a97a2c9a076c0470b3a2d542b485670731028600281cf0c1a06acace407580ea106409281b92b6a4a7a03ac02b017601d405080c382e6291c56840a1805602ec03a853508320284089815c8153551441f40a1800a02bc1698125017618bc20c8b9903262dc4334865f0cce19ac004891d0696203c38893d926ae500c0498709092a097c79388350bc101d601580bb00ea42543858ad0813b04945d48a6913ee298c538863925cd01d603a8b81005601d420c9529013a049435288570f1e08ac5d4882314e1027605d84190d4a215c8e080af04460344a8880c280eb03445c8802b0832049405d95290d021a7c42b878f238202bc65b9511166e088c411822a805f13fc004402b8be2009e5d68027008e00bc03a857900be00ac5d789ad185632a2015c57900be028442b91c101120b4c33e802b1302249c70189710a1a3b4473481130326106404e89a68057017c2bc80a110ae033c015407589521a745038579005e01d4004805f0142215c0548cff0a22481a054d1c104fe1e3c6718b431f1a48e49038219097e20fa03ac57900be028442b91c10502017c2bc80a100ea215a050cead2e9501d60178579018e017c27e878f00ea0b4c20c86a510aa02845a78cfb2df6041c1d9815881431a742288a0680eb01d405088551d59028649d845100e90226652964b14b500be017817680eb2ebc52f8d43135900be017869d004a12ea017c02f083201d403e850703261bec1688089018e383c08b855b05b24ec4287844b0aad022620c92cb00e901f6002850703261bec168863300fa454403d895916e2349494d81d5112501d62bc805f19fd00be2bc805f083200bc5d78a5f0d0216d48e1402f800a1064168802f00ea18cc5b8800901424b9442b878f01110286002802f05a201d43198b71001213ac52e93c480eb1064329402f883215e44fa8a5925ca215c42a91370dae00143c7867d05a218cc5b8800925ce4f041728f8d0c2e1312016c68f0d65003e88281fb1e750026050800901ee011c007835101da01d425681132ada2652007d57f00e9002600280750df200b416980a918ce143400484110a6a18bcaa086670e6a1ac42ce89eb07fa39140e789f12536003c7369570801300b407b8047132a3324004802f192502860508be681ef12cc03a40a9895a01d2050c0ed014233040688995031202a4078c1c32c6d03b6258807481cf57f406840c185be0d62054c13300e9028603a84b1199201d4139802d01422d0429a8c67187600b40508b410a6a330463394b9132902860508cd904220bd408c80d1014f06fc52b40a180ea1b6c099407599a2028466b802d014e14d403a80af0726215c6338625107e009449440a799ae01d4a9380af0726215c41f91c1083200b408d80a70226031407b40a7968200b405381bf0011029e66b8075015e0e4c42b91c117ce2d0414285292a4e20fc43087cf0f2600b408f84a91926034c06b84f302320882050c0a119ae17c466440a18142332401680a702ca335a053cb4119ae0e4c03a88572382544407640a1814201d40e180ec8143335c04fd2db072501d603a8cd700be3364130802c80eb332404f8cd700be336420c807525c9027e66b802d0a6a02ec0dc805f1ed2336204ed2e510ae1e3c965887d2df5025ea6a8c488093025c235402d809200b466b405586aa011a024c049027900ee2b9803a809312a40248cc117ce29240c1802d19ae531c649805503720fec03680c11992000c094406d88325bc49e1405584fe1ea43d782db10c20e4c5cd404980da015466b8049072601d642b91c1168254440ba406d8092000c02a813d19ad01564ca8049057212cc25680e30f36011c06880551dd50126016804919ae04a46644049805a335c5cd8a4908320914091402d896200b2017c1c3071100b666084ad132a12cc02380d11492043c1f391ed0ea5009e14380ae80274f447158dd8800b19d40ba8027005a004c002802f00da012469f8d231a5e349c053867703a208442d386751fe60b0417a828727f649143cf826e80931b3403a86d10cee0744556801b048e253ca0085a70cea19e40249501040607dc7168e35000e3844307809d07ca0b146be810101fa376c6d083c107760c1c24c8e211c4a) (q (ReplayFast.packedGroup 6 0x2d6202cc62f06ce04da015c45f0011009e5a882651801005e1328b6c802b009c00a80170172009c1c988572382005c00a80c50195009e0438017802a009c00b8a7700e9005e00b8113083201640158c0d1b5100ae02e80270056005202cc05d00be009c00b801501a201a4015c53500b200aa034c419026221543d88069161a2edc5ad4069aa72044c20c80690d4254b438d8bb480d3044c034405d80be017400a40698c4e36a202ec419047a04c202cc419013900ae20c805f0262217441b864b1e4e009c02f841901a21a7407182c12022353c47482390f8a0fca013c39310ae009c8e0878a804300640108a80804f005c00a8165032d005e02e869d002e3c940574017802a0164317802b06d61554034805d002e009c02f80d10726215c3c9806d04c608a4175855a80db54b45ad81bf044900ae02c801500ba18bc34e802b2a820ddc35b8205030a06e404f80ae8057016400a805d0952017c013801701a21a7403a839310ae4704402806d040a15d41a5802b001211e4a888b3880572df4015406d872621843e78059002a0174254805f004e005ca96862f01a21a748e98e45039e3a6486181a702660024036812702860b6459c953b17b901b628286fb0352001202ec4a900be009c00b952d1a02106402e885707261a7c34089e880bb54b453896d5196d005e02c8015002e017c0138535083229c45d48cb680b3016400a80ad0175016625780748057430c74c813c804f009c044841925ca215c8e0801501a200aca88806d259602a406a89e680570224013841925ca215c8e0801501a2016402e8009005613d4a8882811de62cda02ec6b908324b9442b91c109ce5a3c05140598d72005405d8b69011a0172013c01500b2088c013405d817606e466392e280b3022402c80c3015e106497288570f1e4704b258a6900ba2832061c0150112106497288610f9e215c3c791c10185016600a808908324b9443087cf10ae1e3c8e080590187028c0368a8d17b9028e0368a3c80b319f420c86a1015e4b9442b96d514d22834965805928be11cc30b884e8113022400a8027804e02ea044c4af002a047c29a802b001212a420c92e510ae20148e0801501a21a74a84951103722cdcaab8204810f12ac03a402b802a1adc20c92e510ae4704068862f005602bc0c2951113cd00ae25780150d3a009c2ba820506ee00ac2c6813280570054317859f26d6198440c8d98804f06e47b44017895603cc03a4015804e005400b8a5a804f030c0518087004e017c25580890055030e01384190146542ca1040a389e2021c00b84a919bd02261c98859002e194440040878832005c04380890186508405140c3802a005c27a8a5a8113005c6524087aa16009e0438027002e028a013c017000612ac0134087802a005c52d94c7002a005c0da8017004e10649728857002e47042558088802b030c00a808708324b9442b878f238254240328bbe81870344043841925ca215c8e080172a222d2a043c05f002e33fa00ac69d002a021c0d980ae810f017c00b8cff27ea02bc1c98859010e030c00480172ca231e2061c2d5015e0e4c42b878f238210642808240810f005c5fc405d80ba574202fc135010e1a7402f801f0029021e09a80c3010e032e34e823307f5030e0928135017302b406180ba815b06e404f406d84fe06e403680ba807723e4004401783a617c401d839310b2005c2b993f5015a032c641880101720e4c33e847110a9032e1c9869110ad02b600b8135017200ec0568949190d02b600b80b90726215c416803b0ae64fd48e09323107e11dc140403b802e316405c839310ae47043c780ad007604d45b98c9d00fa2f7400b8e87107e541c16a84e304822b3a056c01707f606e405c9714802f056c2f8839310ae20f40f086b90aba00ec05c936f037220b4991834b0abe04bc02392ad037a071c1a7959f03b21adc25e878f238221841f08281018e23e409a8113022e2f740c380170502032c05696171481061e0ea88d4802f044c294801709f21304567415b83c217c41c988572b3e1e3c8e0803b00ca07342f8839310ae470414080c7007602e4416878f03c21ae403281d90d6e215489b8a0302b61a5434c8a611a0a13c40c38ce5022e2ffa0f0c5f10726215c3c791c1007601940f181e10be20e4c42b91c112fa09fa0f1c1e10be20e4c42b803b00062f0465741e18be20e4ca44885683b3074c2f8839310ae470413f81c3100a04bc02380092b0204d456785f10726215c3c791c103b209fc0e1803b00ca0ccc0e641d98be20e4c42b91c104fe070c3c7803b00ca074c4e541d5974a22720e9c03b000617c20e6cac91782274a097c03b025e17c40d9c39310ae1e3c8e08064825f12ac28b85f10726215c2ef81c3025e00ea075c0eb001100ee01d85790726215c8e08a0904fd064626c8008830f585c9c781070a1e12fc9f6800882b7117c47c846106ea0d2c86181cd0b05050e273896c81bb0374b6d412d850e2d7c55a40a3826a33fa041c047092a020c5ea407ba09241540fb8f00807b00f435f82d304ea090c41986bd0c7e1cd403d81d9064a0964133407b8d6e0c1c1ed8092807b1cd435b82d3014604b4049918100f6011c01e91f7247e2dfa01ec14305a6024c36086b70d7e00f41e58e3913e1050e36082d3062e08d4970815680f71adc1ed86c10d6e) (ReplayFast.packedGroup 6 0x17e057806d013e021c02f869300d61bd40ed405f811a013408b809d00da027c043806900be2a14b2584170f4a1eb401781b3226e1dac047812f0dc2143c0048107056204d2047c1b30ace007c0b78a27038e0d2202fc04d022e017ca2e84ba80bf00cc310812f00be03440b180b28113332c09a8113010e0224069806d2355022609a808701a6044c000955b18ee02bc035820c80771564b57400180d2000c04380a300761a4c00086f501121ad4068884b002a18c409a80d32aba026c042896525661bac04f80e3151e0b04047403b811214a4001811300ea00ae400919703ce0172000c08900ea00040438f65026900060448529026201d4000850f095603cc658400180020224294813100ea46ac063803b005654c410f4001811214a409880750d761f3c43392a901524b8c0518003010e03bc00083450029000604c805d006601d4044852902624b8c0dc86310002525c02f409980ea0224294813125c6050446480150002017a044cccb0139021616981bd021d0206170847880d700bc0bd406384ee089c0b4405b80e62c840fc910320ae131c87f40418b5216b47a2825d000d009601281eb008e3cfa012c2171e85007e0d98120800712b400f84ab109a12b40018025032e007c05d80ad2355000e00f84ad0956000c3078080803f12b400182c1095a04d400f84ab008212a48bc80f3088e443c3be8f3f03d6026200fc4ad00060b042568041003e04d422e848d0b1a12ac254917901e6111c0018e7b0efa013e058818e803f12b42558041095245e407984470006007c2cc813505821df424e81a6803f007c256804122f2028a00fc05b009e12b42558041036a45e4254800300be0274031805d003e284c046406381e6111c03580631f41016e256850b013d013e25684ab0da651cc020850b22f238fa020c4ad0956000c02d862f06e6010402782c101d9013e02d804106e612acb9584ad045501060278041153e12b4255800308ba0b0439a81210c19010602d84ad009e0104255800308ba009406d80e105821cd4050405b895a031c02d80cb0952061202dc4ad009e12ac001845d0c62009454f82c10e6a0484097860d0432122c076404f895612b452984a9009e02d425584ad0006111c07982c3033a031483c404f895212ac05a84ad0912000c22e844701e6013c73d90a101720484097805b003e1a4c37a89af010a02240938136817302d41c58003016e09f205ac4ad00da12a458980c70309016e05c951e809f12b400182c0803b3d642638f5c803718946024003895a016c22e81350036000c254837306d20db410d80f311ce00742b3812316910076079812f0c1a086403e8f5e80070074254801b00b61a6c001845d01ba073c0ea86d30c5e12ac24680df009e02d42b38103030602fc0e941d580b61174001869b0036007406e84ab28e5073e35f878681bb39140e780df02221b04246401d8952000c036845d2db6031c00d869b003a06e40e7811103524ca4272809c803b12a4255805b00da1174b6d80c7040a061200dc05b08ba0de406e84ab0036065c00180af018e46aa00dc0030036083c254805b06f2007409a845d22f2123422386d30d8206d40ea80bf0ace24042d180a31ad627f414b874c817f183411080be834f43e479f81fb2201061609891aa80b712b425581350006016c0e8884d0c1e034421f8f1882ab5bec034413781e6111c7dc40ff8d2a430c07f40ef85c2533205fc06901e6111c86a9129079204da040c2c1017d01668e9805880fb10fc06840738452442201ac4f305c2120200cc1a712b5001625480050962030a002c0c7006a01f437d81930a0e0b4c0aa962f0aae347425784b12e1a00140c2840f01020064119400580fa141c35f8ea7000a51ca01ac0c70326141c1698155046a12c403e82d30326141c37d8073006a0bac1604073a53a0fa4384807301de186403442358962064c37d82d3064a031c2838155049e1bfc24c82c1092e071415b827b023908ce08e8206846310fc78a4035806a043a116cf611d423c02115c219109a159c0974229a21a131c82c422591c6011c47342218432339c4d88bbd14c5087e0da819084370db461b421983d2034210bc1f9221d084e083800884171a4c9fb420783660642023c3a3008d07ee1d0804683f30e9402341f78756011a0f5c3a7008d07a62f7804683cb17d402341e3873e011a0f0c3ad008d07661a6804683ab12f41ee411d897a0472004c4db0011074e26f8008839b138400441c787aa00220e2c51f001106f62808008836b13f400441b388ca00220d4c6b700110516286814481fb19a407e400b8096002a0d3c5731285065e0d384a9032d069e04384f5013d065e04e84f1013d061e1a9804682fb1ac483a41659dca07ec7f5415b838a09fc3d587a510764aa411f409b8a4a0022044c1bf013602220a1c439008d04f66378046802b005467e40bf802a02fa09bc01502f901fe00a807e826b00544dd4133802a0792098c01513c104be00a8d06824f00544eb4125802a53f2079c0151391032e00a8d0e818b00549ff40c3802a509a05dc0150e7d02e600a84cc815f0054a9240ad802a316a054c0151815028e00a8c88813f0054537409d802a33c2046c0151a21022600a8b0e810f005465a4075802a58fa036c015081901a600a8d0a80bf00545dd405d802a)))) (q (q (ReplayFast.packedGroup 6 0x26a44da892b02b640d44de403b8002011c3588051001a1be401e82d30822542c001811318ed00d6000800d007a011c35880510df20b4c20880d113422d1466f84b3011900360008093001a268401a80a9135100d600680030226034401a87a50f5a202401d892b1ab2171201dc001008e0ae449f8003130e1ac402886f9183e18c40de80910112114c4d8834b007652fa01ac001008e0ae4006893f0006261c04980d10d62014437c95111256307c31881bd012226c401a88030966020201ac68701a2077422986310f62020ca5f91a70522033406b85630aca05ac005400d8002000c02382b9001a202c3d7803528d22e4201ac00d10161ebc001803528d2327201ac00101a2003440587af2a22024c16980470572000c01a9469166e18c40488163014500d600080d10126000c01a84b3088e10fc170814306f63d3201ac0d1001a202c3d7800327163292006c0010126000c050800d006a329464e80a98966000406880470d62000c223818703ca050c1bd911c806b00d400040a18002011c15c8003006a2e42006c0010126000c16980d1008e1ac402882b90df2003460f8631037a02440b184b30152553405081dd195502a60018c9d00ce1eda051ccab03ba12cc050c0d1088e10fc0a18f22801b00040498003001a2cdc01ac0d3096600d2006c0d1037e024c31680030019024e000800302260b4c06880470d62014437c8c5912ee034c05087b726e206f4049862109663ca463c907f0b8a2caa050c9770006316406992c2803f00bc00f4099800603da00fc001008e1ac400f40958002011c35886f91c8e067a048c0010006025404880008107000402386b1050652d4a5f404780021be434686b309660264023800301c6020c03f821c81070004023800301c6020c77586f90d1a1acc0fb80871b7a401a041c00101422fb404184b119bd020e00080830006011c28b80e301a22fb48b581c300aa3fbc6bc90068107000400180470a2e038c068916b0105028600080d12602178c5f6916b008e000c04c80e30142020e04189868143000c2948113013a26a452d843f0302017a04ec05506b9026600180470a2d01fe03f8000810710fc77540478002011c34482d3118501a603394c0808f000402382d30df2097c97b4047808e26f40238003013a064c0348cb70006044c06994c100120152034c001013202740c982d30df20284000800302261be4652955d00d231da023c0010966000404c87350106028c16980d1087e011c286803d23fe074478a81c3037e2b52051c00105a61be4050c6030e6a104403e8047808e000c04e819302e23cfc02f8c9d013f558c62c408380020264023809d03260b4c00186f9013e180c06883b90e6a001c2088ca301d20e3c1858aed0106577a04fc09d0006064c0898bb901a23ddc4d44099a6da0002023c001096602740c9844e803b08b404c80470039026604c8f54813b000437c82d316d502667a884c71df9024e00086f901d5023e2588000807b000437c803d02c10236000843f03ca06fc0e88f190d623c52044c00100061be4240847901d6145a043ceeb03f24022042c001096601fe258844e80eb0724038c1f502c901ae0018516803f000c28b800100a204649bb800301c651ec8ff831301a201ac0c680091b3601c403f8085010e10fc03a8eef193a07fc10c81e52ab63b946738cdf1232007a043c00126ee24fc17289bc810b404c1018eec80ff01fc21f820307da404a03fceed13ee0b94538407583023f9c77181e10c2607ac7ef8fe51fc2111c248849507f22ef40c840719dce09548018ee920023fe410082c71fda3f34722811480d709747734051800212cc0d4879700e200f4028806b11c6078c45d8d1d25221c1440740718006038c28b87de80a300049bb865f25fe0e1c0d486c30d8212544cc893d078e131c02880932d724a6c38a8307007a25a498c406d808a06aa035c2250f2d007600e8efe802b009400a910480d306a4310808480cb06740868b0a80bb01740018065001210fc10c8cab1802062402f40658002178c25981e5087e1a2c35986bd0d8e000c0328bdd17f2034c2b3881f1dd604a44154065800212cc21f805d0312066c783405f81a6033c30e405d8002178c001868d09663274359843f03ca086406986c70d7a337c6738567103e3bac09495ca809b3cdc84e81fd21ad012601291048057431c0fc90c4802b184c880400f800e003c2278024801312cc000c003010e000404f804d2e710006000811300be013435d87af0f8201940008009002a044c026812525c50026026805f0002044c29a802a8003017c0438001000a1bec2828049044618bc02e800905a610448a6914f00d2267433581a90412257c55f834b05b2247404991d300dd0026000809f04460174282800505021e94954806b036607140348f4b001101ae954810b02a9012600a8001000a021c024807f038a257c257805480bf021c05184f3009a01b2000c0010093030c0cb804d2355000602680a900d60234000805f009201ac046805f009a00aa035c0a90db6021c026813300d6028c279806d98ee04d2035c07101ce017202fcccb0225013603a80ad00be01b404f808701860134229810b045e062c0e080c50a1e0b641058132809b02bc019804d00be01b4017907f0366027c043808902661bf40e081c50425) (q (ReplayFast.packedGroup 6 0x47bc24a8003001a143492a82070c42192ca668f2721f9013e481861b1e890136080890300cd0016002800300121274026808512620e0407c404d8012023c2278005093a002439a8031126216340274049803a07e4309911f2246131c82f402f80b60732009c44f1261003e223813c801b000c0064005801203440478013000a00bc05d800f134100be03f808f000a036c0178065018600f41298dd0807b019416a821101861cd40058ca3087e003c01a8fc91dea3c1c072804b02be02944988f390b7e3eac21381b10e56379401e8ed8805f01fc005808f0026036c02480771946337c001802e8093074401494eb0461004e00280db011e004c00480d10006113c026804900d614d402180651e0501260118a9900910136223800b0286328c62c818901b9012603281d10052014c1184043819614d4a12879c804728640e840138026000c041401380e200242768005011e034400780bb00ea01540e181f0801f00fc01a40058012023c00284470016010c00380bf04b6093c9fe80d1009a02cc05a400580b2034406d850d011e1cd403e800504aa093c9fe81ef261e0134011844f073202c4057893103d202f42098049007e004c087814d027e3f2403140058e6a00140b08535007e3c74007894f07310016003807d00ca04acadf8f0321c202c4057860923a616640ee8399000a033486d81fb21b1016606d808f0132038405f80c500ca016406890e10b32113c03c40438086034463f81dd1709010e0a1804301a1036e00180da8053074401480c7212d0386304809881b7023c0064027804e034206bc3b121b502ce0a180b281130224035935c8167035c0598b888003178c06d81f90001037e03282a881bb10fc02f401781460a4c08d4005800a005a000c17d0001036e58b800080c70014031401b800a006a06cc3af0001009e002802681af0014096402d805a0002067c0050211033610a80008197052400040c7800a089a062ca670001030e002819a817f2ac400040bb8722000205cc005148902de00282d6816b00145fb40b3800a2d7a058c005163502be0028b04815b1b9c00040a9ab8e0002051d4770001028600292a681332c540004095800a0662049d1a5000102463788000811b1a3c00040898d160002041c00517b902060028bd080fb00141794075800a2fe2039c005033901c6002895480d717f400040698c020002032c00504ed017600282ba80af1ac4000403f8d5a000201ec14f0476043a01dc005021900de2cc8d78803f007c47d4025803e28f200cc7570a6d002e00084b30015005625c800080170014005808f0335004e209815c80170004258800b004a01ac805400b8002002c00180251cf6004c0ef937501a200640b08aed071e0a2400340139e7e00940058003007a00fc00980151abe481401d40138002000c0128e7b0d5a004c00c803302c20dec2cb80d118262e4a00cc03d0075004e5768599240a5cfc8dc400b8002047c001811320f20094805803d1cf643e401b8f3f034e078424e8495221e40b488686ad0156057c9e8874922e24ce43a1872501b2015c17081d90026002c00c8fb9037647bc85092e3221235dc21590cf0c2a0f3a012c05d221e009473d8065092201a487c81e11e7d01a64158dcf016e0482032c00100ba443c012849523de1a343598f3f0d92078410390f9032a01ca02ec001004a39ec356804721f2000c07180510033000401e85fd0076058400c40518732000ca3740259cf644040128931008f20ac6e780010d521634094403d801201f479f403b800a089c2684035800a10fc02e8f42805f327402a8c9d022601a200fc005000203445ee84b301c6261c28b817f087e023c0ce8ee2801b001428b8064800b0004259801f00020014168800d008e1ac402880030df2145c01a907f00760254444802e8077000402380350d620014318803b0006003428b82d101c6034415c809102c601d40dc8d4d05c22e1463f821904ad00d601d80350bf20b8402a8c78806b0004001800d008e145c00286b100a200d44bd403b8002000c00680470a2e001406886b100a2241c01d8a5b03860d5c02a8a2d07e207c201dc00101a2011c0068907087e000c28b800505a2038c35880510df218c483f8eef03d2298c0488035aab600ba002c001001a03440018005003e17e44f381bf120e051c0f8401f8002000c006851701a228f44c392e9087e1eb43aa801e800b000400680030a2e034401a82850f5a1d540028a3d130e10fc00fc105030212c464e400580020d2c001800d008e001428b80e301a21ac4170801f087e07dc0fd81e112ee406480e862f103e04ea00fc001000600340028517006a0a143d688090f6e0b843aa84b10006003428b801f18e225dc08281811459007e006862f003d00d6000834b000a034402386b1000606e40df96dd166e0b84595400581a2014c01a81d10006003407180050a2e078477240058002011c0e88003001a038c3588ff1000a4cdc11b88f0806b000402381d10006003407186b1006a00ec7f8933707ee23c201dc03b0006003407180d10a2e01c4101824f1fd900ee001800d01c6145c7724035801a02642fc89c0801b0004258800105a6011c358805100061be4089800d082200f4a85803501324b8a01ac001001a00f402386b100a21be4169841105721aac01a803b127e) (ReplayFast.packedGroup 5 0x564009811d105605d42cd804501b2002402b808f01220234088806d023625940198293052a41fc12380a30192025406880fb16ae01ec65182c721a9004e000809b0366005a007c6b5067601bc0d980fe801b03640008057073a002e000829904ba024a003c05d00010016000805702a500060048001017e00040038091001a02ec8ac8099000a120c04786b5001e111c005804719460144043400f800a00040038099001a1ad42c6808d144e063c159400d80020244002808b01c1001e0478013000212540564001811e003400080050e6a001c00780090042008c01782a7006216ec01440238186008c22780650016328c001865680470014016800b088e00bc15380310ace16ec2e68023124a4c3a018c1a5000900be002808d05c612742f0402d800a023421a8ca3005a159c03580430bb100b603b80228043001c0008020805300d4068402380ca00a2010c00503da0ab2007c055000e001400786cb05aa00b405d806503a21704154400f8002001c002808d001e008415682af2ba602a424c8279001212740448931005e39043cc960a8043001c2e08020801f001c002873500020234011803f00d601a42db85c10b7e052c15695d31262047424c8e410006064408783ff001d008e0008007004600140468a948047001c010c5d3001200c2000c009089e001439a8007000200c40108023093a52dc12f82dc80470a8c0bb402180021244018400180160084061800700d6096c00180231f92127424c8087009a0002011c00b1946008c0254021800e01ac6e78931092201ac6e789310b72171c01f800b000a1cd4046816702f2037c0b085a1007a4382003c00d0012113c01b80050012001c39a802100720234248811100823ce41438eeb093a3bd405584951e8205b407a8749252a4ce48f78f3d023e002c1e68d8116423b643258139009d01060018339008a363c06494d08073001c004800300aa24c401880390b320e0201cc93100622bb42cc80452e7e2a6c0eb4021800a001c00180212491001e01b8009000a001c79d8039005a3d0c01886c90d96078c050844700823ce478380cf0816077c0ca81568073001c39a80090072011c009405180ce111c00580d3013d012e06890e1089e030c032800b0cae328a01cc0371dd6192c7a2924d006e192c7a2800301a63c9a003c037092a12740048f1522b20014143805107320cac79c8ef51e823bac01c804b02da02ac07a8749036e06840d1800704aa3cb201bc05501a2002401b915901a2015401b8009087e002c65181f700a500de004800b03f2000c49880311efa00dc84f80d703e601940d7800680ab002422740538012))) (q (q (ReplayFast.packedGroup 4 0x20c03381890226002c16a800f194a18c429a83850181003e00180d101e2020a005c0030012034c0028cb68013023c00180110106044c068800b00ea0024009400b80060344008800f022646ac00b801b010214d401d80090015005e0018011022602e48d54011801200440c4808f01a2002e0018113087e017c0828019004a1d4c3aa956323821f340058c59050a06e454c4011811e003e00b800f0021005e00181132355003e001808f01a232740898009087e017c01d800f19be004e0f2809c801f023c29a8c28800f000c00f4005800a001a000c05700010036041950f0106018459b400b81062cdc03082fc800b002c000805700060014004800d1af203641ce40058012023c227800f00120012007c0010012024435a849524a205cc14980a2801b0034004808f01221ad42ca859b02b220ac009811d001e0284223840b080e054405b810e801f000400685950026011400786b502b220ac0ba859b01b2002402b8091011a047400b8219003a0444036811b12ca03fc0208033052a15b4253907f048e025406880fb1361007600080090432015c2338491091e03f40e5801d00920c7c0f5802721c5005e00086b5001a16540ac8013023a011400780d90012015c00b8491091e028c00e8049053200ac0d690e4802f000435a800d0b2a) (ReplayFast.packedGroup 2 0x26a41a2800712ee13cc04b4007801226a400289bd068a01c400380c714ad001e0048005000e26f40a28070800f0024003800b09ea03544d48bc10f92000c0048071000e038c0688013002a01cc01d82fd04c628e2005c9070013023c001800901a6020c08980670312002caa2800c8017000c004851701a6)) (q (ReplayFast.packedGroup 1 0x29a001c003000e18c40048005137a044c00589b5001a14d416a8dff018100360018009000a26f4005803b0a2e55da005c00900e1001e0018009130e) (ReplayFast.packedGroup 0 0x1011e002c0028009137a000c49580d1018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41363 : (runProg 6 (evenMask 217) (s41363,get4 s41363 0) p41363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s41363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7119,(R u1 Z4 1)⟩,⟨Z986,Z4981,Z986,Z986⟩,⟨Z1957,(R (R Z5644 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2700,Z6366,Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z3973 u76 76),Z7466,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5067 u84 84),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u44 44) u58 58),Z5746,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,(R Z4745 u76 76),(R Z7749 u28 28),Z557⟩,⟨Z1634,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1634,Z1634⟩,⟨(R u126 Z2384 126),Z5862,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,(R Z6777 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z771,(R Z4862 u76 76),Z771,Z771⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨Z2579,Z6124,Z2579,Z2579⟩,⟨Z3503,Z6899,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7191,(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),Z5002,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5665,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,Z6418,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z341 7),Z4095,(R Z7526 u28 28),(R u7 Z341 7)⟩,⟨Z1376,(R Z5120 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2228 107),Z5773,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6620,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4767 u76 76) u84 84),Z7825,Z653⟩,⟨Z1654,Z5258,Z1654,Z1654⟩,⟨Z2430,(R Z5976 u68 68),Z2430,Z2430⟩,⟨Z3352,(R Z6809 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z5490 u117 117),Z1822,Z1822⟩,⟨Z2610,Z6182,Z2610,Z2610⟩,⟨Z3548,Z6954,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,Z7298,(R u65 Z69 65)⟩,⟨Z1123,Z5020,Z1123,Z1123⟩,⟨(R Z2054 u56 56),Z5696,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6460,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4431,(R Z7596 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5149 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2302,(R (R Z5820 u56 56) u120 120),Z2302,Z2302⟩,⟨(R u126 Z3198 126),Z6680,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z687,(R Z4811 u76 76),Z687,Z687⟩,⟨(R u65 Z1698 65),(R (R Z5289 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2487 108),(R Z6012 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3412,(R (R Z6845 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨(R u108 Z1858 108),Z5591,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2646,Z6240,Z2646,Z2646⟩,⟨Z3596,Z7026,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7401 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 Z1177 87),(R Z5047 u117 117),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2117 121),Z5726,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6510,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4699 u56 56) u120 120),Z7703,(R Z488 u76 76)⟩,⟨Z1560,(R (R Z5174 u84 84) u117 117),Z1560,Z1560⟩,⟨Z2347,Z5841,Z2347,Z2347⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6730 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4842 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,Z5433,Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6062 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3449,(R Z6881 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R Z938 u23 23),Z4929,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨Z2665,Z6308,Z2665,Z2665⟩,⟨Z3647,Z7075,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R Z7130 u28 28),(R u1 Z11 1)⟩,⟨(R u29 Z1032 29),Z4986,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1962,(R Z5649 u117 117),Z1962,Z1962⟩,⟨(R (R Z2715 u84 84) u120 120),Z6392,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3997 u76 76),Z7490,(R u7 Z304 7)⟩,⟨Z1358,(R Z5071 u84 84),Z1358,Z1358⟩,⟨(R u108 Z2175 108),(R (R Z5750 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3045 121),Z6580,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u29 Z605 29),(R Z4749 u76 76),(R Z7754 u28 28),(R u29 Z605 29)⟩,⟨Z1639,Z5216,Z1639,Z1639⟩,⟨(R u126 Z2391 126),(R (R Z5867 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3322,(R Z6786 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z777,(R Z4866 u76 76),Z777,Z777⟩,⟨(R Z1787 u43 43),Z5463,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2585 u58 58),Z6136,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3517,Z6912,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5680,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),Z6426,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,Z4117,Z7566,Z387⟩,⟨Z1384,(R Z5127 u84 84),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5778,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u108 Z3105 108),Z6632,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z659,(R (R Z4780 u76 76) u117 117),Z7835,Z659⟩,⟨Z1658,(R Z5264 u117 117),Z1658,Z1658⟩,⟨Z2454,(R Z5984 u68 68),Z2454,Z2454⟩,⟨Z3359,(R Z6817 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨Z2619,(R Z6196 u28 28),Z2619,Z2619⟩,⟨Z3566,Z6976,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,Z7330,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,(R (R Z5033 u56 56) u120 120),Z1127,Z1127⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5703 u117 117),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u87 Z2869 87),Z6476,(R u87 Z2869 87),(R u87 Z2869 87)⟩⟩,⟨⟨(R u26 Z443 26),Z4461,Z7632,(R u26 Z443 26)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R Z5153 u84 84) u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2313,(R (R Z5825 u56 56) u120 120),Z2313,Z2313⟩,⟨(R u126 Z3202 126),Z6702,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z692,(R Z4828 u76 76),Z692,Z692⟩,⟨Z1706,(R Z5299 u117 117),Z1706,Z1706⟩,⟨(R u108 Z2491 108),(R Z6026 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3424,(R Z6856 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z887,(R Z4910 u84 84),Z887,Z887⟩,⟨Z1879,Z5598,Z1879,Z1879⟩,⟨Z2651,(R Z6256 u28 28),Z2651,Z2651⟩,⟨Z3615,(R Z7043 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z7421,Z247⟩,⟨Z1199,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1199,Z1199⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5731,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2959 121),Z6524,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4719 u117 117),(R Z7733 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1578 u23 23),(R Z5178 u84 84),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u62 Z2356 62),Z5846,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3259,(R Z6737 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5438,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6084,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3455,Z6886,Z3455,Z3455⟩⟩,⟨⟨(R u87 Z956 87),Z4953,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1934,Z5630,Z1934,Z1934⟩,⟨Z2670,Z6328,Z2670,Z2670⟩,⟨Z3663,Z7081,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R Z7136 u28 28),(R u1 Z15 1)⟩,⟨Z1076,Z4990,Z1076,Z1076⟩,⟨Z1968,Z5653,Z1968,Z1968⟩,⟨Z2723,Z6402,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z315 7),(R Z4023 u76 76),Z7500,(R u7 Z315 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5095 u84 84),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5762,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3055 121),Z6594,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z621,(R (R Z4756 u76 76) u84 84),(R Z7762 u28 28),Z621⟩,⟨Z1643,Z5221,Z1643,Z1643⟩,⟨Z2404,(R (R Z5872 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3327,(R Z6794 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z782,(R Z4878 u76 76),Z782,Z782⟩,⟨(R Z1791 u43 43),(R (R Z5470 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2592,Z6160,Z2592,Z2592⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z7256 u28 28),(R u1 Z40 1)⟩,⟨Z1112,Z5011,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5685,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z6438,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4177 u56 56) u84 84) u120 120),Z7586,(R u1 Z398 1)⟩,⟨Z1390,(R Z5138 u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u108 Z3117 108),Z6646,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4801 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1668 1),Z5269,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5992 u28 28) u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3376,(R Z6830 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R (R Z5500 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2631,Z6212,Z2631,Z2631⟩,⟨Z3572,(R Z6992 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3840,Z7337,Z158⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5038 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,Z4559,(R Z7650 u28 28),Z453⟩,⟨(R u126 Z1541 126),(R Z5165 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2320 u61 61),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3206 126),(R Z6713 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z699,(R Z4833 u76 76),Z699,Z699⟩,⟨Z1723,(R (R Z5304 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u108 Z2498 108),Z6034,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3430,(R Z6863 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4915 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5605 u56 56) u120 120),Z1895,Z1895⟩,⟨Z2657,Z6272,Z2657,Z2657⟩,⟨Z3620,Z7059,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z270,Z3878,(R Z7444 u28 28),Z270⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5055 u56 56) u120 120),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2141,(R (R Z5735 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u121 Z2963 121),Z6532,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4734 u76 76),(R Z7738 u28 28),(R Z517 u43 43)⟩,⟨(R u87 Z1597 87),(R (R Z5183 u84 84) u117 117),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u62 Z2364 62),(R (R Z5850 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3291 126),(R Z6751 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z758,(R Z4853 u76 76),Z758,Z758⟩,⟨Z1754,Z5442,Z1754,Z1754⟩,⟨(R Z2556 u117 117),Z6100,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3470,Z6890,Z3470,Z3470⟩⟩,⟨⟨Z971,Z4958,Z971,Z971⟩,⟨Z1940,(R Z5634 u117 117),Z1940,Z1940⟩,⟨Z2680,Z6348,Z2680,Z2680⟩,⟨Z3670,Z7093,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,Z7156,(R u65 Z21 65)⟩,⟨Z1083,Z4997,Z1083,Z1083⟩,⟨Z1973,(R (R Z5660 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2735,(R Z6410 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z4071,Z7520,(R u7 Z337 7)⟩,⟨Z1372,(R Z5115 u84 84),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5768,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 Z3059 121),Z6604,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4761 u76 76) u84 84),Z7798,(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨(R Z2423 u43 43),(R Z5964 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3337,(R Z6804 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z4882 u76 76),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5484 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2602,Z6172,Z2602,Z2602⟩,⟨Z3534,(R Z6936 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7278,(R u1 Z45 1)⟩,⟨Z1116,Z5016,Z1116,Z1116⟩,⟨Z2041,(R (R Z5690 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2836,Z6448,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R Z7591 u28 28),(R u65 Z422 65)⟩,⟨Z1427,(R Z5143 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2285 108),Z5788,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 Z3191 62),Z6664,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,(R Z4806 u76 76),Z680,Z680⟩,⟨(R u65 Z1689 65),Z5276,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2482,(R Z6002 u68 68),Z2482,Z2482⟩,⟨Z3385,(R (R Z6840 u28 28) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z864,(R (R Z4900 u76 76) u117 117),Z864,Z864⟩,⟨Z1850,(R Z5505 u117 117),Z1850,Z1850⟩,⟨Z2642,Z6226,Z2642,Z2642⟩,⟨Z3589,(R Z6996 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3860,(R Z7357 u28 28),Z163⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5043 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u57 Z2102 57),(R (R Z5714 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),Z6502,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,Z4647,(R Z7689 u28 28),Z462⟩,⟨Z1553,(R Z5170 u84 84),Z1553,Z1553⟩,⟨Z2342,(R (R Z5836 u56 56) u120 120),Z2342,Z2342⟩,⟨(R u126 Z3210 126),(R (R Z6721 u28 28) u68 68),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z703,(R Z4837 u76 76),Z703,Z703⟩,⟨Z1734,(R (R Z5310 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2507,Z6052,Z2507,Z2507⟩,⟨Z3441,(R Z6869 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4920 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5610,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2661,Z6292,Z2661,Z2661⟩,⟨Z3641,Z7071,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z292,Z3882,(R Z7448 u28 28),Z292⟩,⟨(R u121 Z1276 121),(R Z5061 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5740 u56 56) u120 120),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4740 u76 76),(R Z7743 u28 28),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2370,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2370,Z2370⟩,⟨(R u126 Z3303 126),(R Z6767 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z765,(R Z4857 u76 76),Z765,Z765⟩,⟨Z1758,Z5448,Z1758,Z1758⟩,⟨Z2566,Z6112,Z2566,Z2566⟩,⟨Z3488,Z6894,Z3488,Z3488⟩⟩,⟨⟨Z977,Z4964,Z977,Z977⟩,⟨Z1951,(R (R Z5640 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2689 u56 56),Z6358,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3689,Z7107,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,Z7126,(R u1 Z5 1)⟩,⟨Z989,Z4983,Z989,Z989⟩,⟨Z1959,Z5646,Z1959,Z1959⟩,⟨Z2706,Z6368,Z2706,Z2706⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z3975 u76 76),Z7469,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5068 u84 84),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u108 Z2164 108),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3029 57),Z6570,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4746 u76 76),(R Z7751 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1635,(R Z5192 u84 84),Z1635,Z1635⟩,⟨(R u126 Z2386 126),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,(R Z6780 u68 68),Z3319,Z3319⟩⟩,⟨⟨Z774,(R Z4863 u76 76),Z774,Z774⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R Z2581 u58 58),Z6128,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7192 u28 28),(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),Z5004,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),Z5666,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),Z6420,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R Z7529 u28 28),(R u7 Z342 7)⟩,⟨Z1378,(R Z5121 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2230 107),(R Z5775 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6622,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R Z4771 u76 76),Z7830,Z654⟩,⟨Z1655,Z5260,Z1655,Z1655⟩,⟨(R u107 Z2433 107),(R Z5978 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3353,(R Z6813 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R Z4887 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R (R Z5491 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2611,Z6184,Z2611,Z2611⟩,⟨Z3550,Z6957,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,Z7300,(R u65 Z70 65)⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z5697,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2849 u23 23) u56 56),Z6464,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4441,Z7603,(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5150 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2304,Z5821,Z2304,Z2304⟩,⟨(R u126 Z3199 126),Z6682,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z689,(R Z4812 u76 76),Z689,Z689⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,(R Z6020 u68 68),Z2488,Z2488⟩,⟨Z3413,(R (R Z6846 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z879 26),(R Z4906 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u108 Z1861 108),Z5592,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2647,Z6244,Z2647,Z2647⟩,⟨Z3609,Z7029,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7409,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5048 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5727,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4707,Z7713,(R (R Z489 u76 76) u90 90)⟩,⟨Z1563,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1563,Z1563⟩,⟨Z2348,Z5842,Z2348,Z2348⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6733 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4843 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z5435,Z1741,Z1741⟩,⟨(R u57 Z2521 57),Z6066,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3451,(R Z6883 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R Z940 u23 23),Z4931,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1925,Z5625,Z1925,Z1925⟩,⟨Z2666,(R Z6312 u28 28),Z2666,Z2666⟩,⟨Z3649,Z7076,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7132 u28 28),(R u1 Z12 1)⟩,⟨(R Z1046 u23 23),(R Z4987 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1963,(R (R Z5650 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2716 u84 84),Z6394,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3999 u76 76),(R Z7491 u28 28),(R u7 Z306 7)⟩,⟨Z1359,(R Z5072 u84 84),Z1359,Z1359⟩,⟨(R u108 Z2177 108),(R (R Z5751 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3046 121),Z6582,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u29 Z609 29),(R Z4750 u76 76),(R Z7757 u28 28),(R u29 Z609 29)⟩,⟨Z1640,(R Z5218 u117 117),Z1640,Z1640⟩,⟨(R u126 Z2393 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3323,(R Z6788 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z778,(R Z4867 u76 76),Z778,Z778⟩,⟨Z1788,Z5466,Z1788,Z1788⟩,⟨(R Z2586 u58 58),Z6144,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R Z7248 u28 28),(R u1 Z37 1)⟩,⟨Z1107,(R Z5008 u117 117),Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z5681,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),Z6428,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4119,(R Z7568 u28 28),(R u1 Z389 1)⟩,⟨Z1386,(R Z5128 u84 84),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5780 u56 56) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u108 Z3107 108),Z6634,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z663,(R (R (R Z4781 u56 56) u76 76) u120 120),Z7846,Z663⟩,⟨Z1659,(R (R Z5265 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2458,(R Z5986 u68 68),Z2458,Z2458⟩,⟨Z3372,(R Z6818 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4892 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z5495 u117 117),Z1831,Z1831⟩,⟨Z2620,Z6200,Z2620,Z2620⟩,⟨Z3568,Z6980,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z7333 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5704 u117 117),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6484,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u26 Z446 26),Z4467,(R Z7633 u28 28),(R u26 Z446 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2316 u61 61),(R Z5828 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3203 126),Z6708,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z693,(R Z4830 u76 76),Z693,Z693⟩,⟨Z1712,(R (R Z5300 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u108 Z2493 108),(R Z6028 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3425,(R Z6857 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z897,(R Z4911 u84 84),Z897,Z897⟩,⟨Z1885,Z5600,Z1885,Z1885⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,⟨Z3616,Z7051,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7424 u28 28),Z267⟩,⟨(R Z1203 u23 23),(R Z5052 u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 Z2126 121),Z5732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2960 121),Z6526,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z499,(R (R Z4723 u56 56) u120 120),(R Z7734 u28 28),Z499⟩,⟨(R u87 Z1584 87),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u62 Z2358 62),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3260,(R (R Z6738 u28 28) u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z722 7),(R Z4848 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,(R Z5439 u117 117),Z1750,Z1750⟩,⟨(R u121 Z2542 121),Z6092,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3456,Z6887,Z3456,Z3456⟩⟩,⟨⟨Z958,Z4954,Z958,Z958⟩,⟨Z1935,Z5631,Z1935,Z1935⟩,⟨Z2674,Z6332,Z2674,Z2674⟩,⟨Z3665,Z7082,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7143,(R u1 Z16 1)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨Z1969,Z5655,Z1969,Z1969⟩,⟨Z2726,Z6404,Z2726,Z2726⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4035 u76 76) u117 117),(R Z7502 u28 28),(R (R u7 Z317 7) u23 23)⟩,⟨Z1368,(R Z5096 u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5765 u56 56) u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6596,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z632,(R (R Z4757 u76 76) u84 84),(R Z7766 u28 28),Z632⟩,⟨Z1644,Z5241,Z1644,Z1644⟩,⟨Z2411,(R Z5954 u68 68),Z2411,Z2411⟩,⟨Z3328,(R Z6795 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z800,(R (R Z4879 u76 76) u117 117),Z800,Z800⟩,⟨(R u107 Z1793 107),Z5472,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2593,Z6162,Z2593,Z2593⟩,⟨Z3528,Z6927,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,Z7266,(R u1 Z41 1)⟩,⟨Z1113,Z5013,Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z5686,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z6440,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7588 u28 28),(R u65 Z415 65)⟩,⟨Z1391,(R Z5140 u84 84),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3119,Z6650,Z3119,Z3119⟩⟩,⟨⟨(R Z677 u30 30),(R Z4802 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2478 u64 64),(R Z5996 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3380,(R Z6837 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z854 65),(R Z4897 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1846 108),Z5502,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,Z6214,Z2632,Z2632⟩,⟨Z3574,(R Z6993 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7343 u28 28),Z160⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5039 u56 56) u120 120),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2089 57),Z5710,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6494 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4579 u56 56) u120 120),(R Z7651 u28 28),(R u26 Z456 26)⟩,⟨(R u126 Z1542 126),(R Z5167 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2321 u61 61),(R Z5833 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3207 126),(R Z6717 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z700,(R (R Z4834 u76 76) u117 117),Z700,Z700⟩,⟨Z1724,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1724,Z1724⟩,⟨(R u108 Z2499 108),Z6040,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3433,(R Z6864 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4917 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨Z2658,Z6276,Z2658,Z2658⟩,⟨Z3632,Z7063,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z271,Z3879,(R Z7445 u28 28),Z271⟩,⟨(R Z1208 u56 56),Z5056,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2143,Z5736,Z2143,Z2143⟩,⟨(R u121 Z2964 121),(R Z6534 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4736 u76 76),(R Z7739 u28 28),(R Z518 u43 43)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u62 Z2365 62),(R (R Z5851 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3293 126),(R Z6753 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z759,(R Z4854 u76 76),Z759,Z759⟩,⟨Z1755,Z5443,Z1755,Z1755⟩,⟨Z2560,Z6102,Z2560,Z2560⟩,⟨Z3471,(R Z6891 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z973,Z4959,Z973,Z973⟩,⟨Z1943,(R (R Z5635 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3672,Z7096,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7158,(R u65 Z22 65)⟩,⟨Z1088,(R (R Z4999 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1974,Z5661,Z1974,Z1974⟩,⟨(R Z2740 u61 61),(R Z6412 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4079,Z7521,(R u7 Z338 7)⟩,⟨Z1373,(R Z5116 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5769,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6606,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4762 u76 76) u84 84),Z7801,(R (R Z650 u69 69) u93 93)⟩,⟨Z1651,Z5246,Z1651,Z1651⟩,⟨(R Z2426 u43 43),(R Z5968 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3339,(R Z6805 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4883 u76 76),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1818,(R (R Z5485 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2605,Z6176,Z2605,Z2605⟩,⟨Z3545,Z6937,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,Z7285,(R u65 Z66 65)⟩,⟨Z1118,(R Z5017 u117 117),Z1118,Z1118⟩,⟨Z2048,Z5692,Z2048,Z2048⟩,⟨Z2837,Z6450,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u117 117),(R Z7592 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5817,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6666,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z681,(R Z4807 u76 76),Z681,Z681⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2484,(R Z6004 u68 68),Z2484,Z2484⟩,⟨Z3386,(R (R Z6841 u28 28) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u108 Z1852 108),(R (R Z5506 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2643,Z6228,Z2643,Z2643⟩,⟨Z3591,(R Z6999 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z164,Z3861,(R Z7360 u28 28),Z164⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5044 u56 56) u120 120),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2105 u43 43),Z5715,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2952 121),Z6504,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z473,(R (R Z4663 u56 56) u120 120),(R Z7690 u28 28),Z473⟩,⟨(R u29 Z1554 29),(R Z5171 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2344,Z5837,Z2344,Z2344⟩,⟨Z3211,(R Z6723 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z704,(R Z4838 u76 76),Z704,Z704⟩,⟨Z1735,(R (R Z5311 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,(R Z6872 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z917,Z4922,Z917,Z917⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5611,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2662,Z6298,Z2662,Z2662⟩,⟨Z3642,(R Z7072 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z293,Z3883,(R Z7450 u28 28),Z293⟩,⟨(R u121 Z1277 121),(R Z5062 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5741,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z547,(R Z4741 u76 76),(R Z7746 u28 28),Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5188 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z5859 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3306 126),(R (R Z6769 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z768,(R Z4858 u76 76),Z768,Z768⟩,⟨Z1759,(R (R Z5451 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2570,Z6116,Z2570,Z2570⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩,⟨⟨Z980,Z4965,Z980,Z980⟩,⟨Z1953,Z5641,Z1953,Z1953⟩,⟨(R Z2691 u56 56),Z6360,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3690,(R Z7108 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R Z7128 u28 28),(R u1 Z6 1)⟩,⟨(R Z996 u28 28),Z4984,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1960,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1960,Z1960⟩,⟨(R Z2713 u120 120),Z6370,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z3979 u76 76) u84 84),Z7472,(R Z298 u69 69)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5069 u84 84) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),(R Z5748 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3031 57),Z6572,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4747 u76 76) u117 117),(R Z7752 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1637,Z5209,Z1637,Z1637⟩,⟨(R u126 Z2388 126),(R Z5865 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3320,(R Z6782 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z775,(R (R Z4864 u76 76) u117 117),Z775,Z775⟩,⟨Z1764,(R (R Z5461 u56 56) u120 120),Z1764,Z1764⟩,⟨(R Z2582 u58 58),(R Z6130 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3762,Z7200,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1102 u30 30),Z5005,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),Z6422,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4105 u117 117),Z7538,(R u7 Z343 7)⟩,⟨Z1379,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R (R Z5776 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6626,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z656,(R Z4774 u76 76),Z7832,Z656⟩,⟨Z1656,Z5261,Z1656,Z1656⟩,⟨(R u107 Z2439 107),(R Z5980 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3355,(R Z6815 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R Z4888 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨Z2612,Z6188,Z2612,Z2612⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7302,(R u65 Z71 65)⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨Z2067,(R (R Z5699 u56 56) u120 120),Z2067,Z2067⟩,⟨(R (R Z2850 u23 23) u56 56),Z6468,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩⟩,⟨⟨Z436,Z4443,Z7616,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5151 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2308,Z5822,Z2308,Z2308⟩,⟨(R u126 Z3200 126),Z6686,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z690,(R Z4826 u76 76),Z690,Z690⟩,⟨(R u65 Z1701 65),(R (R Z5295 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z6022 u68 68),Z2489,Z2489⟩,⟨Z3415,(R (R Z6847 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u26 Z882 26),(R Z4908 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1867 u68 68),(R (R Z5595 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,Z6248,Z2648,Z2648⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7412,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2957 121),Z6514,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7725,(R (R Z490 u76 76) u90 90)⟩,⟨(R u29 Z1566 29),(R Z5176 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 Z2351 62),(R Z5843 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6734 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4844 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5436,Z1743,Z1743⟩,⟨(R u57 Z2522 57),Z6068,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3452,Z6884,Z3452,Z3452⟩⟩,⟨⟨(R Z942 u23 23),(R Z4933 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1928,(R Z5628 u117 117),Z1928,Z1928⟩,⟨Z2668,Z6316,Z2668,Z2668⟩,⟨Z3651,Z7077,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7134 u28 28),(R u1 Z13 1)⟩,⟨(R u87 Z1050 87),(R (R Z4988 u56 56) u120 120),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1965,(R (R Z5651 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R Z2717 u84 84) u120 120),Z6398,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4017 u76 76),Z7498,(R u7 Z308 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5090 u84 84),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2187,Z5752,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6584,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4751 u76 76) u84 84),(R Z7760 u28 28),(R u29 Z615 29)⟩,⟨Z1641,(R (R Z5219 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u126 Z2394 126),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3324,(R Z6791 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z779,(R Z4876 u76 76),Z779,Z779⟩,⟨(R Z1789 u43 43),Z5467,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2589,Z6148,Z2589,Z2589⟩,⟨Z3521,(R Z6922 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5009 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z5683 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),Z6430,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4139 u84 84),(R Z7578 u28 28),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5134 u84 84) u117 117),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5782,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u108 Z3114 108),Z6636,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z665,(R Z4783 u76 76),Z7848,Z665⟩,⟨(R u1 Z1663 1),Z5266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z5988 u68 68),Z2463,Z2463⟩,⟨Z3373,(R (R Z6819 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R Z4893 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,(R (R Z5496 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2623,Z6202,Z2623,Z2623⟩,⟨Z3569,(R Z6982 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z7335,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5036,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5705 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2939 57),Z6486,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4543 u56 56) u120 120),Z7641,(R u26 Z450 26)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5155 u84 84),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2318 u61 61),(R (R Z5829 u56 56) u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3204 126),Z6710,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z695,(R Z4831 u76 76),Z695,Z695⟩,⟨Z1714,Z5301,Z1714,Z1714⟩,⟨Z2495,Z6030,Z2495,Z2495⟩,⟨Z3427,(R Z6858 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z909,(R Z4913 u84 84),Z909,Z909⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨Z2655,Z6264,Z2655,Z2655⟩,⟨Z3618,Z7057,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z268,Z3876,(R Z7434 u28 28),Z268⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5053 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u121 Z2128 121),Z5733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6528,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R (R Z4727 u56 56) u120 120),(R Z7735 u28 28),Z514⟩,⟨Z1586,(R Z5181 u84 84),Z1586,Z1586⟩,⟨(R u62 Z2360 62),(R Z5848 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3261,(R Z6739 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R u7 Z723 7),(R Z4849 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R (R Z5440 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z6094,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3458,Z6888,Z3458,Z3458⟩⟩,⟨⟨(R u87 Z961 87),Z4955,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1936,Z5632,Z1936,Z1936⟩,⟨Z2675,Z6340,Z2675,Z2675⟩,⟨Z3666,Z7084,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3749,Z7146,(R u1 Z17 1)⟩,⟨Z1079,Z4994,Z1079,Z1079⟩,⟨Z1971,Z5656,Z1971,Z1971⟩,⟨Z2729,Z6406,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7510,(R u7 Z335 7)⟩,⟨Z1369,(R Z5097 u84 84),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5766,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z3057 121),Z6600,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4758 u76 76) u84 84),(R Z7768 u28 28),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1646,(R Z5243 u117 117),Z1646,Z1646⟩,⟨Z2415,(R Z5956 u68 68),Z2415,Z2415⟩,⟨Z3331,(R (R Z6796 u28 28) u68 68),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u107 Z1799 107),Z5481,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2596,Z6164,Z2596,Z2596⟩,⟨Z3530,Z6929,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7267,(R u1 Z42 1)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R (R Z2821 u117 117) u120 120),Z6442,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4187 u84 84),(R Z7589 u28 28),(R u65 Z418 65)⟩,⟨Z1392,(R Z5141 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2279 108),(R (R Z5786 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6652,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4803 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1677 1),(R Z5273 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5998 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3382,(R Z6838 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1847,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1847,Z1847⟩,⟨Z2635,Z6216,Z2635,Z2635⟩,⟨Z3575,(R Z6994 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z7351,Z161⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5040,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u57 Z2093 57),Z5711,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2949 121),(R Z6496 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4585,Z7680,(R u26 Z459 26)⟩,⟨(R u126 Z1546 126),(R (R Z5168 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2325,(R Z5834 u117 117),Z2325,Z2325⟩,⟨(R u126 Z3208 126),(R Z6719 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z701,(R (R (R Z4835 u56 56) u76 76) u120 120),Z701,Z701⟩,⟨Z1726,(R Z5308 u117 117),Z1726,Z1726⟩,⟨Z2500,Z6048,Z2500,Z2500⟩,⟨Z3437,(R Z6866 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,Z5607,Z1902,Z1902⟩,⟨Z2659,Z6284,Z2659,Z2659⟩,⟨Z3633,Z7068,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z290,Z3880,(R Z7446 u28 28),Z290⟩,⟨(R u87 Z1210 87),(R Z5058 u84 84),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2145,Z5737,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6536 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4738 u76 76),(R Z7741 u28 28),(R Z519 u43 43)⟩,⟨Z1606,(R Z5185 u84 84),Z1606,Z1606⟩,⟨(R u62 Z2367 62),Z5852,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3294 126),(R (R Z6754 u28 28) u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z761,(R (R Z4855 u76 76) u117 117),Z761,Z761⟩,⟨Z1756,Z5446,Z1756,Z1756⟩,⟨Z2561,Z6104,Z2561,Z2561⟩,⟨Z3472,Z6892,Z3472,Z3472⟩⟩,⟨⟨Z974,Z4960,Z974,Z974⟩,⟨Z1948,Z5636,Z1948,Z1948⟩,⟨Z2682,Z6352,Z2682,Z2682⟩,⟨Z3675,(R Z7097 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7165,(R u65 Z23 65)⟩,⟨Z1089,Z5000,Z1089,Z1089⟩,⟨Z1975,Z5662,Z1975,Z1975⟩,⟨(R Z2741 u61 61),Z6414,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4081,(R Z7522 u28 28),(R u7 Z339 7)⟩,⟨Z1374,(R Z5117 u84 84),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5771 u56 56) u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3071,Z6608,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z4764 u76 76) u84 84) u117 117),Z7810,(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1652,(R (R Z5255 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2427 u43 43),(R Z5972 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3341,(R Z6807 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4884 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1819,Z5487,Z1819,Z1819⟩,⟨Z2607,Z6178,Z2607,Z2607⟩,⟨Z3546,Z6941,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,Z7295,(R u65 Z67 65)⟩,⟨Z1119,(R (R Z5018 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2052,Z5693,Z2052,Z2052⟩,⟨Z2839,Z6452,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4243 u56 56) u120 120),(R Z7594 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5146 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨(R u126 Z3195 126),Z6668,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z683,(R (R Z4809 u76 76) u117 117),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5287,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),(R Z6008 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3388,(R (R Z6842 u28 28) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u108 Z1855 108),(R (R Z5507 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2644,Z6232,Z2644,Z2644⟩,⟨Z3593,Z7003,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z165,Z3862,Z7378,Z165⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5045,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5716,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2953 121),Z6506,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4671,(R Z7692 u28 28),Z484⟩,⟨(R u29 Z1556 29),(R Z5172 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2345,(R Z5839 u117 117),Z2345,Z2345⟩,⟨Z3228,(R Z6725 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z707 7),(R Z4839 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,Z5431,Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z6058,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,(R Z6875 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z926,Z4926,Z926,Z926⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5614 u56 56) u120 120),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2663,Z6300,Z2663,Z2663⟩,⟨Z3644,Z7073,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3885,(R Z7451 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5063 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5742,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),(R Z6560 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,(R Z4743 u76 76),(R Z7747 u28 28),Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5189 u84 84) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R (R Z5860 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3315 u120 120),(R Z6772 u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z769,(R Z4860 u76 76),Z769,Z769⟩,⟨Z1760,Z5453,Z1760,Z1760⟩,⟨Z2572,Z6118,Z2572,Z2572⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩,⟨⟨Z982,Z4979,Z982,Z982⟩,⟨Z1954,Z5642,Z1954,Z1954⟩,⟨Z2694,(R Z6362 u28 28),Z2694,Z2694⟩,⟨Z3691,Z7116,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R Z7129 u28 28),(R u1 Z7 1)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1961,(R Z5648 u117 117),Z1961,Z1961⟩,⟨(R (R Z2714 u84 84) u120 120),Z6374,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3983 u76 76),Z7481,(R u7 Z302 7)⟩,⟨Z1341,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2173 108),(R Z5749 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3033 57),Z6576,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7753 u28 28),Z599⟩,⟨Z1638,Z5215,Z1638,Z1638⟩,⟨(R u126 Z2390 126),(R (R Z5866 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,(R (R Z6783 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z776,(R (R (R Z4865 u56 56) u76 76) u120 120),Z776,Z776⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R Z2584 u58 58),(R Z6132 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3512,Z6911,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7213,Z35⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),Z6424,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4111 u56 56) u120 120),Z7559,(R u7 Z344 7)⟩,⟨Z1381,(R Z5125 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2241 107),Z5777,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3102,Z6628,Z3102,Z3102⟩⟩,⟨⟨Z657,(R Z4778 u76 76),Z7834,Z657⟩,⟨Z1657,Z5262,Z1657,Z1657⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5982 u68 68),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3357,(R Z6816 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4890 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z5493,Z1828,Z1828⟩,⟨Z2613,Z6192,Z2613,Z2613⟩,⟨Z3564,(R Z6972 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3824,(R Z7322 u28 28),(R Z87 u68 68)⟩,⟨Z1126,(R Z5032 u117 117),Z1126,Z1126⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2851 u23 23),Z6472,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z440,(R (R Z4459 u56 56) u120 120),Z7625,Z440⟩,⟨(R u29 Z1461 29),(R Z5152 u84 84),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2310,(R Z5824 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z6688,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z691,(R Z4827 u76 76),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5297,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,(R Z6024 u68 68),Z2490,Z2490⟩,⟨Z3422,(R Z6854 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u26 Z884 26),(R Z4909 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨Z2649,Z6252,Z2649,Z2649⟩,⟨Z3614,Z7042,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1194,Z5050,Z1194,Z1194⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5729 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4717 u117 117),Z7732,(R Z491 u90 90)⟩,⟨(R u29 Z1569 29),(R Z5177 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 Z2354 62),(R (R Z5844 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3258,(R Z6735 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4845 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z5437,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3454,Z6885,Z3454,Z3454⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4934 u56 56) u120 120),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1931,(R (R Z5629 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2669,Z6324,Z2669,Z2669⟩,⟨Z3661,Z7080,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R Z7135 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z4989,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1966,Z5652,Z1966,Z1966⟩,⟨(R (R Z2718 u84 84) u120 120),Z6400,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4019 u76 76),Z7499,(R u7 Z310 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5092 u84 84),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5761,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 Z3048 121),Z6592,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4755 u76 76) u84 84),(R Z7761 u28 28),(R u29 Z618 29)⟩,⟨Z1642,Z5220,Z1642,Z1642⟩,⟨Z2401,(R Z5871 u117 117),Z2401,Z2401⟩,⟨Z3326,(R Z6793 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z780,(R Z4877 u76 76),Z780,Z780⟩,⟨(R Z1790 u43 43),(R Z5469 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2590,Z6152,Z2590,Z2590⟩,⟨Z3522,Z6923,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R Z7255 u28 28),(R u1 Z39 1)⟩,⟨Z1110,Z5010,Z1110,Z1110⟩,⟨(R u7 Z1995 7),(R (R Z5684 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z6432,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4171 u84 84),Z7579,(R u1 Z396 1)⟩,⟨Z1389,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u108 Z3116 108),Z6644,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4800 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),Z5267,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5990 u28 28) u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3375,(R (R Z6829 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4894 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z5498,Z1837,Z1837⟩,⟨Z2626,Z6208,Z2626,Z2626⟩,⟨Z3570,Z6990,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,Z7336,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5037,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5706 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2940 57),Z6488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u26 Z452 26),Z4551,(R Z7647 u28 28),(R u26 Z452 26)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5156 u84 84),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2319 u61 61),Z5831,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3205 126),Z6712,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z696,(R Z4832 u76 76),Z696,Z696⟩,⟨Z1715,Z5302,Z1715,Z1715⟩,⟨(R u108 Z2497 108),Z6032,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3428,(R Z6861 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4914 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,Z5602,Z1894,Z1894⟩,⟨Z2656,Z6268,Z2656,Z2656⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z269,Z3877,Z7442,Z269⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5054 u56 56) u120 120),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2136,(R Z5734 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2962 121),Z6530,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4733 u76 76) u84 84),(R Z7736 u28 28),(R Z515 u43 43)⟩,⟨(R u87 Z1588 87),(R Z5182 u84 84),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u62 Z2362 62),(R Z5849 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3263,(R Z6746 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z725 7),(R Z4852 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z5441,Z1753,Z1753⟩,⟨(R u121 Z2548 121),Z6098,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4956,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1937,Z5633,Z1937,Z1937⟩,⟨Z2676,Z6342,Z2676,Z2676⟩,⟨Z3668,(R Z7085 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z7147,(R u1 Z18 1)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨Z1972,Z5657,Z1972,Z1972⟩,⟨Z2732,Z6408,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z336 7),(R Z4051 u84 84),(R Z7512 u28 28),(R u7 Z336 7)⟩,⟨Z1370,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5767,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6602,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4760 u76 76) u84 84),Z7789,(R (R Z647 u69 69) u79 79)⟩,⟨Z1649,(R (R Z5244 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2417,(R Z5960 u68 68),Z2417,Z2417⟩,⟨Z3333,(R Z6803 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4881 u76 76),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u107 Z1805 107),Z5482,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2598,Z6168,Z2598,Z2598⟩,⟨Z3531,Z6931,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7270,(R u1 Z44 1)⟩,⟨Z1115,Z5015,Z1115,Z1115⟩,⟨Z2035,(R Z5689 u117 117),Z2035,Z2035⟩,⟨Z2825,Z6444,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4203,(R Z7590 u28 28),(R u65 Z421 65)⟩,⟨Z1393,(R Z5142 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2280 108),(R (R Z5787 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6656,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z679,(R Z4805 u76 76),Z679,Z679⟩,⟨(R u1 Z1678 1),(R (R Z5274 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6000 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3384,(R (R Z6839 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4899 u76 76) u117 117),Z859,Z859⟩,⟨(R u108 Z1849 108),(R Z5504 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2640,Z6224,Z2640,Z2640⟩,⟨Z3579,(R Z6995 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z3859,(R Z7355 u28 28),Z162⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5041,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u57 Z2100 57),(R Z5713 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2950 121),Z6500,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4587,(R Z7688 u28 28),(R u26 Z460 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2336,(R (R Z5835 u56 56) u120 120),Z2336,Z2336⟩,⟨(R u126 Z3209 126),(R Z6720 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z702,(R Z4836 u76 76),Z702,Z702⟩,⟨Z1729,(R Z5309 u117 117),Z1729,Z1729⟩,⟨Z2504,Z6050,Z2504,Z2504⟩,⟨Z3439,(R Z6867 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R Z915 u90 90),(R Z4919 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5609,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2660,Z6288,Z2660,Z2660⟩,⟨Z3635,Z7070,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z291,Z3881,(R Z7447 u28 28),Z291⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5060 u84 84),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2154,(R Z5739 u117 117),Z2154,Z2154⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6538 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4739 u76 76),(R Z7742 u28 28),(R u107 Z535 107)⟩,⟨Z1614,(R Z5186 u84 84),Z1614,Z1614⟩,⟨(R u62 Z2368 62),(R (R Z5854 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3302 126),(R Z6762 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z764,(R (R (R Z4856 u56 56) u76 76) u120 120),Z764,Z764⟩,⟨Z1757,Z5447,Z1757,Z1757⟩,⟨Z2563,Z6108,Z2563,Z2563⟩,⟨Z3475,Z6893,Z3475,Z3475⟩⟩,⟨⟨Z976,(R (R Z4963 u56 56) u120 120),Z976,Z976⟩,⟨Z1950,Z5637,Z1950,Z1950⟩,⟨Z2686,Z6356,Z2686,Z2686⟩,⟨Z3677,Z7105,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,Z7172,(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),Z5001,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1976,Z5664,Z1976,Z1976⟩,⟨(R Z2744 u61 61),Z6416,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4083,(R Z7524 u28 28),(R u7 Z340 7)⟩,⟨Z1375,(R Z5119 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5772,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6610,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z7821,Z652⟩,⟨Z1653,Z5257,Z1653,Z1653⟩,⟨(R u107 Z2428 107),(R Z5974 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3351,(R (R Z6808 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨Z811,(R (R Z4885 u76 76) u117 117),Z811,Z811⟩,⟨Z1821,Z5488,Z1821,Z1821⟩,⟨Z2608,Z6180,Z2608,Z2608⟩,⟨Z3547,(R Z6949 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R Z7297 u28 28),(R u65 Z68 65)⟩,⟨Z1121,Z5019,Z1121,Z1121⟩,⟨(R Z2053 u56 56),(R (R Z5695 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2842,(R Z6456 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),Z4251,(R Z7595 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5147 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2299,(R Z5819 u117 117),Z2299,Z2299⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z686,(R (R (R Z4810 u56 56) u76 76) u120 120),Z686,Z686⟩,⟨(R u65 Z1695 65),(R Z5288 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2486 108),(R Z6010 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3390,(R (R Z6843 u28 28) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z875 26),(R Z4903 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1856,Z5508,Z1856,Z1856⟩,⟨Z2645,Z6236,Z2645,Z2645⟩,⟨Z3595,Z7024,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z166,Z3863,Z7381,Z166⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5046,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u121 Z2115 121),Z5725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z6508,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4683 u56 56) u120 120),(R Z7695 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u29 Z1557 29),(R Z5173 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2346,(R (R Z5840 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3231,(R Z6726 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),(R Z4841 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,Z5432,Z1739,Z1739⟩,⟨(R u57 Z2515 57),Z6060,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3446,(R Z6876 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z932,Z4927,Z932,Z932⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5615,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2664,Z6304,Z2664,Z2664⟩,⟨Z3645,Z7074,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3886,(R Z7452 u28 28),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5066 u84 84),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),(R (R Z5744 u56 56) u120 120),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3020 57),(R Z6562 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4744 u76 76),(R Z7748 u28 28),Z551⟩,⟨Z1633,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1633,Z1633⟩,⟨(R u126 Z2382 126),(R (R Z5861 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,(R Z6774 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z770,(R Z4861 u76 76),Z770,Z770⟩,⟨Z1761,Z5456,Z1761,Z1761⟩,⟨Z2576,Z6120,Z2576,Z2576⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨Z983,Z4980,Z983,Z983⟩,⟨Z1956,(R Z5643 u117 117),Z1956,Z1956⟩,⟨Z2695,(R Z6364 u28 28),Z2695,Z2695⟩,⟨Z3696,(R Z7118 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41363 ok41363)
