import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s20669 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6863008536317934354460) (lf 155653) (lf 155653)) (node (lf 100066766635142) (lf 1116992771602710582) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 8781397851398063046664) (lf 16040714443) (lf 16040714443)) (lf 3227927)) (node (node (lf 80999653353768227677749252) (lf 837769590141796392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 1116998269160849472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794709) (lf 7674755338759085572108) (lf 794709) (lf 794709)) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 1117018059967332392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691323553) (lf 126452293746772) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 7674737329858134196246) (lf 131407143526599) (lf 131407143526599)) (lf 1116987274648551468)) (node (node (lf 4228112407) (lf 1035937872303685684) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 134703463399494) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 7453250308979743342630) (lf 2007269) (lf 2007269)) (lf 1117002667811340360))) (node (node (node (lf 1335443) (lf 8043645193033766928412) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1026922976333430842) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 936849886690279432) (lf 123709085524113) (lf 123709085524113)) (lf 3260711)) (node (node (lf 647185) (lf 1026922976333217832) (lf 647185) (lf 647185)) (node (lf 16711688377) (lf 1117002666804428872) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 7305631310497920057364) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85771235524636)) (node (node (lf 12416360585) (lf 864785692227010604) (lf 12416360585) (lf 12416360585)) (node (lf 5033730115) (lf 1008926171754922074) (lf 5033730115) (lf 5033730115)) (node (lf 843849) (lf 7453232287984164061210) (lf 843849) (lf 843849)) (lf 837769595577647158)) (node (node (lf 10625756967207516225552) (lf 8456421428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905775325369) (lf 7969930279830390702118) (lf 136905775325369) (lf 136905775325369)) (lf 136348770959444))) (node (node (node (lf 11074117765) (lf 1035913683047972892) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 8412616123096857378880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 8191327221019652587528) (lf 52232641372183) (lf 52232641372183)) (lf 3391803)) (node (node (lf 5435957261) (lf 981894675969933352) (lf 5435957261) (lf 5435957261)) (node (lf 846779546229620890) (lf 1035940071327039564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025113761) (lf 7969930269934786052116) (lf 123710025113761) (lf 123710025113761)) (lf 94567328481320)) (node (node (lf 120407194837147) (lf 1116987273641639980) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042086981) (lf 1103466580228128776) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 7969930273233320935450) (lf 15235375275) (lf 15235375275)) (lf 102263641784378)) (node (node (lf 2617548835) (lf 864791189650931766) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 828744803935240200) (lf 13758980291) (lf 13758980291)) (node (lf 1720444884026638398) (lf 972891880533196880) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1117015861950873696))) (node (node (node (lf 79791760605864921497911300) (lf 94563637493800) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 1008911876090413120) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 7969687071156861091852) (lf 16711885001) (lf 16711885001)) (lf 3178833)) (node (node (lf 1812111379) (lf 126450682986536) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 123151745466452) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 7010510428015306260502) (lf 1859747) (lf 1859747)) (lf 126452897726504)) (node (node (lf 103914386186389) (lf 1035927976698888244) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 1103489670912180246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909393) (lf 7674737335355692335136) (lf 909393) (lf 909393)) (lf 1008911878707740736)) (node (node (lf 125905692565667) (lf 1035927976699134006) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697860) (lf 7305631303900850290696) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3260681) (lf 999913478834339920) (lf 3260681) (lf 3260681)) (lf 918820090991149084)))) (node (node (node (node (lf 1106053) (lf 8043600157037493141532) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 8412580091001303466042) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 101166882029576) (lf 1712209) (lf 1712209)) (lf 3162395)) (node (node (lf 95118293082253) (lf 100061195714600) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107859607) (lf 8412634141893413404744) (lf 101717107859607) (lf 101717107859607)) (node (lf 696349) (lf 5903633724897170210836) (lf 696349) (lf 696349)) (lf 3383707)) (node (node (lf 10671546515) (lf 94563637559340) (lf 10671546515) (lf 10671546515)) (node (lf 106115557105825) (lf 119855223881814) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 8191291199919214952470) (lf 131407143297191) (lf 131407143297191)) (lf 109960223064116)) (node (node (lf 12819112095) (lf 1008918473160097844) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 134705074012254) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147447) (lf 972874287676063782) (lf 8121147447) (lf 8121147447)) (lf 981896878281670732))) (node (node (node (lf 872488965) (lf 8412616103305648078876) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 1116994970223034426) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322190992) (lf 7305766411889671651336) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3391789)) (node (node (lf 1187975) (lf 918839882200645672) (lf 1187975) (lf 1187975)) (node (lf 1414164371814629418) (lf 981894678385999944) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338137) (lf 8191102047635353419796) (lf 6510338137) (lf 6510338137)) (lf 900805696441352220)) (node (node (lf 14564139169) (lf 8412616112101741101100) (lf 14564139169) (lf 14564139169)) (node (lf 14161584323) (lf 1117012562812010586) (lf 14161584323) (lf 14161584323)) (node (lf 991333) (lf 891809493577941018) (lf 991333) (lf 991333)) (lf 981884783653765174)) (node (node (lf 12953329823) (lf 1117015860944044084) (lf 12953329823) (lf 12953329823)) (node (lf 114912455598217) (lf 5534689829625983565832) (lf 114912455598217) (lf 114912455598217)) (node (lf 1121531563521802424) (lf 7674737340853250474026) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 123154362794070))) (node (node (node (lf 13221798021) (lf 1035913683047989276) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 918839882871832640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882133) (lf 7010429357724455305228) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 9731940489) (lf 1117002666804314152) (lf 9731940489) (lf 9731940489)) (node (lf 12685107357) (lf 8265123241897275113548) (lf 12685107357) (lf 12685107357)) (node (lf 141302345375905) (lf 792718206879088662) (lf 141302345375905) (lf 141302345375905)) (lf 102263909990440)) (node (node (lf 120407194820755) (lf 8486511174787770613804) (lf 120407194820755) (lf 120407194820755)) (node (lf 112713432342661) (lf 1103486371437723656) (lf 112713432342661) (lf 112713432342661)) (node (lf 129757540335786) (lf 7305676353091263610912) (lf 129757540335786) (lf 129757540335786)) (lf 1026922978950807610)) (node (node (lf 6644097059) (lf 9150449851752004452406) (lf 6644097059) (lf 6644097059)) (node (lf 8043708269824413548682) (lf 7969669054559328321544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303889002688) (lf 891817192172601406) (lf 141303889002688) (lf 141303889002688)) (lf 1117018061242564708))) (node (node (node (lf 1138699) (lf 94566456066088) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 105561572687936) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 7305631306099873546252) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 14161191059) (lf 125351037157416) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583414) (lf 1008926169741606996) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307497435301) (lf 936845489583292438) (lf 130307497435301) (lf 130307497435301)) (lf 9060728872)) (node (node (lf 720662262378037388) (lf 102260219002932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520195) (lf 1103490771094913056) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023669) (lf 7969930276531855818784) (lf 2023669) (lf 2023669)) (lf 1116998269764829248)) (node (node (lf 1026915284114751620) (lf 1116992771199778870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 6272631650169745866760) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 8191246185913173721150) (lf 3244301) (lf 3244301)) (lf 1026906483658653724)))) (node (node (node (node (lf 1597573) (lf 7084387479601361141788) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 8412616119798322495546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 909823890879496200) (lf 6510223437) (lf 6510223437)) (lf 3211553)) (node (node (lf 112710479093893) (lf 1035927976698888232) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 1008916274136907848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 8191029990041315360788) (lf 69825498701915) (lf 69825498701915)) (lf 112159246352395)) (node (node (lf 12416376981) (lf 8264961094718503436332) (lf 12416376981) (lf 12416376981)) (node (lf 141300197630113) (lf 1035953265466703958) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108012517094375590) (lf 7010483408616565243930) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 119855827861556)) (node (node (lf 14966579355) (lf 123151745450036) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 1103500669115629636) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 999900283486847014) (lf 7986798647) (lf 7986798647)) (lf 1117004866834595916))) (node (node (node (lf 1409392645) (lf 8043699236229295472668) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 1008908579568877626) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 7969876220142187741192) (lf 14698569875) (lf 14698569875)) (lf 3391797)) (node (node (lf 1695883) (lf 1008911876090232872) (lf 1695883) (lf 1695883)) (node (lf 105016045559963) (lf 9150611991234194735176) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 936849887495585812) (lf 53332690018337) (lf 53332690018337)) (lf 85771235786780)) (node (node (lf 972878685320429716) (lf 9150503889449974857772) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235342531) (lf 1035951068054077536) (lf 15235342531) (lf 15235342531)) (node (lf 8120999977) (lf 972878684917268506) (lf 8120999977) (lf 8120999977)) (lf 1035927978913873974)) (node (node (lf 15100813469) (lf 1117019159478976564) (lf 15100813469) (lf 15100813469)) (node (lf 936859236700815496) (lf 7231790284410349322248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2105533) (lf 882809992380973118) (lf 2105533) (lf 2105533)) (lf 1026940571136852058))) (node (node (node (lf 319495) (lf 9150566931048665137180) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 9150503900445091135552) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 792716007184711692) (lf 53332287332425) (lf 53332287332425)) (lf 3473729)) (node (node (lf 10805715081) (lf 1026932871938015272) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 1153045214162190496) (lf 8191048005539336503318) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 112159514787880)) (node (node (lf 8043618172539944263818) (lf 1026915281496997932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 918844288368394372) (lf 1103500665089097736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941677) (lf 891813892027105312) (lf 1941677) (lf 1941677)) (lf 1116994971498381370)) (node (node (lf 15235063971) (lf 9150485880549023481910) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082885) (lf 6125012661583527231496) (lf 114912724082885) (lf 114912724082885)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935)) (lf 1117019160754192486))) (node (node (node (lf 614411) (lf 112155286732840) (lf 614411) (lf 614411)) (node (lf 169328347856932) (lf 8412724209487914467392) (lf 169328347856932) (lf 169328347856932)) (node (lf 122060489244874) (lf 7010528436916257636364) (lf 122060489244874) (lf 122060489244874)) (lf 3482023)) (node (node (lf 12013756563) (lf 1026940568519524392) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 119855223881812) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 891813891356016662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 900814492534374444)) (node (node (lf 846764701413179532) (lf 105558888153140) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1035941177349128326) (lf 1103490771363348516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023651) (lf 7010528450110397169700) (lf 2023651) (lf 2023651)) (lf 109956934729735)) (node (node (lf 30239724216359) (lf 981884782781349942) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 6272640657369000624136) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 7969885260326791331908) (lf 3211535) (lf 3211535)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597575) (lf 837755301054070812) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 9150503897146556252218) (lf 12550774955) (lf 12550774955)) (node (lf 123709085573325) (lf 855785093397463048) (lf 123709085573325) (lf 123709085573325)) (lf 3309861)) (node (node (lf 7526974222789667537028) (lf 900822184887795752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653868811560468630) (lf 981894675970048072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 7969687075554907602964) (lf 123710025195727) (lf 123710025195727)) (lf 85771235426332)) (node (node (lf 12416376969) (lf 8264979109117012951084) (lf 12416376969) (lf 12416376969)) (node (lf 9445602264933595480224) (lf 136347898544214) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016421) (lf 7305649328194964455450) (lf 8121016421) (lf 8121016421)) (lf 126453166161972)) (node (node (lf 1318945) (lf 8456405044) (lf 1318945) (lf 1318945)) (node (lf 5436416009) (lf 6124949611188743929864) (lf 5436416009) (lf 5436416009)) (node (lf 2039929) (lf 8191210143922015158310) (lf 2039929) (lf 2039929)) (lf 123154631229524))) (node (node (node (lf 10000343173) (lf 85767679016988) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 1035930177333149754) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 8191246156226359771144) (lf 52232775721031) (lf 52232775721031)) (lf 3359031)) (node (node (lf 927828394321723526) (lf 105561572507688) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015911211163) (lf 1117002667207360584) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 7674737328758622568468) (lf 123710025179345) (lf 123710025179345)) (lf 1035913685262712860)) (node (node (lf 50031738724379) (lf 1035922479140995116) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336097181763) (lf 1117018060370149476) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040960227) (lf 7305793443383040573466) (lf 16040960227) (lf 16040960227)) (lf 100064618856502)) (node (node (lf 12953329809) (lf 8264979114614571089974) (lf 12953329809) (lf 12953329809)) (node (lf 12175202411205714526218) (lf 7969660047360073564168) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140753864851644) (lf 972886382975057990) (lf 140753864851644) (lf 140753864851644)) (lf 1026943869403299936))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 11879678096) (lf 1026926274868314176) (lf 11879678096) (lf 11879678096)) (node (lf 12691900407449987498056) (lf 792718206208000012) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211591)) (node (node (lf 14027071633) (lf 5772050472) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705591) (lf 1026932873683042380) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 7674566193072293806102) (lf 15369789603) (lf 15369789603)) (lf 119856096297000)) (node (node (lf 18143888236557) (lf 900819985864507444) (lf 18143888236557) (lf 18143888236557)) (node (lf 47833655337027) (lf 134701986775060) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 7674701306558673305632) (lf 1957999) (lf 1957999)) (lf 918839886160166976)) (node (node (lf 55528357437477) (lf 9150503894947532996662) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 7453178234893030866952) (lf 112713566560397) (lf 112713566560397)) (node (lf 3383707) (lf 972886383511928902) (lf 3383707) (lf 3383707)) (lf 85765396955164))) (node (node (node (lf 1663115) (lf 125351036878888) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 9150611986836148224064) (lf 1499191) (lf 1499191)) (node (lf 794715) (lf 936849886958714892) (lf 794715) (lf 794715)) (lf 3408249)) (node (node (lf 10182981046450943836164) (lf 1035951066443415592) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691421881) (lf 123153758814292) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449927719) (lf 7674701301061115166742) (lf 7449927719) (lf 7449927719)) (lf 981879285827190828)) (node (node (lf 6375612447) (lf 105561572507700) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 134701986955306) (lf 4899528773) (lf 4899528773)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763)) (lf 981894678989979720)) (node (node (lf 88859811084653856798556166) (lf 8486529194683838267446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 7305658325498614562824) (lf 14966989007) (lf 14966989007)) (node (lf 3195157) (lf 8191327255104513048646) (lf 3195157) (lf 3195157)) (lf 981870486713958428))))) (node (node (node (node (node (lf 286725) (lf 7084369465202851627036) (lf 286725) (lf 286725)) (node (lf 126455045701766) (lf 864793388674187322) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 792727002032717832) (lf 14966972615) (lf 14966972615)) (lf 3277079)) (node (node (lf 81000833945388945089052676) (lf 864791188308672552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957927) (lf 918844280784126024) (lf 101717107957927) (lf 101717107957927)) (node (lf 794701) (lf 7969930265536739541004) (lf 794701) (lf 794701)) (lf 3219847)) (node (node (lf 10256777031044682629126) (lf 125352782102568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197744817) (lf 136347898544212) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 8191246163922941165590) (lf 131407143526567) (lf 131407143526567)) (lf 94567060717612)) (node (node (lf 6375596055) (lf 1117002666804314164) (lf 6375596055) (lf 6375596055)) (node (lf 5973286983) (lf 134703731834954) (lf 5973286983) (lf 5973286983)) (node (lf 2023543) (lf 8191120071929467584550) (lf 2023543) (lf 2023543)) (lf 109960223506504))) (node (node (node (lf 1597587) (lf 8265006121918684200988) (lf 1597587) (lf 1597587)) (node (lf 164929764409380) (lf 1116994970223018042) (lf 164929764409380) (lf 164929764409380)) (node (lf 1008921229322191048) (lf 972878683709308936) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3309863)) (node (node (lf 647215) (lf 1116994970222805032) (lf 647215) (lf 647215)) (node (lf 136352328261814) (lf 109959619199048) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 7969714097152671875092) (lf 123160269275294) (lf 123160269275294)) (lf 819740903148535836)) (node (node (lf 14563844233) (lf 8265006130714777223212) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 9150612001129799385178) (lf 5033746499) (lf 5033746499)) (node (lf 843817) (lf 8191102050933888303130) (lf 843817) (lf 843817)) (lf 900819990092513334)) (node (node (lf 10805829789) (lf 1008926169741606964) (lf 10805829789) (lf 10805829789)) (node (lf 119311039013063) (lf 7453115184498247565320) (lf 119311039013063) (lf 119311039013063)) (node (lf 1153058410315284696) (lf 8191327237512327004198) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 9060728916))) (node (node (node (lf 13221601413) (lf 1116978477548601372) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 8486403099391829803072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 8781650052977196253192) (lf 1777753) (lf 1777753)) (lf 3440955)) (node (node (lf 2214731785) (lf 1008916274136809512) (lf 2214731785) (lf 2214731785)) (node (lf 855786745484361882) (lf 1117004865827668044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 141302345490593) (lf 8191327227616722354196) (lf 141302345490593) (lf 141302345490593)) (lf 9060122664)) (node (node (lf 102814874558611) (lf 8265123224305089069100) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 1103469878763061256) (lf 125907571876035) (lf 125907571876035)) (node (lf 130857723248842) (lf 7305649331493499338784) (lf 130857723248842) (lf 130857723248842)) (lf 981886982408585274)) (node (node (lf 2885984291) (lf 8265006136212335362102) (lf 2885984291) (lf 2885984291)) (node (lf 14698520779) (lf 7231799291609604079624) (lf 14698520779) (lf 14698520779)) (node (lf 17249018081) (lf 1071971072335528016) (lf 17249018081) (lf 17249018081)) (lf 123154363039840))) (node (node (node (lf 9740205152083120300038) (lf 1008900880973791272) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959857203) (lf 1026926274868330560) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 6272613637970259607564) (lf 136354476007624) (lf 136354476007624)) (lf 3244369)) (node (node (lf 1812127763) (lf 136347495596072) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 125351037157460) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 7969741119849947774998) (lf 1876069) (lf 1876069)) (lf 126453166161960)) (node (node (lf 103914386186381) (lf 1116992771199516724) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 1103490770692259866) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696963152) (lf 7969885240535582031904) (lf 24696963152) (lf 24696963152)) (lf 1026926277485690944)) (node (node (lf 125905692565637) (lf 1116992771199762486) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027697804) (lf 7674566185375712411656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3293449) (lf 999917876880851032) (lf 3293449) (lf 3293449)) (lf 85767544438812)))) (node (node (node (node (lf 1138821) (lf 8264961085922410414108) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 8486367067296275890234) (lf 2751782921) (lf 2751782921)) (node (lf 5436465229) (lf 855780695350951944) (lf 5436465229) (lf 5436465229)) (lf 3195163)) (node (node (lf 112710479126669) (lf 981884780365135912) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841255) (lf 9150503904843137646664) (lf 105015642841255) (lf 105015642841255)) (node (lf 630813) (lf 792716007721582612) (lf 630813) (lf 630813)) (lf 3408255)) (node (node (lf 12282159251) (lf 1008900880973856812) (lf 12282159251) (lf 12282159251)) (node (lf 106115288670369) (lf 1026943867054456918) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 8191327228716233981974) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 112159514787892)) (node (node (lf 14966595743) (lf 1117004865827602484) (lf 14966595743) (lf 14966595743)) (node (lf 5436416069) (lf 134706147754094) (lf 5436416069) (lf 5436416069)) (node (lf 8523800679) (lf 855785095410728998) (lf 8523800679) (lf 8523800679)) (lf 1026932874287022156))) (node (node (node (lf 1409359877) (lf 8486403079600620503068) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8265123232001670463546) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 8191210127429340741640) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440941)) (node (node (lf 1302673) (lf 105558753935400) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 8412724213885960978504) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 891809493175287828) (lf 6510338129) (lf 6510338129)) (lf 918820094950866972)) (node (node (lf 14564139145) (lf 9150485875051465343020) (lf 14564139145) (lf 14564139145)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (node (lf 827465) (lf 936845489851727898) (lf 827465) (lf 827465)) (lf 1008906381149601846)) (node (node (lf 15100813471) (lf 1035953265466703924) (lf 15100813471) (lf 15100813471)) (node (lf 119310502109321) (lf 5903624711100845686792) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153058410180837560) (lf 7969885246033140170794) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 126452897726550))) (node (node (node (lf 1105927) (lf 1116978477548617756) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 8043699256020504772672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 7305577262904345001996) (lf 53332287348809) (lf 53332287348809)) (lf 3375425)) (node (node (lf 10805715085) (lf 109959619084328) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 9150566957436944203852) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 7010456384819777716246) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 105562444922920)) (node (node (lf 120409073901723) (lf 9150593961442522431532) (lf 120409073901723) (lf 120409073901723)) (node (lf 125907571875973) (lf 1103489669972656136) (lf 125907571875973) (lf 125907571875973)) (node (lf 130857051963562) (lf 891809493980594208) (lf 130857051963562) (lf 130857051963562)) (lf 1035930177937129530)) (node (node (lf 11208532131) (lf 900819986804178998) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139)) (lf 125353386295396))) (node (node (node (lf 106507) (lf 100059182432296) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 8265123235300205346880) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 7969714092754625363980) (lf 122610245066907) (lf 122610245066907)) (lf 3342687)) (node (node (lf 10403111059) (lf 126450683002920) (lf 10403111059) (lf 10403111059)) (node (lf 105565935583390) (lf 1026940568519524436) (lf 105565935583390) (lf 105565935583390)) (node (lf 1099008066820260036) (lf 972874286602321942) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9329164328)) (node (node (lf 846764701413228692) (lf 1116994970222805044) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 127007486189767) (lf 134701986906148) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007267) (lf 8191327234213792120864) (lf 2007267) (lf 2007267)) (lf 105562176995392)) (node (node (lf 125355399856260) (lf 8265123229802647207990) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 792723703497785352) (lf 6376005711) (lf 6376005711)) (node (lf 3260685) (lf 7969930293024530235454) (lf 3260685) (lf 3260685)) (lf 1035913683047612444)))) (node (node (node (node (lf 1138823) (lf 837755298235498524) (lf 1138823) (lf 1138823)) (node (lf 10994466657705893576714) (lf 9150485882748046737466) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448785) (lf 936845488643768328) (lf 5436448785) (lf 5436448785)) (lf 3244321)) (node (node (lf 112711552835717) (lf 1116992771199516712) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 1026930672914825288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 6272586620770541846548) (lf 69825498701911) (lf 69825498701911)) (lf 9060384779)) (node (node (lf 14563860629) (lf 8412535047308448284716) (lf 14563860629) (lf 14563860629)) (node (lf 7121298999747529801888) (lf 1117018059967332438) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720617126) (lf 7305631313796454940698) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 123154362794036)) (node (node (lf 12819095703) (lf 125351037141044) (lf 12819095703) (lf 12819095703)) (node (lf 4899512329) (lf 1103500669249847366) (lf 4899512329) (lf 4899512329)) (node (lf 16712130791) (lf 7305766428382346068006) (lf 16712130791) (lf 16712130791)) (lf 9060401236))) (node (node (node (lf 4630618117) (lf 8265060165114212745244) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 9150611983537613340730) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860928987282) (lf 7453376393276635529224) (lf 119860928987282) (lf 119860928987282)) (lf 3424565)) (node (node (lf 1302663) (lf 1026926274868150312) (lf 1302663) (lf 1302663)) (node (lf 103916399583387) (lf 1026930674659786824) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689952801) (lf 7305793440084505690132) (lf 53332689952801) (lf 53332689952801)) (lf 85770967367708)) (node (node (lf 972878684649324680) (lf 981879282807242796) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161633475) (lf 1117015861346893920) (lf 14161633475) (lf 14161633475)) (node (lf 991305) (lf 999900282681540634) (lf 991305) (lf 991305)) (lf 1035927979182309430)) (node (node (lf 106113677893777) (lf 126452293746740) (lf 106113677893777) (lf 106113677893777)) (node (lf 972888033719779464) (lf 7305577260705321746440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007277) (lf 936853187909517374) (lf 2007277) (lf 2007277)) (lf 1035947770391609434))) (node (node (node (lf 581639) (lf 981870489130188828) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 105558888316992) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 7674521151578461880332) (lf 66526963769429) (lf 66526963769429)) (lf 3522881)) (node (node (lf 11879456905) (lf 1035940071326973992) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 9150593979034708475980) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 792721505414021142) (lf 15504023779) (lf 15504023779)) (lf 9060384808)) (node (node (lf 8043618172539877081226) (lf 9150620983040286703660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1026930679425286276) (lf 1103472078054785036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676941) (lf 936849888300892192) (lf 15906676941) (lf 15906676941)) (lf 102263642112058)) (node (node (lf 11476983971) (lf 918834385179476022) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 792718205939564552) (lf 130306155323595) (lf 130306155323595)) (node (lf 3449251) (lf 999906881764573252) (lf 3449251) (lf 3449251)) (lf 126452897923174))) (node (node (node (lf 1155211) (lf 5637570600) (lf 1155211) (lf 1155211)) (node (lf 169328347856916) (lf 8486511185782886891584) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244826) (lf 855780695619387404) (lf 122060489244826) (lf 122060489244826)) (lf 3359091)) (node (node (lf 14161240211) (lf 1117012562409111592) (lf 14161240211) (lf 14161240211)) (node (lf 21475369022) (lf 1026943867054456916) (lf 21475369022) (lf 21475369022)) (node (lf 1099008066820014244) (lf 936849887629803542) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94567060373548)) (node (node (lf 2214846491) (lf 1026926274868150324) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1103500666968145956) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 101166882258980) (lf 2023635) (lf 2023635)) (lf 109960223178824)) (node (node (lf 56628540153895) (lf 8412724203990356328502) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 792724803009429512) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303)) (lf 900805692213329948)))) (node (node (node (node (lf 1204363) (lf 7527136358968959959068) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 918836587021303866) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573321) (lf 882806691161735176) (lf 123709085573321) (lf 123709085573321)) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 918836583665713192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526455) (lf 1008916274136924232) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 6272613642368306118676) (lf 123710025195679) (lf 123710025195679)) (lf 774704906874748956)) (node (node (lf 14564139159) (lf 8412553061706957799468) (lf 14564139159) (lf 14564139159)) (node (lf 9445602264933327044768) (lf 8412724223781565628506) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913040457) (lf 6272640667264605274138) (lf 6913040457) (lf 6913040457)) (lf 136348502523956)) (node (node (lf 53330676293661) (lf 123151745466420) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286921) (lf 6272523563778688778248) (lf 5973286921) (lf 5973286921)) (node (lf 206716307161176) (lf 7674737338654227218470) (lf 206716307161176) (lf 206716307161176)) (lf 125353386082388))) (node (node (node (lf 11074084997) (lf 981870486714220572) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1116994970625966138) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 7674755336560062316552) (lf 52232775720983) (lf 52232775720983)) (lf 3424567)) (node (node (lf 1187857) (lf 918844280247222312) (lf 1187857) (lf 1187857)) (node (lf 855787295844221098) (lf 981896874993287244) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490649) (lf 7969885233938512265236) (lf 141302345490649) (lf 141302345490649)) (lf 1116978478555529244)) (node (node (lf 85231410240267290920763402) (lf 1116987273641623596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 1117019159881777254) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906463915) (lf 7453376403172240179226) (lf 15906463915) (lf 15906463915)) (lf 864793392365174842)) (node (node (lf 15100813457) (lf 8412553067204515938358) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 8191020976244990836744) (lf 120410416455883) (lf 120410416455883)) (node (lf 1720444884563640414) (lf 999907980739330118) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026943869671735392))) (node (node (node (lf 1630343) (lf 1008892086894460956) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 1035933474257272896) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 7010456379322219577356) (lf 136904298930377) (lf 136904298930377)) (lf 3260743)) (node (node (lf 14027202705) (lf 119852807913512) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672815) (lf 9150621000632472748108) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 6272631657866327261206) (lf 1892579) (lf 1892579)) (lf 123154362794024)) (node (node (lf 15944730714125) (lf 100061195714612) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1103489670777962516) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735143) (lf 7969849211738563002400) (lf 8523735143) (lf 8523735143)) (lf 105562176651328)) (node (node (lf 55528894308389) (lf 981884780365381686) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 6125039683181291503624) (lf 130306155323589) (lf 130306155323589)) (node (lf 3178761) (lf 999907981276201030) (lf 3178761) (lf 3178761)) (lf 819740897712603164))) (node (node (node (lf 1155085) (lf 126450682724392) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 1026926276613275712) (lf 30239992635415) (lf 30239992635415)) (node (lf 745557) (lf 999900281742016524) (lf 745557) (lf 745557)) (lf 3424633)) (node (node (lf 10537312403) (lf 1117015860944044072) (lf 10537312403) (lf 10537312403)) (node (lf 106115691421873) (lf 1117018059967332436) (lf 106115691421873) (lf 106115691421873)) (node (lf 6912794663) (lf 7969849206241004863510) (lf 6912794663) (lf 6912794663)) (lf 1008900883859898412)) (node (node (lf 2080595991) (lf 109956800512052) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 16443179184) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691)) (lf 1008916276754251848)) (node (node (lf 88859811120685952419553286) (lf 1026920779055136822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040730831) (lf 7453232278088559411208) (lf 16040730831) (lf 16040730831)) (node (lf 3227925) (lf 8191327260602071187536) (lf 3227925) (lf 3227925)) (lf 1008892084880834588))))) (node (node (node (node (node (lf 286739) (lf 7527091322972686172188) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 864793388808405050) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 828755799051681800) (lf 16040714439) (lf 16040714439)) (lf 3293463)) (node (node (lf 81000834017446539126980612) (lf 900819985864507432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091751) (lf 918844280918343752) (lf 105015777091751) (lf 105015777091751)) (node (lf 794653) (lf 8191327223218675843084) (lf 794653) (lf 794653)) (lf 3416479)) (node (node (lf 10256777044239291965446) (lf 1117019159478976552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115557171377) (lf 1035947767908483158) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 7674755344256643710998) (lf 135805726941383) (lf 135805726941383)) (lf 102263641554996)) (node (node (lf 6375858207) (lf 109959619084340) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 134704134488144) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523817079) (lf 101166882275366) (lf 8523817079) (lf 8523817079)) (lf 112159246417996))) (node (node (node (lf 1597603) (lf 8486367050803601473564) (lf 1597603) (lf 1597603)) (node (lf 164929764360204) (lf 102263037788218) (lf 164929764360204) (lf 164929764360204)) (node (lf 8265082710607389065360) (lf 999900281473581064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 102263037575208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 8412697192288196706376) (lf 1531963) (lf 1531963)) (node (lf 122610177917086) (lf 792724803814735892) (lf 122610177917086) (lf 122610177917086)) (lf 819740903416971292)) (node (node (lf 14564139157) (lf 9150449846254446313516) (lf 14564139157) (lf 14564139157)) (node (lf 13356277955) (lf 1026940570264436826) (lf 13356277955) (lf 13356277955)) (node (lf 8121016361) (lf 792727003240677402) (lf 8121016361) (lf 8121016361)) (lf 100064618512438)) (node (node (lf 106113677910173) (lf 119855223881780) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455614601) (lf 7674476113383164837896) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153058410315284664) (lf 855780697632653354) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 119855827861590))) (node (node (node (lf 11074183301) (lf 85770363371548) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9150485886046581620800) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348821) (lf 5534689831825006821388) (lf 53332287348821) (lf 53332287348821)) (lf 3522875)) (node (node (lf 5435957257) (lf 1026930672914726952) (lf 5435957257) (lf 5435957257)) (node (lf 12953559227) (lf 112158642438220) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 5903651740395191353366) (lf 141302345441489) (lf 141302345441489)) (lf 9328558120)) (node (node (lf 120407060603027) (lf 981879285223211052) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 134701986676744) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857723248810) (lf 7305658338692754096160) (lf 130857723248810) (lf 130857723248810)) (lf 981886982677020730)) (node (node (lf 2886000675) (lf 8412580088802280210486) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 7305586267904576503816) (lf 14698537163) (lf 14698537163)) (node (lf 17249018049) (lf 999917876343980120) (lf 17249018049) (lf 17249018049)) (lf 1035953267949748324))) (node (node (node (lf 13490069641) (lf 1035922479140667432) (lf 13490069641) (lf 13490069641)) (node (lf 3959873587) (lf 1035933474257289280) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 792721504742932492) (lf 1794139) (lf 1794139)) (lf 3178841)) (node (node (lf 10403094675) (lf 8456405032) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309471) (lf 126450683002964) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 8191102048734865047574) (lf 6778560549) (lf 6778560549)) (lf 136348502523944)) (node (node (lf 103914654638221) (lf 100064014286900) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 1103472079396962336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 8191246169420499304480) (lf 974899) (lf 974899)) (lf 1035933476472012864)) (node (node (lf 94569074278532) (lf 100064014532662) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062962225558880396) (lf 7969714090555602108424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178765) (lf 7674737351848366751806) (lf 3178765) (lf 3178765)) (lf 981870486713860124)))) (node (node (node (node (lf 1204357) (lf 9150404801462079504412) (lf 1204357) (lf 1204357)) (node (lf 2751766537) (lf 9150449853951027707962) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412361) (lf 882802293115224072) (lf 53331750412361) (lf 53331750412361)) (lf 3244315)) (node (node (lf 112711552868493) (lf 1008906378532012072) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617327796375) (lf 918844283602698312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 7305586274501646270484) (lf 1826911) (lf 1826911)) (lf 3441023)) (node (node (lf 12282224791) (lf 1116987273641361452) (lf 12282224791) (lf 12282224791)) (node (lf 141300197695665) (lf 1035951066443415638) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846502) (lf 6272613645666841002010) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9060384820)) (node (node (lf 10671579287) (lf 5772050484) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 134703463465030) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800663) (lf 891813892429758502) (lf 8523800663) (lf 8523800663)) (lf 1035940073541779532))) (node (node (node (lf 2483101701) (lf 9150485866255372320796) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059301) (lf 8412724206189379584058) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229187940496) (lf 7305793433487435923464) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3457325)) (node (node (lf 1695889) (lf 105558888153128) (lf 1695889) (lf 1695889)) (node (lf 1414162721943142426) (lf 9150593976835685220424) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 972874286468104212) (lf 6510338081) (lf 6510338081)) (lf 918820095219302428)) (node (node (lf 828750302433935496) (lf 918828887621337132) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13624729795) (lf 1026943868799320160) (lf 13624729795) (lf 13624729795)) (node (lf 827433) (lf 891813891624452122) (lf 827433) (lf 827433)) (lf 1008906381418037302)) (node (node (lf 10805813393) (lf 1117018059967332404) (lf 10805813393) (lf 10805813393)) (node (lf 972891882211819716) (lf 6124985639985762959368) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105589) (lf 118759605272664) (lf 2105589) (lf 2105589)) (lf 136348502523990))) (node (node (node (lf 73735) (lf 8265123215508996046876) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 8265060184905422045248) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 7969660049559096819724) (lf 66526963769431) (lf 66526963769431)) (lf 3408193)) (node (node (lf 11879456909) (lf 112155823800360) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 981896877409255500) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564909216) (lf 7305604289999667413014) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 109960223064104)) (node (node (lf 6862900449933387776138) (lf 1008900882987483180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 1103490769484300296) (lf 125907840311429) (lf 125907840311429)) (node (lf 1941733) (lf 909823892490108960) (lf 1941733) (lf 1941733)) (lf 1035930178205564986)) (node (node (lf 11476967587) (lf 8412616117599299239990) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 5903651732698609958920) (lf 44535388872717) (lf 44535388872717)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 125353654730852))) (node (node (node (lf 221195) (lf 105557411659816) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 8412697187890150195264) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 792723703766220812) (lf 122610245001371) (lf 122610245001371)) (lf 3285391)) (node (node (lf 12013723795) (lf 136347495612456) (lf 12013723795) (lf 12013723795)) (node (lf 105565935550622) (lf 1035947767908483156) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820260004) (lf 999895884366594070) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 94567328546860)) (node (node (lf 846764701413228684) (lf 102263037575220) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 927851487757353094) (lf 134702523777060) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007251) (lf 6272640672762163413028) (lf 2007251) (lf 2007251)) (lf 918844284206678088)) (node (node (lf 1026915284114751620) (lf 8486484158687564480566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 7010501413119470108680) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 8191291221909447508030) (lf 3326221) (lf 3326221)) (lf 1116978477548240924)))) (node (node (node (node (lf 1204359) (lf 8043618171436002656284) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 918836584202731578) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223433) (lf 972874285662797832) (lf 6510223433) (lf 6510223433)) (lf 3277089)) (node (node (lf 112711552966797) (lf 100064014286888) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 1035937872303784008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 7010456383720266088468) (lf 69825364451415) (lf 69825364451415)) (lf 9060401163)) (node (node (lf 12416458903) (lf 9150404810258172526636) (lf 12416458903) (lf 12416458903)) (node (lf 9445602264933595545776) (lf 125352782102614) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 7969714100451206758426) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 125353654517812)) (node (node (lf 14966841503) (lf 126450682986548) (lf 14966841503) (lf 14966841503)) (node (lf 5973352521) (lf 5682227753418909384712) (lf 5973352521) (lf 5973352521)) (node (lf 16712130743) (lf 7453340380972290916390) (lf 16712130743) (lf 16712130743)) (lf 119855827861588))) (node (node (node (lf 4630683653) (lf 8412634117704157593628) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1026922978078392378) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385285) (lf 7674737322161552801800) (lf 5973385285) (lf 5973385285)) (lf 3473717)) (node (node (lf 1695879) (lf 1035933474257109032) (lf 1695879) (lf 1695879)) (node (lf 105015911276715) (lf 9150620998433449492552) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288929) (lf 7969876226739257507860) (lf 6510288929) (lf 6510288929)) (lf 981870490002604060)) (node (node (lf 972878685320429704) (lf 1008900880974118956) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235375299) (lf 9150621013826612281444) (lf 15235375299) (lf 15235375299)) (node (lf 991273) (lf 7674701303260138422298) (lf 991273) (lf 991273)) (lf 1116992772206690358)) (node (node (lf 123705863938193) (lf 136347898544180) (lf 123705863938193) (lf 123705863938193)) (node (lf 972891882211819656) (lf 7453151213295266594824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007229) (lf 972881984928546878) (lf 2007229) (lf 2007229)) (lf 1117012563684425818))) (node (node (node (lf 1122439) (lf 8412724189696705167388) (lf 1122439) (lf 1122439)) (node (lf 105564995944592) (lf 981890277923520576) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865737) (lf 6125012663782550487052) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 14026940553) (lf 1117004865827602472) (lf 14026940553) (lf 14026940553)) (node (lf 69823350956091) (lf 1008918475173527628) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876195) (lf 7010483406417541988374) (lf 1876195) (lf 1876195)) (lf 9060401192)) (node (node (lf 1286173) (lf 1116987274044571692) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 134701986709516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 999900283084193824) (lf 15906676909) (lf 15906676909)) (lf 102263910547514)) (node (node (lf 1351717) (lf 8265060179407863906358) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 828747002958528520) (lf 114912724082829) (lf 114912724082829)) (node (lf 3482023) (lf 909835988728627270) (lf 3482023) (lf 3482023)) (lf 126453166358630))) (node (node (node (lf 1269899) (lf 119852807651368) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 1008911878103760960) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489179290) (lf 891809492638416908) (lf 122060489179290) (lf 122060489179290)) (lf 3252619)) (node (node (lf 1220629) (lf 119855223881768) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 1035951066443415636) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 999900282413105174) (lf 1892455) (lf 1892455)) (lf 94567328809004)) (node (node (lf 2214846487) (lf 1035933474257109044) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 134701986922534) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023603) (lf 855780697230000164) (lf 2023603) (lf 2023603)) (lf 109956934729739)) (node (node (lf 30239724199971) (lf 9150593966940080570422) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (node (lf 3260687) (lf 7969930297422576746566) (lf 3260687) (lf 3260687)) (lf 918820090991247388)))) (node (node (node (node (lf 1335435) (lf 864776895999770652) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 981886979388637242) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556937) (lf 891813890416492552) (lf 123709085556937) (lf 123709085556937)) (lf 3211559)) (node (node (lf 7527046286980976582794) (lf 102260219002920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136902151184567) (lf 1026930672914841672) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373646) (lf 792721505279803412) (lf 123160269373646) (lf 123160269373646)) (lf 774704907143184412)) (node (node (lf 12416458901) (lf 9150422824656682041388) (lf 12416458901) (lf 12416458901)) (node (lf 9445602263833815416992) (lf 8486511200076538052698) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040425) (lf 7010510430214329516058) (lf 6913040425) (lf 6913040425)) (lf 136348770959412)) (node (node (lf 10625612834976808796176) (lf 126450683002932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912455614661) (lf 792710509358055432) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303956299993) (lf 7969885243834116915238) (lf 141303956299993) (lf 141303956299993)) (lf 126452897726548))) (node (node (node (lf 13221568645) (lf 1008892084881096732) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 900825484228100160) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 7969930263337716285448) (lf 48934106488855) (lf 48934106488855)) (lf 3522871)) (node (node (lf 1140957193) (lf 109956800512040) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844221082) (lf 1008918473160163404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025179297) (lf 8191246162823429537812) (lf 123710025179297) (lf 123710025179297)) (lf 1116978478823964700)) (node (node (lf 85232590831888008332066826) (lf 94566456393772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1103458883646619656) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040878251) (lf 7674737332057157451802) (lf 16040878251) (lf 16040878251)) (lf 900822189115768890)) (node (node (lf 15101075617) (lf 8486340043499488362550) (lf 15101075617) (lf 15101075617)) (node (lf 13893214411) (lf 6124994647185017716744) (lf 13893214411) (lf 13893214411)) (node (lf 1720444884563640382) (lf 1071965574777389126) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035951068658057312))) (node (node (node (lf 9740061023700435124228) (lf 9150611967044938924060) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12886352016) (lf 1116998268757901376) (lf 12886352016) (lf 12886352016)) (node (lf 15101272265) (lf 7305604284502109274124) (lf 15101272265) (lf 15101272265)) (lf 3342663)) (node (node (lf 1204243) (lf 123151745450024) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 1035940072937799756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 792724803948953622) (lf 15504007363) (lf 15504007363)) (lf 125353386082344)) (node (node (lf 18143888187405) (lf 100061329932340) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 1103472078725873686) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 8191210140623480274976) (lf 16040911055) (lf 16040911055)) (lf 105562176667712)) (node (node (lf 55528894341157) (lf 1008906378532257846) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 792721504474497032) (lf 114912724033677) (lf 114912724033677)) (node (lf 3211529) (lf 999910180299456586) (lf 3211529) (lf 3211529)) (lf 864776894657396764))) (node (node (node (lf 42334217707533) (lf 136347495333928) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307581975) (lf 9150620994035402981440) (lf 34638307581975) (lf 34638307581975)) (node (lf 745549) (lf 7305793435686459179020) (lf 745549) (lf 745549)) (lf 3449251)) (node (node (lf 10537312389) (lf 123153758814248) (lf 10537312389) (lf 10537312389)) (node (lf 106115691389105) (lf 125352782102612) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 8191210135125922136086) (lf 61029808365639) (lf 61029808365639)) (lf 1026915282369413164)) (node (node (lf 4228112411) (lf 109956934729780) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 134702926528574) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108019663920054450) (lf 8191327236412815376420) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026930675263766600)) (node (node (lf 88859811120685952352403462) (lf 9150620988537844842550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 7674593206973476683784) (lf 13893198023) (lf 13893198023)) (lf 3162391) (lf 1116978477548339228))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819740899725983772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8265006138411358617658) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 7305676339897124077576) (lf 16040845519) (lf 16040845519)) (lf 3326231)) (node (node (lf 112709673787525) (lf 918834384642424872) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015777091735) (lf 8265060189303468556360) (lf 105015777091735) (lf 105015777091735)) (node (lf 696397) (lf 5682272796012252938260) (lf 696397) (lf 696397)) (lf 3359103)) (node (node (lf 84023517546408279781031942) (lf 136347898544168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557171361) (lf 1117012562409111638) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941351) (lf 7969930271034297679894) (lf 135805726941351) (lf 135805726941351)) (lf 105562444922932)) (node (node (lf 10805829787) (lf 112155823800372) (lf 10805829787) (lf 10805829787)) (node (lf 4899528713) (lf 134704671359064) (lf 4899528713) (lf 4899528713)) (node (lf 8121147479) (lf 891809494383247398) (lf 8121147479) (lf 8121147479)) (lf 112159514853452))) (node (node (node (lf 7158066364012550996100) (lf 864776898818342940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1035930175722405946) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 1071957875511640072) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244331)) (node (node (lf 1187979) (lf 900825483422728232) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 9150566955237920948296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7305658332095684329492) (lf 1843297) (lf 1843297)) (lf 837755301658050588)) (node (node (lf 12416458889) (lf 900814489246040108) (lf 12416458889) (lf 12416458889)) (node (lf 13624713411) (lf 9150621008329054142554) (lf 13624713411) (lf 13624713411)) (node (lf 6912811049) (lf 7305676349792728727578) (lf 6912811049) (lf 6912811049)) (lf 100064618528822)) (node (node (lf 123705863954589) (lf 1026943867054456884) (lf 123705863954589) (lf 123705863954589)) (node (lf 119311039013061) (lf 8190984947447971807240) (lf 119311039013061) (lf 119311039013061)) (node (lf 9445854497302812229816) (lf 972878685991010346) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 119856096297046))) (node (node (node (lf 13221666949) (lf 1008892084881113116) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 918839882737614912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106603593) (lf 6272559594774731063308) (lf 48934106603593) (lf 48934106603593)) (lf 3309887)) (node (node (lf 5436088337) (lf 1035937872303685672) (lf 5436088337) (lf 5436088337)) (node (lf 12685107373) (lf 1035940071327055948) (lf 12685107373) (lf 12685107373)) (node (lf 123709622460577) (lf 6125012669280108625942) (lf 123709622460577) (lf 123709622460577)) (lf 100064886702120)) (node (node (lf 120409073885339) (lf 8412724198492798189612) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 134702523547656) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857723052202) (lf 8191102054232423186464) (lf 130857723052202) (lf 130857723052202)) (lf 1008908580172857402)) (node (node (lf 3422871587) (lf 8486367065097252634678) (lf 3422871587) (lf 3422871587)) (node (lf 14698504387) (lf 7674521149379438624776) (lf 14698504387) (lf 14698504387)) (node (lf 17248821441) (lf 1071975470382039128) (lf 17248821441) (lf 17248821441)) (lf 1117018060974129252))) (node (node (node (lf 900799099506311300) (lf 1116987273641295912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550856883) (lf 1116998268757917760) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7010483400919983849484) (lf 52232909840411) (lf 52232909840411)) (lf 3277145)) (node (node (lf 12013707411) (lf 123151745466408) (lf 12013707411) (lf 12013707411)) (node (lf 864796144299327646) (lf 136347495612500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 125909316706469) (lf 7674611229068567592982) (lf 125909316706469) (lf 125909316706469)) (lf 136348770959400)) (node (node (lf 103914386137229) (lf 900822184887795764) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986883) (lf 134701986873376) (lf 113812943986883) (lf 113812943986883)) (node (lf 1666396739890462770) (lf 7674755349754201849888) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035933476740448320)) (node (node (lf 125355869642914) (lf 1035927976699150390) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062963875027648652) (lf 6125057697579801018376) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195149) (lf 7969885257028256448574) (lf 3195149) (lf 3195149)) (lf 1008892084880736284)))) (node (node (node (node (lf 1335429) (lf 819740902544556060) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 900822185827434554) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 891809492369981448) (lf 5436448841) (lf 5436448841)) (lf 3178785)) (node (node (lf 95118293049477) (lf 1026920777309929512) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 109956934828104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 7674521155976508391444) (lf 53332690034775) (lf 53332690034775)) (lf 3539327)) (node (node (lf 819742003734659206) (lf 819749695819005996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695649) (lf 1117015860944044118) (lf 141300197695649) (lf 141300197695649)) (node (lf 1071983720075411622) (lf 792721505682456602) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060401204)) (node (node (lf 12819095707) (lf 119852807913524) (lf 12819095707) (lf 12819095707)) (node (lf 5973286981) (lf 1103490773510832196) (lf 5973286981) (lf 5973286981)) (node (lf 8523800631) (lf 972878685722574886) (lf 8523800631) (lf 8523800631)) (lf 1035940073810214988))) (node (node (node (lf 4630585349) (lf 918820091528314908) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 7674728314962298044424) (lf 14698569923) (lf 14698569923)) (lf 3375413)) (node (node (lf 1302667) (lf 981890277923356712) (lf 1302667) (lf 1302667)) (node (lf 105016045559979) (lf 8486529204579442917448) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018385) (lf 891813891221798932) (lf 53332690018385) (lf 53332690018385)) (lf 85770967351324)) (node (node (lf 972865490509791368) (lf 8265060173910305767468) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161600707) (lf 9150621011627589025888) (lf 14161600707) (lf 14161600707)) (node (lf 8121000009) (lf 936849887898239002) (lf 8121000009) (lf 8121000009)) (lf 1026920779659116598)) (node (node (lf 12953329821) (lf 125352782102580) (lf 12953329821) (lf 12953329821)) (node (lf 7969930299079227113608) (lf 828743704423596040) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105581) (lf 122058140155998) (lf 2105581) (lf 2105581)) (lf 9060728918))) (node (node (node (lf 188423) (lf 8412697168098940895260) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 8486421113790339317824) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 6272568601973985820684) (lf 66526426882121) (lf 66526426882121)) (lf 3440961)) (node (node (lf 14026940557) (lf 1008918473160097832) (lf 14026940557) (lf 14026940557)) (node (lf 12684992669) (lf 8412724216084984234060) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564843680) (lf 7674539171474529533974) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 112159246352424)) (node (node (lf 8043492070650799079562) (lf 9150611975841031946284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026932878649893058) (lf 1103492968507588616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941709) (lf 936845490254381088) (lf 1941709) (lf 1941709)) (lf 1116994971229945914)) (node (node (lf 12013838499) (lf 8486403093894271664182) (lf 12013838499) (lf 12013838499)) (node (lf 5436448781) (lf 6051225685288554807304) (lf 5436448781) (lf 5436448781)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391)) (lf 1117019160485757030))) (node (node (node (lf 352267) (lf 109955995041832) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 8486484164185122619456) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 6272640659568023879692) (lf 120410684874907) (lf 120410684874907)) (lf 3457393)) (node (node (lf 14161207443) (lf 1008926169741606952) (lf 14161207443) (lf 14161207443)) (node (lf 105015844192414) (lf 1117012562409111636) (lf 105015844192414) (lf 105015844192414)) (node (lf 1099004218327990436) (lf 1071953478404653078) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 819749699509993516)) (node (node (lf 846763051944411276) (lf 900825483422728244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486430125394151096454) (lf 1103489671851704356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007219) (lf 792724804888477732) (lf 2007219) (lf 2007219)) (lf 109960223162440)) (node (node (lf 125355869642884) (lf 9150566945342316298294) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 7305649318299359805448) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383)) (lf 85770363011100)))) (node (node (node (node (lf 1335431) (lf 8264979100320919928860) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 8265060181606887161914) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 999895883427069960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 864793387331960872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651826838) (lf 1117002666804412488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 7305604288900155785236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 85770966990876)) (node (node (lf 14563942551) (lf 837764094328520748) (lf 14563942551) (lf 14563942551)) (node (lf 9445602264933595545760) (lf 126452293746774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 792723704705744922) (lf 843877) (lf 843877)) (lf 126452897726516)) (node (node (lf 8191210140627843104918) (lf 136347495596084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852041) (lf 5903588682303826657288) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 7969849215037097885734) (lf 16577781943) (lf 16577781943)) (lf 123154362794068))) (node (node (node (lf 9463472261) (lf 9150503880653881835548) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 9150620990736868098106) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 7969885227341442498568) (lf 48933972254741) (lf 48933972254741)) (lf 3522869)) (node (node (lf 1695903) (lf 1116998268757737512) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 1035937873914544200) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 7453376399873705295892) (lf 53332287299617) (lf 53332287299617)) (lf 1008892087766876188)) (node (node (lf 1269787) (lf 1026915279752036396) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1035953267077333092) (lf 1613893) (lf 1613893)) (node (lf 598057) (lf 8191210137324945391642) (lf 598057) (lf 598057)) (lf 1116992772475125814)) (node (node (lf 123708011454621) (lf 837769591886659638) (lf 123708011454621) (lf 123708011454621)) (node (lf 972891882211803272) (lf 7674512142180183867400) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941693) (lf 936857585956028486) (lf 1941693) (lf 1941693)) (lf 119855828156506))) (node (node (node (lf 1237127) (lf 8486511165991677591580) (lf 1237127) (lf 1237127)) (node (lf 12886352044) (lf 1008911876090396736) (lf 12886352044) (lf 12886352044)) (node (lf 66526963769417) (lf 6272586616372495335436) (lf 66526963769417) (lf 66526963769417)) (lf 3162439)) (node (node (lf 11879587985) (lf 112158642372648) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956087) (lf 9150611993433217990732) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 7305631311597431685142) (lf 15369789635) (lf 15369789635)) (lf 119855827861544)) (node (node (lf 18143888236565) (lf 837769590141796404) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649892996) (lf 1103490769752735756) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906480301) (lf 7305766425083811184672) (lf 15906480301) (lf 15906480301)) (lf 900825487650652224)) (node (node (lf 29140078370853) (lf 8486421108292781178934) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 7305604282303086018568) (lf 130305886871749) (lf 130305886871749)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567)) (lf 136348502573176))) (node (node (node (lf 1400971) (lf 123151745187880) (lf 1400971) (lf 1400971)) (node (lf 169328347742228) (lf 8486529200181396406336) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410617757850) (lf 891813890684928012) (lf 120410617757850) (lf 120410617757850)) (lf 3375481)) (node (node (lf 46732801187861) (lf 1026943867054456872) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475368992) (lf 1117015860944044116) (lf 21475368992) (lf 21475368992)) (node (lf 7449927751) (lf 7305766419586253045782) (lf 7449927751) (lf 7449927751)) (lf 94567328825388)) (node (node (lf 4228128799) (lf 1116998268757737524) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 1103500667102363686) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 999895885306118180) (lf 1859795) (lf 1859795)) (lf 109960491614280)) (node (node (lf 88858040197222780681601030) (lf 1008906380545622070) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 7010510420318724866056) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 8191291226307494019142) (lf 3326223) (lf 3326223)) (lf 85767544537116)))) (node (node (node (node (lf 1597579) (lf 864776896133988380) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1008908577555513402) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 909828288926007304) (lf 123709085556881) (lf 123709085556881)) (lf 3227943)) (node (node (lf 253969) (lf 1008908577555300392) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 1035937872303800392) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373598) (lf 7010483405318030360596) (lf 123160269373598) (lf 123160269373598)) (lf 85770967089180)) (node (node (lf 14563942549) (lf 864785692092792876) (lf 14563942549) (lf 14563942549)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 991335) (lf 7305658335394219212826) (lf 991335) (lf 991335)) (lf 9060728884)) (node (node (lf 10625756950164884652048) (lf 136347495612468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119310502125765) (lf 828739306377019400) (lf 119310502125765) (lf 119310502125765)) (node (lf 141303956299961) (lf 8191246172719034187814) (lf 141303956299961) (lf 141303956299961)) (lf 136348502523988))) (node (node (node (lf 10000375941) (lf 1026906483659014172) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 900825484362317888) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 8191291192222633558024) (lf 47834326425623) (lf 47834326425623)) (lf 3359035)) (node (node (lf 2214731789) (lf 109956934729768) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844155546) (lf 1026932871938080844) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490641) (lf 7674755343157132083220) (lf 141302345490641) (lf 141302345490641)) (lf 85770967695388)) (node (node (lf 102815008792731) (lf 1035922479141011500) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 1103463281693196296) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040681643) (lf 7969885237237047148570) (lf 16040681643) (lf 16040681643)) (lf 102263641767994)) (node (node (lf 8265006124671624773776) (lf 9150422830154240180278) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 792716006916276232) (lf 120410282221763) (lf 120410282221763)) (node (lf 1720444884563509310) (lf 936859784979284042) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1035951068926492768))) (node (node (node (lf 9740205138888510980100) (lf 9150620974244193681436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 105561572671552) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 7674539165976971395084) (lf 16711950553) (lf 16711950553)) (lf 3195211)) (node (node (lf 1543675923) (lf 125351037141032) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405495) (lf 1117004866230616140) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859779) (lf 828753600967917590) (lf 1859779) (lf 1859779)) (lf 125353654517800)) (node (node (lf 103914654638235) (lf 1008906378532012084) (lf 103914654638235) (lf 103914654638235)) (node (lf 98530627489893313900199942) (lf 134701986791446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040902862) (lf 7305793446681575456800) (lf 16040902862) (lf 16040902862)) (lf 981890281211904064)) (node (node (lf 88255274378863047984037892) (lf 1026920777310175286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 828750301493461000) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227913) (lf 972891881070067792) (lf 3227913) (lf 3227913)) (lf 900805692213231644))) (node (node (node (lf 42334217805837) (lf 8456142888) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578662) (lf 1035933475868033088) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745501) (lf 7674737324360576057356) (lf 745501) (lf 745501)) (lf 3539321)) (node (node (lf 85771907383428) (lf 1035953265466703912) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691389089) (lf 1117019159478976596) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 7969876227838769135638) (lf 61029808136231) (lf 61029808136231)) (lf 1035922481624170540)) (node (node (lf 6375596059) (lf 1026930672914726964) (lf 6375596059) (lf 6375596059)) (node (lf 5436416071) (lf 134703329181764) (lf 5436416071) (lf 5436416071)) (node (lf 2040053) (lf 7010528451209908797478) (lf 2040053) (lf 2040053)) (lf 1035937874518523976)) (node (node (lf 127005875298467) (lf 1035927978309894198) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 8191102041038283653128) (lf 14966972619) (lf 14966972619)) (lf 3211543) (lf 85770363109404))))))
set_option maxRecDepth 524288 in
private def p20669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c12e4ec980ae064c05c4ec7860a16e2762c54f0a913b0e72182f29d8313542754ebd85d60bb41648ebc9d7f0a9c0be813a9d7b099c1604ebb85c202e274dc1951d353ae60ca8cc29d6f157c75ac4db0a913ab60cf80831d13179c3084e6189aa152272dc5fb0bd1388e13182a89c3f09c4344ce4b0d0b193417946218c4207f211fc23f047a16e2341c32506d91a0600b81e48cfb177c030424587ee0dc2120c2450b6e0902065c041019608f40b280968657153c2dc42978aa2091a147c32b065215f2052c28f0aea0a5a028c051014919d60238e22842301bc108467384a23982336c3ef1cb519ae0358e888cd305d4756408580d60212109c24d0425199e02281e48cab15fc70f4061809a018202ec04d00b9017e026805e80c70134031413b80da04ea0fbc05103ed04f6036813c86c3014c1b0408180d602021dcc07107710d7e029835e86cb014c1b2436380a60d8a0fec05103f907e602881f8820f013c0834103809e040a082c04f020904060278100810701ac041463b8cfa18ea314c6850c51001e33a80068bf719d42fd45ef8d0217ba329c6550ca5191632a86448c6f195431b45678d12159a324c6490cd5186633486188c2f19b433346158cda18522e5c6830b95173634186168acf19cc2b340078b9a001a2e5c5cb000d395e071804f1cad3ac60b98eb08b5715fc2d54e258afe3892718c0771c61389e2bf8e269c3b036470e43c980f20f2204dc073013513b62c084ec84030164100420580b20812101c0590405087603b821c9c1701dc70545a38afe168a1b7c05b06dd043e02b810e813301cc04c409780e6025a04ec073013913ae2c084ea89e7160427944ef8b0213ba278c58109e1019e02a80668b4b15fc2d245a98afe16a22d3c57f0b4d380e03a8e02829f01d40a7414d80ea0532714c32d1c51386e01d8e1a9d67154c2dc4eb180da03840ab813a9d5f137c013467187ba109a323c6350c5b19c4316437180b60dc218dc6690c8d0c4e18d85b10625182634086089d5b037c0804eab80460d52754c07503223a6a753c0d304b93a9606b82589d47072c0f54ea1815602b42524e9f80aa00ec03344038806145274ec45d09a13a6e06d881187f202e232bc80105ae20420fdc6570bb502960fd80a48cbf1a0c32f4e9980ee02e22fac0a50bea040a730c17d00da398274bc0ad04b1000613e80009cc3038c13e8e60810b00a40424e4f815a0972440c5df0c4d188e263842a8bef17dc05245f385a606722f7c5ef0149001616a888080070134103802d00b9000602680010cd2188c0fb80050006393a000c04d0bc6181400041fb8be607ea74ac21f04a93a4e300860c9d230734123465d8c921972747c041045e3a360e681e48be317c40524e51854e0294728813a8cc3029420b86610bdd3a2e73982f68c07072c3014e63808a398a744c04d017a020402f8e878bbe17a2108c2a704213a160c782ea9d0701bc10846318d0a18c2740c2d505e539fe1218249019a097273ec68b0c831a143204e7b809a030c0ba819d020218043094e798156097273bc0d704b939b613182d51cd9189603980cd046a189273ac1bd09a139ce33d864e9ce308d412c467b8cfa19ea737c26304e539b61558e4785e618fe723863e9cd7163424985be9cd3098c1384e6784ca0b6415546878d121a1c7264e6587f602e2731c1cb03c9177e33a85de9cc3013c05285f5020d3976344863e8c6318c413845e78d06179a312c041012d084e0378051038a3974109861d8c3a187e34186248be717cc30f4e5f80a239722e8c65d014a17442fb4e5d838a07e272dc32308820d92000c05d0002040272cc3f50171186e2fa80a48b9f173c05246018cea18022fac6010be719d42f945cf8b9e17d22fec6810bf9180e02c82850401173e2e78603020117e62fc861a9caf05ec0804e558d02186a305c6830c15394e1ff84a48caf1a0432b4e518c161a0c2f8430186020baa0a8c07502a11886301866d0c41393e080805d1c2b17f42fcc6810bb507be34185f883cf079c00781ee8cdf01640e582008bab1754337463d802200940f2403d807a38520a9c07502a5175e2eb863c9c7f38fc31f4ce383e6338a2ecc5d90d0d39362c285be9c971a1431845d38cf6174c32782f28bb3176433b859a9c9316542bf85c5053a169a723c5d90c9539162c785be9c87192c31cc6890c7118ce31982f50ba6193a720c6871c7f1a243174e3d928e120449b4e3b84c207cc13f4e398cfa18ca71bc56b1c1910b62a783c307c1108e21180ad085938d62c782d704fd38ce006802306a138c60e6822d0439385e1968e169c5f38bc61e837f186d16ae2e185aa9c5f0e541c18c349c5b0b1c1604e2b859616e21b6c05b06d9196e32d866d0c05074605880b5004d073e0e781d10af938a602d83fd06d9330e20380b89923330c648843d1979389e2e285aa9c4b164c2d44e23804603fa710c0a9016606fa70fc45b0b55387626083f90855386e02a80d300cd386606b830b04b9198634086609c2f01e41fe83c8899313242dc449f897e16e224ec49f016e127270ac05501aa0ea40334e138aae15b4708c2cf0b71383e2b68e0d859a16e2705c1d30439382620d84210171381e2de86771c0b1a243434e0381e6053a700c5890b3537fe2cd856504e137f613282d30551103e207841515a5) (ReplayFast.packedGroup 6 0x165414a86ed04ce0baa7a8c55b0b753d3e130858f1c8a1a2c3468e4b0c7609c4104827e9e9b0b5c7228f4b85e63d26329868e9e170b3c7854f47828e05aa7a2c0a904b93d0e16283189e831d8479fc4810eb53cf61038d729e771ea424087929e1b1dec240876e8e571cac77ec4810e493ad63de84810f393aae02d805919253a1e36d84810da5324e26985108cfb02d4054842a8cc716d464945418a7e15042854417882e19f43314e3189b6152a715c55d09b6142a6b8c327079135b604b8d25859216e219ac3350af9345e05480a7064e011c01341fd849a07f2686c04706a9336e077810e993703240334c8982c23bf2643c2cf02da05c4072815298e70b147864c7180ae01540de812e98df0b142dc43b78b8e38aa122c3b3048a0eda636c16d02d600fc04d4c639c62398262cc3c307c9313e26984ea988b16bc1de83e28f330b3c2ab8095048d1e1e1a1834b004d1cb60068eaa8def0b5c17a46f580f201dc75a46ef80f201dc29485351cc21b7a376c5c50b491b66058807900ee15c42c981e88d7b01e403a84748d6f007410046ad88be169a34ec69d1e761ab435b84890f311ade34e8f3b0d5a1adc358848b0f0d1ade34e8f3b09121ab235ac41d09a11ac603c80771cc201cc00f800b0d691ab603c8073003e002c03b86b70d62121c3568e610d6b153c376469d890a3cec24086b083d3157c2a5413985421af409c81e90d6a1bbc36c869c8ddb0f941f1841d06a51a7613285890dea1a7437684490ded1bb637680f70e2b09cc37dc6370cfe166a36cc2ff0df6120437a46b58d6a15441658073001601dc00e81eb04911ad635a830d05961b462c085550b711ad6165807300ee091c120855518b507a615081e90d791a9613082728d4301cc03a816e82730a8435e813903d10bfe166807300ea321a0f4c5350d9104e600d821f00f2002c03b801d02720c2c17f86a10d4a345c73081e88d4301dc03a8d2485ff3cec0de82fe861f088463942ff860e0c3c17f830b003a080410f8079001601dc0f286a10da21ad41538e610e1635d2368c4850e591ad610f800b003a07940398077188a1c2c2c085b90aa61b4403f8c6f189e09f463841399e761b6438a821f014e343412c8c5700f201dc73080b10d6a04e42a787899d6e151a09cc6ad02721e2235ac47d0d6a1ec262bc0b1015e01e403a8c47894611d238ac21f0016007438a8c890d4a079468b4715843e029c03b807504b23492352c07300ea088462c46a1843e002c00e81e5040201dc35286990d42075c68b8c45054e35d236cc2a10d7a3cec36c85350d311b6610f800b003a311c0f2830505f23cec03c80771d0e1b6462482a71cc2345c385c70b03ae077436f470b8d8a076438a46d18da2075c3854c478b8e087c05780a704b20bbc18c46d980ee315c36c815902b6326a36ccc5700e601dc623815718c51ad6039847d0d6a1b6403f81d918d9322610f8c94990f06dc0b64c459ae2336c13e8d6c8f43321c622815919111af679d86bd09121e8268bc0751a2d3cee166807300ea06bc0b64d0d801600740f24c9f8a5a1b9a00dc0af0036043a649ced30491315e039807700ea315c686815d1925319e12380a704b907ee1f681fa98b7002c00e81ea989301cc03a85d79892175a140c589050131266248c9f02b6319a2ebcc5b1a210a06140859b0bae19fa79cc42b07c53a1e00d800b01fd0216014805f1d0e021279bc1af062d3cd60d8816c98bf05740ab8c5e992b029c12c4c5b992a057462d4c4982ae05646244c6b82b631aa799c1d304053cc60e582029e5f3bdc16780989e5b128c05584289e57038c2fa4f29896212dc61f4f27807e0334115809a9e4b063c15c814c9e47162c2de4f21831202e278fc1cd043937fe17a864d0c9e392c33d8dfe8d0f1a1c33b478b9e3e1db419f878a9e3f0d0419d877c9e3b152c2a783c89e3705ec071813a9e33153c2a245f5809e17d2749c17b02763a4c081488191023a0a78bc049004d070e0e182211d05137626e8f158b2e15f2789c2530596155c04682468c370634075810e820b05d430d81049e230bac15b8ebc9e1f38e43274f0d85be099c15d4f0b812a05c2784c4cd099e11742134f079e0e21f429689ac9e0f14d429488789e073c0c18e4f0588be16aa781ce9b09a13c0622f84cc9dff17142dc4efd81ca053277dc0cf08513be62e283578542169a1a7c34f00220d5a77bc0cf01353bd60cc84cc865315dc27684eb00920ca41a84ef3843238b2778c4d50a853bbe0db83169ddb0f0c2384eeb828e11ca774c4d9004d3b9e2c2859a9d6716047594ee589b2135c0134ee3858e16e2770c5870b3639ce73982f49dbf06d40d380b89dbb08642a24edb84320aea76cc263055934de00681e499a301140f5481199a205ec4084cd199a2332c0c18d3699a306040be818519a120460bf817d19f907ee191838706c207ec030418b831603644084ed78062013c05f8ed50cd217f42f24ed582ba0202769c58103d53b4626d85429d9f00dc04c4e038aae0f92235c46b1c053b3622e84ca9d130204744819e9d5f060413e81009cc315347304151829a054407984708a0b036c12c450189c23aba198c5010a0a15f2197c331065e15f2728c06f049e39422fcc28f06a10c2618883090b710dbe1fb836e85f70bec12d41f78382000c2fc81f69d97)) (q (ReplayFast.packedGroup 6 0xc14765467380aa016c054855704b2303a307c05b00aa303c1c18c14855f0dcc28983db07ba0f4420485a703e212f426084bf0166016c02c805700aa0abc637849f05f20c146448c0b181e2fcc60a8bdd177e30445ce8bd3087a0fb405f8672855f169c1b9851307b60f741e8840903e212f42608ecb093e183c02d805900ae01540258c0f17e630545ee8bbf18222e740ba843d00e20fb405f810518160ac41578bd318060934795460f8b4e0dcc28983db081207c425e83d1093e006400a8009002e0d4c07f82cf043a3982289c019001216041a944bd80b601546208c2518720df461f83370b8e3b2c60b4337823a133217dc3db084d07c620485a700aa07c417d84b9066d0bee0f885a700aa0bec19bc12518490bee2d3840903e20cdc28983730152016402a84bd097631ec1ba812517ea2d1c60d8bdf1a6616e4307824d04a2301460c8c0904520bea307c37500aa306c1b9801900120d441e58f11018e015c5e0817507d202a402585ef0c1e06841788f0c9aab02a412c4c7b83e2015463d85a68f17051c13382bc8f0b1e2c3c2833d0f3531ee0928c20866f07c42d3805b00aa049460e41f18812169c19b81f087a702d405483d3084d0cde1bd838d066e016c6aa84b918f5355602d81251b9d07c620485a700b607c425c812507320e1c6eb46fb8df639ba699c01900120d4c2a9835083e307c4092811f1aa907c602d81f118f704946ed41f186e60e046f084c503e204946e941f18186016402b804b003200241a983510b02154c1e583d107ba16e409281611a66364467a8ddd18f6038c0bd81f09bc304946f044099ea610227b5c37308c5102602a840906e6016c33e8e2e88130e1c28985a71ede102413d87c100b601543cb84551ed6016c02a81251ee30e6460e4f6f8b4e02d405483730856016c02a8dd7186a04946fa4f6d84fa37927b5cc371beb0e641cd8df49eab32e402d805507322eca2d3c5a700b601545d98f55073232e27b4c01900120d427aac05500b6169c65e80571eaa3d9e1b9867c8b4f0e1c2d34f55897213040974bbb816a02a421341f187da07260ac81f0838f07240e3856697532ee41be8bb68b4f01545dd805717522ebc28985a7175604a45dc837d087a2edc26087a88b4f01545dd8057033204bc7a984b90b4e2eda289c373016a02a402a84a7082a144c7aa8f6388562eda7aac4a704f63d547b14f6586f230ba7b1c4150a260dcc05a80a900aa3d8c2158c209ec704942898055016a02a41b98415085630f27b0c4d309d9396e12880008a27144c72d841506e602d4054805b070e0e6c092842b1be9144e1c3841506e602d4054805b1ec1143e28985710a1d3d862158cb896b70064004858106a62d6a72dc41506e602d40548e5b085632c272dcf61023e10541b980b50152396c13d8f549ec3015c02a8f530269396e2158dde9b9f375c1bd8dce82c30054004816101fd07c60358029010617a42f285df0c0217bc02e81f10201344e0ae8e5a98bb3174689815b18d131760ae815718b93d7e2c285ba9ebb0f0c2a14f5b84720952082c27d04a204127aac45708961eb27a9c3731e8f09ec23146318c6219e25cbcf47172e056c5e64f4782ba055c5ca4e5b8106396c07c4f1180aa01ac0388691173e0f6460f4f0d84ba302275ac05b00aa0dfc60e45a780b601541bf8bb28a4f016c02b805506fe2f1215ac6db0a4e1ef213dc27b056a30ac2d342b59e1a0ad270fc2c91e8d36be02d8daf07020e346594daf80b601545d9837517613426240870c86bb0d7436946ed8b2a0a7437645a780b601541bf839918710ad661582b500b201546208da304163a1a15acd0900b6016402b82b50b8a39241508c2b1b22169c6ed8cf50b26387a15acdaf0b2a02cc02c805700aa0a7c09a80a5052a388417582b51e2136be13d840900b601541da8dae9c3f10f475a4dfb84c2387a6d7cdaf04f602a402d80551bf60df41cb825d181d37ee6fd87570e121dec391877d096e09840ed82711e9f392c32682f69bf70e5439181f30efe37de2c98eaa9b5f09ec6fb840900b601541da8dae9bef09ec204805b00aa0ed413d876f00b6016402a837d072e2fe213dcc2b04f536ee0ed8d6e9b5f36bc3bd84470f5136be22284510ee5342636d86d3088a1b521aec79d03e61c9213dcdaf05420d7413d8ced9bf63b2c6e2427b80ae09ec6848dbb00ae3b2c6764dbb854236ba13dcdaf0542016c13d843d1bee016c5e5cecb1b751c4e02d805700aa31045e5843d187109ee6d780b31e9e09ec150829f05da1c4c393427b9b5e0a8402b87af1b5e02cc3ae827b053e0bb439382d719f909ee3ae8daf1e9e0a7c36a87270e1e081c13e827b1c3d3d3e3d780b300b20a8414f875d05da1c9c16b8d989b5f0d74615805700b601646f18de11bb633d46c8843d1b5e164c2ca8eb58f561c9c0f986d49b5f169c2e28ecb1b5d30ae05a80b309451c4e02b8055179609f4615435d86ba0a8414f8e870e561c4c6e5c7c30ec312043d147139d6a1d846e587129d6b12043ad870d1b970b5c7a7435d9ea61cac7ac8f53016602d425184611eaa3ad41768dcb1eb63d741ae8f3a9ebb1e0c16b87569eb71d9416b87d29eb3016c02c85931eaf136c2884eb5816602d42518f550dda164c79d8f0d06ba3ad2786c4611e193d5602d8dda9ea702cc02c8057014a) (q (ReplayFast.packedGroup 6 0x1645fc8eaf0bfe07bc0b2861f04a202a400480f91742032c04b823117de087c60381c1042103e6018815b01f1059602a805b00ae2f1406f815502ca03e40188ba082bf0c1c02a805b0166057c5eb82eb0b6e015402d8057178a037c5a680a900120a941638d6d174200c40ad8f1b01f217ec306415f816600540af82b10299146e02d8055169a146a2d0c05700aa130c097451b9a6616e2260c2b502c112fe02a805b00ae2f140ba80df00b22fe4059804b097e067c30986110c02182c3348eaf04f230a417c82e7054a0ac47588bd6897f016c02a815d174202cc054805b00aa0054004815502ae305c04b437582ba3ab20b3c161006603d40b382b588be14cc29b86e482cf059c0e4c05500ae04ba0b3c05500b6015c5e284c1098e30e421d8c3682c30dcc05a80a90856015402d8c1d00ae2f140b08c3702522f841b98019001230d40b384b3039216840f883531d560ad20e4c05500b6015c5e281611ed630da0b3c05b00aa015c5e281611ea630da0b0c43b0896113c13d87c080670dcc05a80a9006610ac0e4816100b601540b38c1d18360dd4610416782c207240b341f180b601543c28c2d071630d20b3c4bf0cbd04166068375182500ce0e48161020a00cc0b380550cda131c0928baa82cf00cc0e48161020a016c02a8c1d18362f7c1ba84c7184100ce28d81c902c204140f8837300b601540bc85a7168e2ebc60e8c1b07e20dd418f8c21171a00cc5cf8b5b02ce2f2a019c5ed016a02a402a804b002a01ac05f80330bee09441268427183230141e5808302aa05647928bd4971b015402d8c1d00ae2f0422083f1016a19741b284f509fe157c61345a78392041402d80550b4e04945d94b5b898a16e459fc0b501520f7c213478586fe3d9234ac3730f09169e0b081c90b4e0412336c1250cbf01546d78bb68b4f01541bc81251761146e0e4810500b201545fa8125175907261c9805b02c20e1c6e68105024a32ca0b0c373003200241a88161020a04940f881c902c2041428d85a70d2a0e1c1e583f100b201540258bb7175a0f4427d8bb50cda0c8c32c83b98cbe0ee234ac3730a26015c64782fb098a16e45e98c8a8b4f146c0e48373070e169a307cf450b9b0c3476345a780aa02d40548f628a370dfc0e4c05b03923d540b084bf824a04120e4c161020a07c41b98f67024a016c28982fb098a16e42638019001232840e48350897b02cc00a81530592053a0e4c05500b62ecc02b8c8d0186060c02c8ca7094e1234059804b07960f441ee8cb718960fbc01481c9192e12f40a881551d5912f602d80a9058a0b1c12d8caa8393030c0e4416186e6144c08281f1016a02a402d80570032002425e82fb06a20f2c1e883dd097e32bc6788dd518ee060c1f7842b00aa016c60e80bd00b2363402b8cf10096131c2628d510b7205840e48d2c897f12f41b9801900120d441e882fb00aa144c08281f1091a015c1c38baf1782307c220867d098a16e40b08bd508ea119c3d244bd80aa12f425f8387184112fe1bf84bd80b6375c02a805b1ee10c262c3859a8393038c0e4410586120e1c082830900b60e0e1cd8db886130414307422987060e3c616410586e602d4054805b00aa0414114830917662cfc5dc837717623b2c17d8409881210aa184c10504520dcc054830906f60e145ad8cb50cfa3b2c17d8409876e0962184c22900b6015c02a8caf025e0c2c765422980b608a41848cbb072e32e2184c38507023302114c05b00aa2ea45d9410583e204141148409060a3d12114c5b50b6216dc2468373016a02a421584cd06123b2a082c373016a02a402d805700aa04142048229183a308c5a38377183612f4215422988120dcc05a80a900b6015c02a842b045237645c68391097a3732114c40906e6015c02a837b070a08a46e884bd85f6132409a440980b612f420483850702377a204cdd9072e375a19bc05b00aa0e1c717410583e204141868f44855f0e4c1cd8df0820b123408e84cd1e8a0dcc33e82fd055e04141c1805700aa2f9461e8bc9096611043d4410587e2016402b804b07020e146b48da11a0e37ac06184410d2a0412157c3730cfa016c6fa848d00b6015c02a8be1186e3ca45e2843b0f5107c6157838703e1070e12681c284670dcc5dd42298a262e420f8c5a7081207c415784bf00b608a411983971882375a119c05b18823762114c5a7081207c41578337097e0dcc02d84c118f637646b18b9301860e4c6f882fb0b7236e402d8017060a08cc6bd802d00b601646ce820b015201742ed85dd1caa173412d81c1043e08a40ef8dab0a36199e1268e5e846708cc3334c7b87360aba17dc0b501520bea0fbc20703ed2f2e00a800901fd0cde25f805b066e376a25fc05b0b8e31ec64484bf1795322602d8f451b6e0e5c6dc4c7b8b8e0e041c28ced097e3d146e042af83e210242d3805b00aa0abc25e8c7b1882171c7a28c0e98f712f463d8c4100aa171c7a28c1498f712f402a837d1882171c7a28c129883047426844bd80b6015460e8c2306fa3082157c5a7081207c425e805700aa130409a8373016a02a41578426982f2f5c339c2c702990abe20485a703e212f41578c170ce530961738c28982f016c02a8b51169a0ddc5a54673897e02a402a8673182e16e42ab82591829305e02a8bd3182919ce02d8055070619cc24f8c0f17a7) (ReplayFast.packedGroup 6 0x1a037c1c90196020c094805517ba00d41ec83cb06e603e40658055173a05d4065803300aa00c405f8375082a304a01ac0cb0392020c019800103e204140378f67025201c425384b905660c7c01a823302ea01541e583d502ca02841f88375174d059602c805500962fcc0038b9c80e301545ee406f80020724065810500de07c4041812900660154038816707da0c8c606805517ba00d406f805900aa012c0ba8c0b17e63abc13e82510bfe173c2e58165017e07046018b9d1d1e2faa0b3c055182101c606581f100aa304404180010392032c08281f1025200cc05980a900aa012c00483ed064601c417c82b102ce3cbc1e582dd05ce09e41dc85ff0cd2395c5e642dd8b6a16c42db80a900120b1c6b642b380aa3032158c5b702520dcc05a80a900aa0f9421284b9181a16dc1f280b3002a002400b8695056612f41588471029a15dc16781e509e10ace07a8055172e05a4357833b0d5501c60e480cb020a07c41b980710cfa131415985b90a9e08ca159c0550b6616045a583e50d2901c61b980551ece2d145ad406f856601bc0388373016a02a402a82dd07aa2d3c5ad842a85bb01bc1b980b501520154212869116b61a4c19d8b4a856701bc038806b06e602d40548055167a2e8c1e9842b098a16e2037c06d00d601bc0598055002a005c16e8b9517360acc10e82cf02990b7603680710152015400481671e5e0f545ec425b8bfe096c2f841058002032c02a81f10209096e1ad810283e3032c0e48083000200cc0f8805504b608e61b98129016a02a4213842b1aaa131422f85570471096e1bc8b4a847302cc0548055002a17342dc825b059e08e4163814d172e14cc35d423b8da61a5c07b86c2846310cc2be41ef82ba055c63041c98196000419b803303de000421e81c91ece06c4359843d0e1e07d607b8792839303d40e441ef806603d402b8055025e020c02a8e191829020e02a80cb01063ad46104007806201ac06f817502c202fc2f485e50c02001c2f781f50201068605a80a90ce1032e1c38000818f0bec28980b501521024765408383420dcc05a80a90c46015401980f500ae04ca000c0cb018e016c041800106e602d405483990c46375a065c03300ae020c02a80f50265020e00080c700b6020c065838281f3006400483d106a1032e094800081070c2c7a2405d8302396a001c393171d0006063803300b6032c6a88d4b0002355411d805b16d2183a000c05b00ae335c06f80591a8a00ac1b9804b00320024634806b017a000402e85e90102020c10f83cb01f2350c00181c10bba172c19c83511abd017602d8c69017a01646a2802b00b9000602d8c69017a015c66b80df00b2351401580b3015200540aa8c5d029a0a941188d570302094413e8eaf00021814103831b1a860b741788255043e089c0f78d4884630054059814d054a02a402d82fd1e4a352474a81ef80b2016c6a281c5049a02f4741862700bb177c105805c8197032c118805b03de36da118c1ef0462032c063803300b6016402b8dd71b36340406f8f4505e20bf47b68e7a8463032c0638033018602cc054805b00b20054004815502ba055c0f78d9b18fe34f404b814d043e0a941188625045635e46d4800303820934440423180b636da0f7c399018d057e2e6815e834300cc07a817980ae01540964167816602a400a800902c619cc04b40cb819605d402b805b02f2340c019805501ea3d9c25c812e81970dcc05a80a9019610aa0afc0a91eb5032e0638033018600ac06586130bbe14dc02e40f980121a02065c4a7018e00cc06180b30152016c00a819f034205540ae82f1019631740a680f9058e095463a40f980b600cc06380cb02ba03d41b980f905f60e4c63e40f980ae016c5ab80550b72131409740cb82ae055402d805501ea0dcc05980a900ae0054004809907ba0f5406580f9029e059c5c7815e82cf02a4004809907aa016c1c881670ada2e4c25c847082cf03d41b9805700aa057e5ad812e81f3016c1b98b631a722d6c1c88d3e819702a40aa8009012e055c061802b0166016c02c805700960054118823d058e053469d8d191a4e34e468f8ccd0642000c06f81650bb9031e02d805500660dcc0548057169a30745e280df019603e461b815f17c205d408186010c26059c0638c3503de02fc5d08c0f16b62cfc2e68f5a83df129c02a805b00ae2f140ba8b4d033e12fc0ae8b5b1741031e253805500b6015c5e2817501be040c30086130c0e19245a680b30152005400480c7033e12fc0aa815d02ae2e845eb8099012e053c2ab84650b7212ec61c83eb092d059e02a805b00ae2f140198c1d0196057c5f0817501be040c300861306e619f461a80c7082a067c0aa815d1742015402d80a90012025c10f8167180e08ac6074167818e015402d8057178a05d406f81030c02184c2ff861f00b22fe4059801500de09340e285f51d061034152819f029a055c5eb416182ba05820b2c06f038a172a0b0c0bf0105057e02d805501f204a461b40f98f26016c02a8437185a0dcc699805b00aa2d343078c0e819700cc02a805b00ae2f1406f805917f230745a680f506e602cc0548019002a00240b08167186a130461b843b088e0e2461c8c2d0b42134428d85b702be30a475785ff03de05940658bd7097a053423682c71ada0f8c1a840cb80aa016c02b8bc501be)))) (q (q (ReplayFast.packedGroup 6 0x38b415d813f028e02e400c83c915c60c0c3cc4839859e022412982468e131c2441c4bfd947a113c5294bf5828e11da5f2c95303ba26c25f1c2d705e52f660ec822286830d045ec4be18b1a163c4f44bdf9e9216f25eec59308b7170c22d85a28d6b170c22d86b486af170c22f835695972b2c23d8bdb88fa2b0a565caef090e2b2a5ecc33f1515107e20e8e9c8833107c20c80b897ab051c15e44518b0a11425e9c48111b52f3629888ac979314b44794bc78a6221a25e2cb2b09022bea4f5c47b13d52f0e1078222963711ec58d46a98d522be24a1c47b12852f060488170977f04dc0b5493388f212044994bbb86422ee6720867092bb16342c7895c90c312044304bb78902264a5dac48108f22baa5d9cf0f04e52ec6088811502d52ebe703859a975714d445749a39346120423c898e9347264423d89a2975311841508e26974f010c0b74ba583ae23d25d1c78709d52e7e23c848115e12e7614f85a497370bb415e4b978ae611da56acaf9090e2b525cac1290b452e4614f85a8971b262c243899696d31204241898693132644243898896c72d8c240848315852d8e57b848715a52af62d784f28d571aac55e4b5b801e00941a84abd957a120c23c8aba952316042698f1495072a0c2418a9096af163c2de4ae784c2162413f4ae189022b82340c48108f629aa306c07300f2029c0588f3888af0ee4240860c889701d40098b3e87131a041c4845708952b8623d8b1e8d032b843408ae6969f11e45774ae195c22bdc2278a9095cf2ab42238b0e88972b9c2258a96968f14cc437c53510dd2cfe15e82bf00ee2cf2257c4af1bda12dc6ae44af896212bc6ac44b39ab637ac2598dee967b09b4137802696433d2c2de4b0b83ae09c2574c5110a1a10141b645a18aa61682571c5810aa63492566c5cb05ae3d2a55ecae908fa2af20e7c1cf03c91946111862d0ca20bca564c1d70ce12a6e0ee8dfa933707740ed8862918f07740ed8866910312542488b0e909b15e415d484781ea1a9225ac1d711ed12a6254883709062162254c48b090a2b4a20bc2d7082e12d425482f51e92391220bc2d71c02105c33b84ad1c0a391241ccaf108fa2b12419c57f04ce16542be483193b611e44ee480b926611e449a47a98f5211e423f883c8f532ba4242883a8f2f099c161478583ba1dee16b8dfa8eaf122423d848110991c2623d848715991aae23d848709022b22354c47b09022c8234ac5690ad6142a349c1d711bd1a46240880a8d0f13cc276834d1dd117362e68af28d03112422a8a9a8bf717ec700467d83320bda339c1dd0ce3098413842dd85920b7219ac333066919b616284968cd711242298b0a8cd30b1413382df0579198e2b984728cbf197c331882f090620f2331c48509162af232fc4870902122441946559086122c5614649948e122c40e4631889a20e2313c449133518960ea82708c47099c26e461f8892211a306c0010ef51816151812c8bf7098431845f78596125a2fac0010f0117c60008756882f0b5c20b45ef81aa019a2f6c1371db1177e23c8a568bb315fc2e185b88b9f3a2c2cd45cd889a2b8a2e5c58f05ae16f22d3c1a3017116861a38c4e831b0a4c0a7c18d01d6053a289c4d30a25149e2c58f508a370b9414945138b26142a22bc44d08ae2a3a262c0f7098913c602481ea898b066c25f44c181ee12fe7a786a4897b00440f544bb84a6092a24bc57f1dfd11ae76c8e3f1cd11146343859a884b0b5451944179ce6380220ac34d03c613c2206c55b1e45102614d80a487e3000438443d782620eac09643d380021aa21dcc0010edd0e262288453088a2a821c2c2d91cce0e0e73e85bc8703114c222899e86fb031420b437b817e3a221bbc17d1ca10dd62d9866286cb0c3c6ba435b87f23cb2157c387055d0d660d88f008673038c749433780623b52108c24f042100a6014866a80d70644035416180620582190c2d71c890c7e0ca82ec809f013c334431b8b861952183c54d1de10bf601b8c9a85f7064423542f9828e11d216ec147056b11cc2bd82c0856706dc26742b184ce0a4212dc021001a07aa11cc4d50a9a13b2119cf1d0a8907f62bd829483e3385402f41ef838a07f20e4c04501fd068623d8489090e20c20b3c1ef18d63452065c52b019505962cb84d30a15057e28f8535118d04160658ab101f314d446240cb8a6e14cc48040c781923b3a041c2ef05da01c616282c080df03cc237815280d70ffc23684a08097153c26f83c10a8500d60218096800f001c3cb844d0f25001e22984490f51000601a80070002015c025838506f633fc1b983811a0e031c675404b80ae01541b98bc906fa0ddc5e38bc3018e2efa01ac001070e01540038057056a3d9c2938bc6806717642dd4007800200cc04181c9019600d4037837f02520dcc02c805500960064004807100d62ff45f1800707960d42035c07106e6144c0948f69079608e401880df00b201540358bdb02ea02fc1ba84811a2501ae02a804b17ba001e018806b01be05d405f800702c101c61b9805500e206845ce83730a2608e2038c3730252037c02c805518762ff45f18ba507da0c8c0ba8c1300e2040c303865d09f60d92038c055088230fc7a38513097634cc0af85b880df00d41b9801900120d441b980350a26020c1eb860f00dd001e2f485e70c02096c08180a306b2) (ReplayFast.packedGroup 6 0x110c302c05700aa38845e5812e8b9f07d400381f51a661eb20fac5cf04f607d45d445cf827a07d411986db0166016c02c85cf0f5a16542c982ed1a761eac3d782d70002350c2308de709f6365a2e7c5cf03ea34fc36d45cf8db6124c2ca85930e7200046a1846109261f4c02c80571a8a338a119c6db0ed209ec3b584930eb907d609e8f41046612440fa42338db607d41198583027a15cc2468473026e173c0cd860f04c21c5407a82790332166402b80550c09183e36d848d0b06166c33c86411c96198c24987390ae61afc775860f182d198e2b9869b0306198a34dc5730f5e0b54331460f8c1e1ba2331c6b31dd61d022e7c5830b9d08ce0fa86db1ab21c3a0fac6db027a160c05a80b30b3619dc702874b0b2e128c0fa87650a4e1daa0fac5830b3619fc329869f04660bcc2c1859b090a1afc33c86411c96016402b82d1014a1ba40fa860f8ad215cc775875308e639a45cf813703aa076c3818ed90f960b3c2aa820f0c1e090a119c5830b361a7c24285970cee38142b880a90012005c228803305aa156423c82330cc61a9c34b8d370e0a1a6a331c5731dd6198a119c0a90012005c36b8743046634dc382c1d704aa07946bb469f890a15cc38f869f08a20b543828eeb08f21c423a5c6db1dfa1d2c36d85830b3619dc70283210ec11d2e36d813d1e7d1cfe3ae82d70e4d1c9616482bc83eb11e43db413d827a07d436d413d8f4a001c09e46af80b2015c6d1827d1a15198e293874a881319040c1413d8cc604dc05a80b3094604f468486db0f4a160c3b086af08120b4416f85bf0d1619040c184810e7d1abe2b984810e4a114416c873f1dd61aba331c0b50166128c331440980b2015c20446af890a1aba140c05b00aa30e427f8c4283eb120423c87948307098c155413d8502060c68487a50922337c3d78d39183e098c232858300ae0154003859b0e2a19e407a80df163e07d432085ff0d66182c0d7813d025a399c14d87269a731b6c66f8491091a34243d285830ae63bac3598d391a7609840fa80070e2934e602c805705be1022140c28119bf1b6c2498dca8d4b015c02a8015001234e2140c7a51a120a0439385970f560a6c02d805900ae33c427d8cde85031ebc248848d0b0615cc13080070b360a0433c82d91c96307c77586b303ea1a92684cd090db5356e2ac803299eb015c13e8cf49ab3124c38f4d5789021e7a3d2c7a517531e7c3e1c4810db51e9636d8ba904f5124636d87c3092612443d24ba9975235260008d4299c7338c3744d4580b60164249844108761f4c37481f31b39350e3b984930f0534fe3eb84930f5934ee39384930e711be632082a8846702d400c87430df208641194d39826a04cc0d780fe8f73016402b85790ae20a5236dc7b90db51f0613282d304fd1ee63dc85350f811ef61638eda8f731ef46fb852d0f71213669b8219109934de2a88edc8f7b148c3de4d33800e1e7c22287c08f53025470142b38b8e0aca3abc7570f5110562ab841498b3153c62c43598b860d6219bc0bf066d33b62aa8cec8d5b16542e1829f0d5934b60ba8b1e9a4f3d3c7374d1984a602e268ac0d91cc92ece5d98c8c8977022425d4d1385aa2c8267fc07300f20f92666c07500f211da61bc2af186e30c2543c10b0529112e164807500ee02bc75e844a8137032404d4a4b999a292c2438a548a0f141c2be4a83950612042438a8699db13640f084ec9937326c5404b3f804e050c59f4cd7891a3bd417a4bfd97fa112422a8a3e999b11ec23e8a469247098c4914c8983ae322265dc07500ee0b0256ac5b102e10d961b28da4958b2b1456a4ca780f2329a65bc195057932d624088e492470b54155489b9136121c44e491f923e12044914cb3814e0952606c145181931a626a84ed18d201242754021804234da653c327004d2c7e06f8102960f0ccc1e4488191022c1c2498b1e8c6718cc1384c9b94760b4c5004c8d85aa0bd2644c2f31e1e39a261bc379186d321e0a0847298fb15cc5744c418b2e09a42be4c27984e310263dc895114a0b4c45c4005912e00144414b9f83ae39a2354cb9f0d5131a626a85491d1a13b2134c26918d1305e02c8c1698d7042c0974c6984d6009a44bc2d705b2225a630c0010d992ebe2c28bae806716140194c41941a0b644e44ac58902120c56247c38f861edc24787ae8e8f1cfc3a384450e81068e3d184450f5d054e0b8816f0346054a61fc09507c530ee2bd82909843172c61085bc986b0b541544c099b0a3cf46044c2d94060b644e04c2785ae308616a89be97c30b541548e7d0b81039e07380e90af9169e2c28be0835b06b42d34c1f8e8e124c3a04bb99772172a60dc1f31c690ad615a854898330b542064c1780ae02cc17580a4982702240b64c119dbe02e40448c86981b10c42394c0581f605aa5c6c2d31bf5221e4ec848713c521c65c6853510e2121c4394303890e221a15ac4010abd035e16782190606035c0a382b5057e065475e40d7980a0c0c26a85510432152403c82cf012a10543cc83c10492078412e80a901ae009c0a1816c980b13542a882190a8a152420083c9064e13aa181c4d50aa208642a2854900f216046018c0d180a086426a85510a9215142008839060615d403c841507822cf4755855e981b20e41678147056a0afc6158eb8980b16043558c038aa20eda181c079059e)) (q (ReplayFast.packedGroup 6 0x1654053800b00ce11845c8407d80fa145c3dd84790f6101f63df84790f6501c603e8139015e07a403887d10faa1d3437682eb0ece0b54005801d04061b8c0f58bf704122fb2038c1e900fa04e403884fb03da147437380af003a1bb417582030dd61b241428bf683db02bc00e87c90f9a1d2437682eb0ec60b541018bf683d301f409c8071001601dc00e807504ce38b40f681e909f6081437e870b04062f9a102c07109f6002c00e81ed0272147400e82030d8a1b040ee8be683d3002c00e807700ea099c71681ed18e6029c3e287190dfe077412a8bea80fb04e403881e900fa081427d807900ee151c2a5854f0aee33343c7847d0f650816058855e80fb02c42af807c81070a9c39d872105ae1d5203ec01d040a01e45fd83ed00e62e6403a8bd100ee2fc402980af180213dc3e885470a9616bc2a8854f0af2168c37f878f0106173c03f807d06ee2fda2e7c07517a203840718bad02262ef20f4c571016201e403b81e882b305640cf4139838604e42c986b71ead04e62c9829f02710a16005801d03d601dc03a82d50ec61c1c36581db179e0a9c5f4424180ee01d416382be838b0b1415f41c3993e1f22038c6df00e230740e281c3199a084605880af0949070e057807700ea15cc2bb857b0a22084403a8bd700ee301c61482c3038508461428082838b01d45eb80790b9d070e153875080e3164c03881398b4a16bc37a407180e6029c0058077003a01c437681eb0272097412041399966303a038c59309ea01dc00e8075040214442bc81c300e204e20e1c01d04022fe40058bdf00ee301c10481c30c3a199a0e1c077180e071403a8bd700e62e840578221038608441528c248dbf2fbc28b85230dbd173e23a85cf0f692fbe371800b003a080c5fc820917bf07ac5f746878aa61a1a40bc55309d5204e5ef88170902204a5efc4850912287a5d4ca57090a207253fc84309022162505c485090220fa40ac81508fe11ec4094815902a122450e43bb8776126423849c780ee01e473049ad819a02624cdc2d517be323208bc1170525251e0628b8490fb2bec0ed88e290ef21dc4d381d9121512d64cd84b5128d1f4e2c0803b03d607340f385b50b660bf470d82468f97160457988dd03b626423e0c1470cd11ede0db84cc8f4b086463943d987b20d523cac5810afe26b407b885c8ed7060458f47698a522a4a3b2c5810afe1d94476852911d11d962c0857f0a6a14b45894761836213323aec5ad084206ec26847538b2e0a623a5c5510e8f136c2a2474385a60bca3a0c0e7004d085610a8e2c8e7f155427642f987860be238fc191196d026e0e58cd0806f00dc04d471385b2099415447118aa613ca382c5b502d51c0e6e484fb1b151bee2b98c3a8def29fc50582d9138d1ba621e8d2c8daf16440f987c08d7f37f41698e468d673d2437b469b8d36312a357cc4d19320564651469b9942056464b46778d3619dc480851712091a9e480887d03ba219a34fc1d703b226b234dc5350a52147c47f41cf8076073a33bc52d0a462cd2331c6b70171188607181028c1f0b340b645cf9872119c619417782ee332a155c2650555161601e84d08acf00ec0f581e50aaa13aa28ac2cf0aa21762259c5c309a112be25784b283a7074c10044ff87fa0cb41b844fd9e961032248ce4f0abd04f62a6813c88a30f0c23b443f83fe0792204c54f092d0d7e0d482e306250c061e3847085030a6c0d7831284fb0124653425187aa3bea119c2c9057a15bc0fbc54f1a49061e0c3807501b239620c4c189060107c603b807304821b020d1c3ed06460d7a09ec4d50a8900ce204864c8053161c37d40079a1204f400380291e761b6c0d187610886124c019855903ed068e119813d000e00a479d81a3088602d405984a30db604940948dcb0926356c000805900ae0154249803304a233946a38bff03e232a2128c05b00ae13fc1408d651a0632f40f8c0c3009e00ac0f84233827a001c0148f3b08861b6c18486771c0a161c05a80b30946016c02b82611b96124c73580330ab207dc119827d09fe340a119c05b00b2015c6cf8ce509fa10fc2b341f78902016c02c86d30f3a145426985310f35068e22186db061219dc70280b50166128c0fb81a31b9507de22186db016a02cc2518dcb061219dc702805b00b2015c2498e6b0066376c6c882d10ab213ec052873109b614520d1c0590926068c73541c789b634da014c6db1aae001c36d827b08c23522003c05700aa00a40998029016a02cc25186db00b6016402b8dcb03ee16140038ee70cee381479d84931cd637e46d18d0b19221abc128843f09f6037c0c08101038e1882003c00703ef1b6c6e581f70466124c222827b0f3d08ce0fb86db1b9604f405980a900aa1c3c3d6827b09623be414f82330eba097439382ed0e7e1b5432782610c6618ec71a8207181507de6e5813d03ee1eb405980a91df20a7c12e82ed0e7e36d2119cef9053e1d7439f82f483ef1b6c249827b1aad07d667584411b7100a66e580b50166128c36d8059002a002400b80ff02aa3cec249871304f634cc6d18de3023a00046b580c303ea1abc12881f71b8a35f40f2821f046a00a464241f5892611446ab41a399ea364209ec5cf04f612442b98c2b0c1e11cc09b8eeb0db6165469d81f5096204f42cc823303461d1c73386410c9a3232307c13d03ea) (q (ReplayFast.packedGroup 6 0x1edc40c474180aa00e43a0416981f605a232ac655106f1224243883690fb26842248998904f0f14413484581620f1423a84771d7215dc2a54827893211d2411c439087633da01ac3e3006a0f82408c47b10a1203e1e185f2900704dc01942f584fe0bd236bc2d31d861b5a400c3470f1d03460688e9e806700cc17a47fb854604c23f5c40107911f564b4845512cd1efe004801500aa1efa3e8c11509991f366768ba28f97166415147c980b60ed42f847c592ae200407b89b68caf1edc32b47bf81fe04ca3dbc7b7104e0b6440142ab85a60aaa3ddc845090a2be23dbc2d505a6203a3dac4810ff51ece24487ea8f632ea4244848110451e9e2bc826b1745128616a84fc88cf119c250476391022ca20acc17302b11d2606c874889770b3425d475d8aee1d8a030c39900c116de2e387b6884310842db451b853e146a225c45d0eb909461fa825086bf0a6c1af401f803e112a3c7c54d1d811d9e1648b3e8ec710bc63e444b8016112a0acc0bf02b118860bd862080c300b4106806083fb15cc0fe416382c60f8a09cc5930272324a377c2cd0ddd12ce0d8845f09651d7e2c682d51d023d242df47558b8e0b3478186c08ea303d45df474d8aae3b8a3a4c3fb1e410efe2a983bf068a0f923a2c55f0a851cee02383528e6702b4283855e8e53392c390c64d1d0109fe721827e8e330b5c27e47118a9a13ca385c42d0aee1142383c52b0a522ae237fc175033d025e26a842d0aa613cc62c8041045e025a37ec3470e211bde2e38c6e8ddf0a6c79b45e9844e17a2375c3f5079100fe0b6803f02d51b9e022804102dd17de2a885f68dc7309c50046df91022cca36cc54f1eb91b2e012821c8d93138421645a98aa2086416382488a3711842ca85a8821b0434133851a8d8f0b3c0b545b783763b3218ac5af0b6e0c52362c2c5062d1b062e382cd1ddd109e2ab84268bd701642f546478c8e09c235bc55902791ace46e847b11dd1abe07d8f0a8d37275424389dc8d33065425146638aa208642a4442d87863b1204bc097019e10b232dca7f0912121457b461d95c22d3c57b46198aae30fa306c5790ae20a42115c2cd06310336066822b04b102761ea809c8c130ef42f9c54f1da117ae0e585ce8bc7074c337824883bf081c0e0802d00c2077c30c85e28bd300ec74644a581b639920d1c4650949041e083865b0345141e28185068bcb165c0ff850c8baf030c02f43618c0e19741b1410f8326043a077c28d0afa0a3c077843286470c8c1b045d180aa034c05c45cf851e3c5a2d2c0ad0abd018606280608a1f0b3c044817089f30bcc7878b0a895f237445584af11ca0b5444e4425884a29e227bc6f714720b4c4ff44a193f629ec1698a3488cf119c4e282d91411119e16b82d513750fbe37b82d705aa26f21eccc2719350dc64e182d9140d0936163824c85d72dcc5ae82eb16e10d962c08ea285d710f43b240bd80920d52042c0bd01090b0e021858105850b9e02380fe85870c9c1ec42558afe0b0c12a8445089a265a12ac2c30afe09543e542c38b0215fc16187cb08922cac0ed88fa858716042bf8445089a21f2153c8df12020a1622488e884cb112454e4255889226a2127c45f0b450936716818f0575090616a82d71371084624084850fc508162508c57017107c60f8828517d507c6106820917e504ee2ca8b9c81c7038c2f485e50bd6180430486151cae17cc09d41e9873a13aa009c6ef0025059e03c807700ea0b0c2bd84768107059c35740698d660c82009c205002602c400f83710162007c009836d08c201a42c980b100f201dc2d185af1d6d01f61628cba80e3155c708406980f201dc718405184c62eca009c07100260812026cc9d18ca056c687401b849a0142009c0130b2a0a7c15385a480271a7405782eb00361b2c363804d0d3201a4364801305da1bac16b807300ee01d416182bf0bae15d42d88b9480d3006c34e804d0d321b1c36580af054a099416982e700d2075403e8013189101f636581990c661b12034c69d015e0a94173801b0d961b1c16980a704ba01a2026c013009901a603e81f0802703d436386cb002602bc05880a70cc61b1413082730c5e381431c86eb0b9638d42ac84f90a1e1b8a026c6c70d96004c05780b1014e198c039801f001601d40b481990d8a0984375844b0b1e225c36482f51336193c2ac863b0a1e38d427c86e28037004c05780b1014e198c34e800b003a0bb400d824104aa0794142401b8d3a02bc00980b1014e198c00d848d042207a42918f570e661f547a68766803701e403a84750d3a004c05780b1014e198c105836505da01e403b80750036346c6c08d7f08ce1d143af82d30e51006e34e8013015e02c4053866304160d9400d807505da2044026807900e601a40418d211a3e31546638d1d07de0e1c05e8441049e17440d1408380361a7405782ed0416004c05880a70cc601e40418d9519c2364c23384410f4d0d9605782ed00ee01d46c18d990106348a175c2a70db21692153c0b100f201dc2d78788850b082c1068d6e840b1b9c4e3852d0f9107b62a9860d068e33fa0e1cc5d0d3501c64e38070827319bc7b0407d80e601dc1b2407180e204e40e180b1015e004c053800b00ce198c0f686d9014e002c033845b1eae01f20f6c0b1015e01e403a81e908b6311a0f4c07900ea2e5a09cc0710386) (ReplayFast.packedGroup 6 0xd442a98f60806300ec0e5803100ce02b479880810d0600da040c0311c3600ec03380d51e62072c100859701a20bf40f281eb006e13a404086ad053e04ec71285b10246143c123854107c6197a040c03b03960d9401882011e6200dc2cb80dd03aa038404085f90106041c4378982820f041c0acc4871515041e12f82710c6e19fc77384871519020e54b85351179020607080550076072c1b280310402019c0538f310102140c70d80d503d600dc2cb80ef09d2079406e80d105fa0d1413480270e8231040298f0b01e6041c09580830fbe14d4416410782623a8423183e30a7e133c2d8829681c3038402a803b03960d94018820100ce029c79880810a0600dc2cb81e501ba034417e8121050604ac2e7857d0bf203cc78580830a6e14cc3f640e1839600c417e803b00ce0354798808103ca00dc02a83650402029c2cb850301de03440708107043e09e46a98cf31dae31e2083c0d1020e0dfc6a841078076079410f827905fa0dfc6788ed718ed038601880dd02b20384091810681c3037407041598076019c06a8cb10246377a083c37f195d03861bf8dd881bb00c470d803b00ce03540408f310a0615640e582010b2e029c06882fd06ca075402a844303ca07ac01b84e901de041c02680531882188c12f8283051609ac19383451c4a04c418982e701ea11c4167848d08ee091c09b820f01ba0e5407180e1089e115429a88d881c305640708b1882b3111c4dd8a2305aa2c0a071cbfd14ce111c52e40dd81ba05643458f5f01c616ea0acce4b0c8209d415687d51305037606e8ab8820f015401d81cb06ca00c41008067014e110c79885970102140c06a80ad01a200dc07781e501560564147874102620a7c083415988860a0c133826b1c4a04c40e48c11071103be146805301dd02060e5803b04020204798410787123a84265410188d20ffc58340e38aca163453380e197c228a206ec53501a7235c24388e480eb01d4220843b1bcd01d66f4843d1bdd00c60188f3080a715f4026c4310099013e0d886c6809b10bc01340318062072c01bc03b03d6134c2b340318396080c1d081cb00760154337808103020d0c274834708020794018822f1cc100c60e58055002606043c380dd007619bc1d0808109d20d0c1a384010a06165c13c84f500a60eac01e837306ca00c402681270242180c03a804f02e600dc0698cc0809b072c02a8013030200ec33783a101020d0c13485030b2e014c03283ab06ca0a4c3a0804d0261034e65c8cbf07da034a018c66f03020154009806500a6165c01d83a101020d0c1348031024e0a4c026c55d1e4100c601d81cb00aa0eac009806500a619bc2cb83a1010206041a1878704d2079410f80dd09d20d1c200850304f213d41b9836500ea05a43a0889707ae09f430181731c5602e40cb849d094e00c405f81c307d2013205fc1a1105d00c6209840b009a02fc0808031191502fe30386010cba184c05f819f06463532018ccd318a200c41bd404d8106070c02680d30f42055c66440d39342040205fcdb91a9634a463a84b702b10286224845311cd013e029803d009e323a040c1cb02ca07aa029c013039600ec02a820103d6042c3c3404f809e00f4674404f937a004c1d0803d06e6072c01d805501a63cc433785e904b208dc73884f503d6059410f87a706860d1c3c384011c5a03740858d05199e34046738c5307da056c19186590c16179c75f833719f2062466c4037806e015401d81cb0742004c4de896900ca0eac01e837301be013c3378259046e09e40f581650f4e0d0c2008293024e05cc6b48d6112ae359a027c4f5137a0eac1d0803d06e600ec6a7812718f2072c6ef804f087a375a027c053009e056c69740538c421dac69a404f806217fc30385e70cba079410f808101420d8c6db403780aa00ec0e583a1137a25a403284f5075600f41b9819902e6038c01b8c5f00a6013c05f8339033a041c6d940bf81be0dcc0e5866f04b208dc13c81eb043e0d0c0b28ed7080231fc4ab8c8080a700f44de8c5f074200ec02a8ce9199e34046298cf90cde17a40708053017e2064673837707da341201bc03b137a06640e58969006e031c11e816a809f06640b98613009e18044dd8b1e867302846db843d06c21ba2083c0df007a0eac4de806501c606640b984f507420dcc4e28d2b1b6e0fcc19c850705a6041c6df404f81be184c30886010c16013c37482791a7a074c75f8da881c706640b98deb1a0e35040718c831ce23702071c157017e00c40718081043e09646e049c5887a36da4dec1cb00aa00ec0f584e706ca19bc03a8202937733e421e8de487e733a46e08db71b861ba421e83f28a0f0c9c01d80550396329c03c83650cde09a42838347030109f6337803b039607ac1a180d304b208dc2f480551d4e0a6c1eb810b04fa074475b43f387e60d82200c07908020f243d3889680eb0d0c03a878701e631024d0c43d06c120660e58ca704d60d940f583471032141c09e4969868e07aa4b3c0e9152207aa4abc43d020d060601d8ea282fb198c2008d3682f701040f54177815a02ac25141758aa2138410b854482e705cc0bd8175030234420b9c17702e605f466a417782ee3312477c2c704320a5a44bc059004e080c10084311521141e20082031ae210c4283481983a63ccc2cb85408f6f01dc66146578cae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9a14bc0010e910a360008754851700042e7427d8002129213dc0011e4109d60008c4084d30004772420580020812124c0011a3108f60008d14830f00040c3423b80021d9a0d6c001035908de0008ca6845f000475d41fd800210620fac00104d107ce0008b3c83d7000434341c980021e1a0e1c0011d3106fe0008ede831700040c5419f80023ae20cec0011d35065e0008ea88173000405c418180023822013c001004d05e6244882882a3054423a4155891220b20a6c2cd081102ae055825906bd041e23d88c0816b14a450840b383623c2a04fc557012a092202fc5650551016e23d8aa480b30b1c0834057880e128a02ac2c9028e0afa014ca9706822ac200cc001009a0c04013401780021402004c20f0d6d001e1e1854f1dda11d470784310299000600080290542001c05a800180021b9400480010165002602c80090052005c18683050da2355200bc6a5005100562e381bd062d002600080091d0e318420e809e8013015c00a800100b6015400c8009002e05541d886d3037e07ac1aa810300bd0556004801703ca1b4c24386cf0dfa02ce29486dc813f07d43694059802a00040cb86d280af0004372401598c2000600a85f500ae00540cf8029037a00041dc8773061219e4725805902f22f2c07a83f10d8239bc39e82df04e609843914059861219e472580010052171c14d83f10e46122456483d30de20b34368809e80af115c00ac0070052005414d80150052171c02b8059059602a62a885b880b302a402c80550012005c12c81e51811015e02c80570ade15a414a40158166005435181550e5e14a439a4155805203fe16685c70b0215342dc401582aa005400480ff0052117463840b388ba060424680290b6e02ca0c0c02908ba31c40de85c7002a002407f82cd03021a2c29a80290fae163c72285270b760b4416c87cf0ab20c643a781c71aa90606014845d18e2002400a80ff059a03d42e38e4b0a6a1c6c13082751592076c38086d10f8d02d622f81c2816700a400a800901fe31c2015c2c90f1500a6014802b053e060405a80b30dca1b7428c86e08167005c00480b503d602a402c8055016502d60ce80b50da6016c02a800708ba0ecc0dfc34703e9067629a81bf005200ac14f80b50f3e1bf40ce41bf816a060402a80190012005c0f281bf09ce091422e8006837f1554015853500520a7c05a879f09d60d1c0cec4870f210606015859700b601647ab40b5805200ac14f85f500021b3405a85250efd02d600085971d56027e298877c805700ac00081c90f021b34054805900aa027c059c25d03e1027e000872307e2098436681810012005c0ea81eb0ce237dc317877f0c72306c3c1402b8056075404f80b503021c343bd87a280eb01d467e402b80521f2c04f819d0056015c02a801500121e7c23081fc8057067404f80b5016602a40df84a7005204a40cc86d30a6a1e7c7ac802b0f39067604f805903e635540ce8f590e1a1bcc369835d03ae35ba0f9c1c9013e02a402c870d0f3e07cc7ac825d0da61e6c1ae8dba83e7037c0034103859e02542ab824a81bf0b3c2aa85d8813f07cc06f809f005202a412e82a308c2040c0d886b503eb121c36741f381be027c05a80290152016c02c805704ba0a8c230810317ba06c435a81f5045e07cc66e843d1b0d08be243878c83eb016402a8c1504163622081c05b00ae1b6c13d844503e9037e0e480b5030202a402c80550f5a097436a870f03e23d643d781d50f56156c5dc409f839202d405980a900ae015400a8009045e08dc23080ff025e06640df84a70055017e24486968057002400a80ff01520974000818100b200ac65281f3097e1b0a015c23d00b2015c02a823b03e633745f98d8901be00ac22c86650c2e17f42f08103013e017a11ec009002a03fc02d805900ae09f411e823a84fb016c02b8cad191610f46554237805208dc09487ad0152016c02c80570dca097411ec1f319ba361c21e8d88846f060435d871b00ae015400a8009098a03fc36d845d025d08be05a822f088606740c080b30152015c02a8015001203fc0978199037e2f7435c84c10e2d08be0548015001208bc35c87cf08c2097407f871701ee32b2117c05b00aa08bc1da8605083a2f7441b422f88c2117432d41fd81fe04ba05ac0b5033b0a8c01440b58e562f74398872708ba02a412e8739016a016c02b855b0abe06720e4c7cb0053001c014845d0387015c02a81c30269065e22e87c2805307240bc80f5032e17d4000805900ae015400a800907e20ee407f8135088611ec24387790eda1dcc2c380290e2a1cf413081470e4607f422841c980ae01640e480a505a206640c081970bea00043b9819f1dc107260cc81970bea00040c08723033e3a2c70041c383621efa0cfc19f08aa113c3c9419f8ee611243b7419780b2015c0cb81fd0f7220cc60b419d99de36f421e8dc6832f065c05982ed030200040ce805b00b21c8c3c1877d05ae37dc381877e833b3d6400085170efd065e18d800683131b642bb8eec8303001c2f8845d0be201543e4841d0eb2121c3ad417380ea33ea0b4c1b31825056e2bd804d0277086c1604123808e2e9a083c2191de60afc133831e820b38a418340e1868e205a06ecabd0b4615c4277408389b2072c2764081896a21da033c0670a520412033c0cb020a14b4464403786a6) (ReplayFast.packedGroup 6 0x52c23b435187de13da194ca710902296213dc27b06510cc633585cc82630dfc0988ace8653102441f430196d22622154cad9090e2bf214ac69b090612044e9429194ea120452f428d859207cc5ea42838c921224243881a833b06744ee8485100d09ee2448487106908f67738a68842308444e9848b100d08462448487100907fe505837b15e506b60d6821111b907a62cc806683cb1be434541bb89121fca0d6c48909021f9a0d5c4890902216a0cec4890d21047e08f8125062d059616786d082bf24cc4a1880a826b0d1440b40458802237424188cc808301040228170825b06b40b8410b89a6324c1928ae8820f0f5c3fb8485132104062a9841881d3171c706401b88162b442438af4800314d414684d500020a3400d855301d1006e000801b051a13ac1a380e98a3e238424388d281430c5c266819d09a10006146854d002602841468c4f068607a402481f50b2e116426980010b0211740748ced0602014c08381ab0202059411e83b4820f11742cb84590092259c63541018772004c1b580b881d307a405080e90002004c1468c4f068601240fa85a109a6165c2c081e5010617941548c93073a0cc4083810118d1041e22e84210996045413d829881d3000422e8013051a313c1a1804903ea134c0748ced08ae0c02074c013189e0d0c02481f50b42134c2cb858103ca020c2f282a919260a44634839d066206ec1e484691d9902ce08388bc81430a340af81e9051a134c2cb8581002613ac02480a1016638cc1a8832519260a0c2f540b3851a00040f480e919da134c275804900260d140fa8027051a33b44b380b30a661102050c1e9051a134c2758b4701d233b409a8049051a004c1a281f5004e028422184568143004c024828d068a07d42cb802702160a4c16883770062075400081ff025a06640de8dff014107fe024896683d308e4146417f82fe233424587e282ff122424387e082bf154c09ac533017722f424388ba814314cc1d34001800214d428f806d91f21204470401b8a66057a000c28d000201b4009813506960d0c0fa85a109a6165c2c0801b074207a4649406d8a6a00f605083fe80370a3400d8ced0651006e14684d30b2e07fc28680010ab2168400d82d1175e2b1200dc28d000204d41a5803d00260d0c0fa81ff04723a342cb8c9306d616842748c6907921604269850d066211a4237801b05360e7c3a98797022a14d420084ae80370a34269859703fe143409a803d00020d2c009834303ea16046498331073e0dac27a8279052a1bec76480bb1846377c6988de31b1e369c036817f07d6082c00d41ff80260a34000813506960d0c0fa85a109a6165c2c081e983fe07a2194c597051a134c2c08001026a0d2c1a180130b4207d40f4c0530d5504d63c7828c8003166423181e9051a134c39f81e30aaa13ac67685970b02004c2028345064a0ca464982cf006217e40008283026a06bc2e486d0880b1664231828d09a607a42aa84eb0e7e078c67685970b02004c013835103ea014c22a829b04ea17247098756874f14d445341e983d20a342a9853315050aa62698597010617942028c9283d30a347b080e989a613ac024859703ca18f4230403d851a134c2cb85810b32004c25b84b50aaa33b4275803d0856168418081e905520e9c21481651926036439980e918d510ae269873f03c615542758ced096e1604009842308560d1406c80270b2e039c2318c6a896b0a342a684b4896f0fdc1fd8164896b12d426985971ec213ac0f4834b087e324a25ac4230aa6134c40b83d118d1129647284a389121fba230c08315d111661d080311925115e0858597052a00c44b3813288ab042c14a803101ce04ca227c61f107911063ef84891179106600984f3068a07aa194c04909a6165c2c0801316b60d441948463064a324c0188a910cea00041418132852f0a5c097441388f21204576440b8902120c560440989162afa098c48715e500e60988135007217ba200c481090e233a1ffc8d9089a2372172c2e501710ff65e3895087e7128c0c88476810f0f8c238808700990fc6121817b048d0fb623d848114550fa623e883a87af12243da428d8a520a320c6c26705be063433441bb837609ea1e9c2df0d890d7e26884cd09360602146c28d06bd0ee6750842086ef09ac54343618e5239a2146c53512060d841bb859900ce0a6c22e828c86c314d447488b30a6a237c29a844907720d8445082d1005611ec47843b985aa0d821bbc3770a6a0eae24088de86ff120c2408abe86c3174c77342e385c602e21afc35f06c10dee505848910a90dde29a88f686c714d43f443618a6a237a1afc53509121fa2163c2c71099056e01f815a86830b3c19cc09502d908ae2e381b7045502d605a8a1313a22ae416c858f152e099455383610c8a0d7a132c47b152d02d63b48529016a0ce44e682d90a3e2abc02d8265175e1564243834086c31a3c2de840d090e156455a880f15150d7e7338713026e083c243870b151505e60bc8a9286bb380433f86531d010d0626d86d915110a360db82ff051a16da19cc70715650c8e2ae80b8863f157471583fd1da10c6e0eb81d912fd054e33e8f0a81df0b3c04a8152813f0b3c04f40b5816a284a000c00101dd056e000815a861300043db40538002014a026c00100990c160008844860300043e642a98002)) (q (ReplayFast.packedGroup 6 0x116462741fd926e1a4c4c9408b855e0dbc1144007800e19944f740078c0e203433e82f90786153c39b836b139203a4003856b093607f404545a785f2015a05bc54f016e00d229ccef30af2198a1b5c2f10dc628044df8963110e0dac24685a713ea124c4f4436b8cd6258c1318be10b82083c34586410a72248a17cc2c90a9e0f0c30882f906d615b42bb849f011519f64fa848113c5169e2d38007139119d678f8e60877b0d1c26a85a10aa61d141de83068c0f12244f140078b8e181c00345a7937e19ac33a868b0b4d19d613186411246150461a45a78b4e3082335c5590ab6203c4fe466588f6278a113c22703cd19764618481117901d641180748807001463d43bf8a9a18da077c4070805008e0118095077e03ba0f5c1350d5e07aa32cc001071d07ae676802703c607aa324c48715fd05660ac8a9688570f0c215463989122bea0f2c1e50b7918de26a82b48c631564313c4d50db107d61a2834d03e900662a883c70aca006225fc52d0fd9053e0a785970319118e47d848111c5108e49d80f70fe10f4e359847917a50f0652d848114e50766271808109020f4c0ec83c087a712fc0ed84b487830774439435388f62c9a1a4c3490122316210ec503059a153c1e1800f0122087462c83e30aee0d4c70e8eec869f0f043d4411784ce0b7c08b83d28053108c1a784630051103e13387bc870326a41c08996805300a41c4840f1be50c2677686d9085a11440bb81910611188e2a78eed07861592310ccb511f9187e4a684811279177e34085de877733341dd80b885630b7c158404b8592012a30bc0170db10d4e1a9873b1781180672586410c01150e10b809e8117153c1f185431d8a022c18445658aca150a1f3c095059e153c165809f02063c2c0b682171d96039412e83e31a2e0f9a2efc5df14a9015e16486110aee015a025c0fd0c26012a00ccc0d0031184e0a18c04877b153c1de83fb07c10cb61b4832c8097012c78c821b004d03f607e8bc08c230f0c5fa405787861b6417c836b00ad182e2a783c30db2181c19187448c0f0f0c0a08474897b009425e4605907208ba300ce6f0ea2060a0adc14702b63baa2ffc1e70bd1024e04983528a4f172c29383208bfb155c35883b70ade15ac10c87bd02fa3c4c117418f8432063a2fac20f17b117c62ac874a8737136c13a437389be0e6a096c6a10259021e053808680331af400c40e386e6038a182c0ad060909ee11c827b0a6205fa2f7c29b07a509362a882191a6e093419182b48bd308e42f445eb8a5214d448145e98a5214d4468848711bd179601f81f28a0f39dc56a44b78a0e13420a7cc730cd23ccc0a780a4890700243894151896e120a05bc3c30db2198c3a28407016e05422d2c191017100d61e186d90e8a16941fd803484d309a40294585824e16122e9c52d129d120e49a84831259173e471852d15f50c2e18585cd830213422dbc5770a8513be277847f0912236a01ec03d11f623b422288e28b0f2164421844510950fd61e18c6281ab0eb41d983f501a9159e20e86ea867707f41f14029867600a2147c93b158601fc4214231851e08c21b3c01706ce009a2b2c4070e8906ae0d587ba85570aac2a08dfc8abf12045164413940e12045014371890e287a19ec413163a11ec57a4241867a09041b84541841e14e609b870a8a4f12342ac81888a33136c78c8e0b0a19063e15d82ed0576063c1604447888e210a0e8c4e1002e074403b85188a1f1af402684728853051c21783c708ed035606a84288a07137c1b3c6cb07350cf65188a7505a627da0e8c53d0a720742196c32d06ce1d1219dc33d06762bea274c50315de11fc4214485890a13a2247cc2d05aa0b5c4db421d843a3b1219dc33b067e2b5a19ec33d067e2b0a207c40f0a4d074626f851903a2157a1cdc3c11d890e563758e1707590c46188860e871f220436f8763091e2c621c5c55104950abe1c5839b071e0e546174229986e0abc11443939ae21d121c5c50f07160e4c61e45279516104455642b5856a1512292c5190abe0ad426f81d08a3315142a38079002d143e6f983991861141e1fc84cc8a0712244084501837e00fa27bc4f70ff211ec3fb44f7891211fc4c744f38ffe12244cc44ef8fca11ec3f144e9903a11fc52a44e7921e120448844d985b2103226bc07700e6319a267c6530e85132e17e824a890b122424244c5898a291c2418a56898b12042438a4c89832bf42248b1487ff0ffc5da8b1a897f218443144b78902121c49744b592121204485444d890628521bdc37b131a11344c844af976e269a242c47b104111b623681911ca511a6524848714a5118644484890fb5115e4468481111111564e184811381114e45884811155113e78582cb9cee040a146c7d9091221ca0b3c167051905a6165816883d707ac09ac4d70269093e2e1824e885715346344421889e114c318441995fa1204596440b8816122423d88088817276c23f88068813277c24089f2880b287423c8a1e880320c424089ea87ff2ed457943ef94a6122440f43ab875623da1f4c14717350bbe0ca82ee87af11742e38e748773171c0de841e817f068405f848b08fe2aea1d3c3a70902122442b43a795ea1214420437f86fe1fdc24387f486ff12242458986817f06841f480be86f7114c313437785ae21aa1b5c14b06d611d42bd871e86d7) (q (ReplayFast.packedGroup 6 0x5bc0008116833b0534041416f810605440a6801882a300640a885f716c603ee29a804481af05bc10785ec80b3051c10c80588033006406b80fa831b0cc45e240d78106035c5b18023178a035c0c1c52d08c505ce737862f1cba098c167809f041e0ab4693813703320ce20b2c2d3010d053e5118481145d035e04180d7098a008c294832881af020c06b86ab0046051629483fe81af00040418145052a053c098823901ae0c040ea8b8d0295053e0a28531008905160008083004614a404180570812106420b8527145a1a2c32082aa822f24ec240894a82271a2c0cc86008033006407dc91f022612d4041815100ae03c408b81d503b238f42a98f6101f6128430f41178106054402b80f106c2187a029c1450862114200cc0830226006462b809507ce008c12d84bd00a6009c0248c5880a7020c00c83e7008f0734364401b93ca12044fb4019808a04cc09885550032313c291801a8033006414a8133026233b45628c57008a011c0e485371505011e0418c0d091a045a00cc133026233b4041816518ae035c0a580530af615e41358047004e00640a78300803333b40418555189e00620a7cced046e11dc09b873f03aa11ac1078e60808f1554167808f03c6011a029c57f0b2a33b40b28555059e014c0a2814f04d2023c023c7110496011c283414f83c2078c13440538b2a0b3c2bf823903c21b9c26a80528297052c1b88a168297120422641338a5a011208bcf4d0989044e0af80830d560f4c011810d8a5a0ffa083c3ed080903ee4a4848112710246048834d07c903c648b84811231020e04185590356197c3ab855b101e0e9a041c08301e207fc294865b03561d5c0ce865f0a9e03cc409866d0f62172c34786530356020c5f1819c81e7163c16c810681e3020c0ce81ab0b1e1d5c32f85810aa603c4079865b0b8a31bc40982d901f6041e2de868b0c821c4c2a08e6681f7197c318875681e714d40d640f18f62020c0ce810703560b5c32f85530ef613f40ea8f61074d020e0788083035a14b40ff4083835a1d5c32f81ed0106148c1d340838aa616542bf8c4f0b42134c1a681f50afa014c041875c81e3000432d40eb82be0ffc2ef89a308021e1435440e58b26168a068c489152d02961cb837c80470b3c0118f0b0672039405240ab8c32065c2384023804603ec052c0a509aa10544e384210a86009a052c345069d008e06b8023059e02ac2c0832b00f602942e440ab938e1604167832b012a15542648c45037d0296167809502de271c2c0832b09aa01ec40080a5059603ac07980f101a215f42cf859d0265029603d8421059501ee4e381af03d5001e00380a480b3016416e40078156001c51b864900f62b6a043c08701ea1a247374087812a0b3c785816f0332200a003cb3b1362001c53e82d505e619343208e23030604dc107810d0e16021a06dc555043218da043c0db164d001e05280ab021a021c003410d95fe121c56d40ab81562cba06dc47b15fd02ae2408afe814b217c2448afe810f06dc2e382cd0a9e3acc71b89b1166a021c04a85fd0c1e28dc09b890503b611ac10782b4810f171c0db841f059a171c7598b3517ca01ec2818aff06562ad439d833f03ce2dba03dcaff05f20d4a003c9b1036e171c16681711e1601ec4a98eb3166a2f94112862b1c7219c473480070bde28da03ec6f5064501d603a81728097108c4864029836602e200ac0010052045c00a85810ced00d60a586a6802b099c03e87a505be0b1414d80ab021a16e4043801505020c4c0a781b9078a02e200ac669058a099c03e82df053600543d28c73021a021c035802909fe14fc10d82030c1a02940558117019a09647528e970ba2036c01a87c115aa012c1c9838f0226378c1d78388806b31cc3d2810d05be0b1410d802904060a6c3068015022e053c01a84a8821b0a6c16f827c810f0b7c639821b0052080c14d860d0df61e942b2874508e23a5c140814e805331cc133807d0f4a19a416f82c5022e165c26d808705360434158818d002a0a4c3778143050206bc2d785ad019a096474b85d101b615f456a84330462044c7318333065e0f9438883af0bd200a20a5c29d0d3e231c486408789b6165c133807d0cd2052c04383c508de02e42be85ad05b5021e3d282df0536021c13ec5af062a0b6c12c4087858a0b7c14d801504ce01f4639821b079e19a40a587c105f63b4419181b9062609f4043865e879f19a40a5859704ce136c03e857d0b6616b4768832305b706e42f7429d92021a7c4a741c3832a070a08bc5950b8a0a7408b8e48830b124c01b410b89a6164c3378ae88183075411c4037806e2a7c29188be806f22fc289897d0182165c26985810eee2a8c01b89270aaa1cfc67684eb03aa078c0858a8503ea2a3c02985c0821703041e5818515421bb451f810b06c2283a085c5970b02042a0c2c0010181042e13385f8806f030410f84590b2e134c09a8817069a2ba421f80368183161c2ac87750ee2272c0858927117e25f40eb8ac90c6a18bc31685d51c0a0894551858f0b7a16ec2b182db030a0fac1e784ab01821982085c8bf0aaa134c2758ced0a6a2a842c982010215161e2c38aa10a6a22fa2e0c47b1531161e45f81050a2714b454e4459950a121c5474105820a144a210c1e303c2009a1b7c4930ebd0dae2108586855f257c240895a8453) (ReplayFast.packedGroup 6 0x7662248b0883a3008c2448852839314dc47a41c7859217620dcc53111e906ce29688f4835f2dac1108b78835b0fe42d24105859a0b8409f810502d605b41198f27038906ae2c78384833b03d406b41138226266a0cbc4db085901fe4c587fd00fe24320bdc3d51ded011e023866281d70224047809500b204fc0a1821901d605ec292418f8aa20864302418580ee01e4058878883073a44125417b804a1544270821702e905e601381f3042905d62a287eb0a9105be0e5817a82ab0a840aa4163958e121c572415f81d200220aacf05001105460cf8318829f244c294891481530b3c05440c19c720304338404587860114776414d85b22d5a048c2cf0121052e1148f60828b0b24309409d819e0272017c391005d04ce269873e81f3157430440bb861a0c2a050c0a1063902ce26f832c808f136c0e840398012232c22081b10882016c35684b306b2117c442848d0072011c1668f4d114d011e259835907f2011c2ec4039910a02cc44c805b026e186c73380390c8a0a843478321114d02ce02d857f088219742e181f70175016e05d805b0166008c22040b380ce10ac05940b581821dea02dc05b09c6019a02dc05b139a03e4558805f8d5a002202dca9300b612340f48ab1091220a402f83591555017e0c28ab280b705e402f8aab00b60b4405a8a4103d22ac415086c080b72a4c02f8aab016a29040db82cd12fe2acc722868b1c96180450888471c3e016a05ac0b5155604cc4e68ab3030a3d3205ac179016a0b2409981e91562170c2bf8ab3139a0b5c0a2825f12fe231427c80a91251051605a82c912fe04cc4e6826115660b5c05a82f1118a13e40c78928826705140bc80b50012170c2bf8a930592121c1958a88816b284405a813302f102d650880b5155600dc1b78ab2816b284405a8ab305aa093c2c984fd155d04ce099814580022ac2099cab30012145449488c506360d844bf40b782aa2a5a036c06d016d045e5ee8008821b1f1413b4107845a3a32082c2e11e85040e48e895505aa2492080c03516d903c62dc856f057503ae19181c6808f05b401f80cf008d035e167809501ae027a048c08f048d020e2c68b2080f70b5c590405f894e0022015c02b00ce000415182570a5214d41d581e71ae611746d6828503f900ae01580578ba6219a015c25703ce00d46b982a31e0e00ac0044053897e2172015c05314f218e459c885d06c228cc01585ce80a714b445b890706c2228c02987ed0b9e11ec24388f305f22352029c48911c500ae23d802b1645011e1ef84271ded01161f9849c805f00bc2eb401b88ba002200cc37b07010026022854f003601ec00c80830012015c2ef86a905ae163c02383ff0e320bcc590833d0c9a156426d83d30c5217d42a240478036020c022800900ae1aa42c7807b0bbe0b5c57185c90e322004590833d0ab20412004c0450a9e006c00c821f0106017c00483c300a6315c07580f308320244023810081d703c4004c05f003601ec2ef86a9020e0ffc169858f0d7e0024590405f80f6006c13c8019043e138c02f80ea81f719345f140f38786153c16c80f30ab206242a3848d041e391473e871280bf017c078c01b008a01ec20980fb17c63d24293405f8036011403d805f052202061698e470555017e00d804501e615642ad8189101e017c010c48d1e99006e01082af0042020c02280190802015c078808108ae322416a801a8103008403d845480db0f0c2a786d90c4615943a2856d08ea0fec0b1832a80bf01ec1e0402180be1aa401080010c3900861e98019043e01ec12b806d020e043414f84d510660f4c00c89a303ae087c6b9863d004210ca036c07b0bbe006416a8c891345017e04180450032087c02b805f02060514296811680bf020c0228019043e015c03d80810c42114c16a82f30c9a192c3208e05183201b42cb82d50a32136c2ac842d1642083c02f408182660064022821f08560204296841906c212ba099c01900f6011410f842b0a5a0ca207dca3109022892022c019008a03ec0eb830081f70c0400c807b098a1aac04180fb052a00ac0a58361158900ae1648267028e00ac160813185a2083c32840fb803201ec26280450d56020c5648b8d1bf618d40a582d10c5a0b240a38bc3057d01ee03d80fb0261020600c821f03b2020424081fc80f704c403d8001026501ee041807b0032087c02b8145878619d411c4133826214a4204869d08320514041807b0032087c02b8132828b020c03d805701e6045a099c55900a6051430b413180f6020c1668131029a04cc0418b6300ae053a0a6c08300f604c400c821f054a05345b183c300a619d4080414d81060b34099c54d092d04c60998bc501060534098413381060b340998497030505161a4821c8267153c0994103913e120444e40f1936e12044dc407b87a601ec29a861c80f70674355401982de040c30e801901060544078807b0289040e041801902a203c404a855700f60b341e1805318b2186462b80ab07f6065c2dc815f085a05d408141978ada15ac1844175842e13c2081c5570786186404a810309760c440cb860a82bf15e42b884e10a7a0a2c04f40ab812a316402983c30db205d42bb85790ad615c422880ab05160e2a08bc55f144103c60b781510106057c08b805701e206ac27385291c7a187c313855901e5011e02383668357)))) (q (q (ReplayFast.packedGroup 6 0x10c1cf80a306aa2e1c1e58445014900be0058b4516d6081c5ba402581420044001800b0ad615a4286851103e215fc2c08067001616cc5b580350bfe14a429f83e1005e0e7c5c340118b0215fc33b800b168a000c5c28399007213d42b08b8b0a122e041d883b5003a0314005801116d6083403085dd0bce00945aa802d03f60112012c5e10c2a002c092812902362d645b38b5f02c2057420886fe802301241b2400380162d1400880250006002c5c38b6b16fe0834272802f8b0215fc15340258022016c007839d0026002c04c802500ae030c5b3818b005e2e2202bc003001616042bf8b8116d60834016809f03f5012e28b818c804b002c01283d1170500960058025008b0b0c5c140258b021cb4001800b0b6a15fc2d9824b004a0b9c13d8b6b16aa2d64147807f0336012a012c00b170616042da832700ee3434091818702e100462c0857f00ce000c00585b50b6615b41d18025008a017400882430a7e11c402b845d013500461d180250022382c0e985810afe07aa04dc57f0cb2074a02bc00b1711004602e83fb0ab2110c00980030b6a16cc75b80570136033c04e825102f602e42638011007e05042b340578b0216d42d685b300ae00041fe8baf019a0b4407840cd8b0215fc5d78529029e0b6448d40578afe160402b409b801606bc5aa405d874616042b585690afe142c33b404589720fe42b6835b008a1272012c5810ad615a42bf802480b7002c5c3402f80162e0421c87648007016c066809b05a20174001801d001616042b585690b6a16b42bf85b30cee144428683a3005e0a8c18c80d9035201f2017c57f0b0219dc27a85690ade000414c85cf005e2d2c21b8b50819b017407a8003003a002c2c085b50afe16cc0e5836503ce05bc78383f103a600042e780f700a60104096812907ee0eca04dc01d0016026c3018b7c81370174001801d0b0215fc04d80cd0cee046c27a802e819b045408d80130b6a16b42bf8b4316922d4414381930c362ec45a085cd02ae0daa05dc00b04162d1204dc00b16fa017407a8013000615ac2b480a10a2214341d1829680bb16042bf86770026000c00e800b0b0215ac2b485ad0afe02ec1d1809b0a1a02fc088811d168a2e1c5af8b6716ea030c105805d16fa03342668b89031a12c421d8529161d03362d681950b9a078a05fc00b16b1026e005858101362d6205dc01b076502ce27d8006814316040be409f89ea19da017c58104b6002c08a809f16fe002c5c3828904f204542c081e7043e002c5b38b75005e176c2ee8e550bce07bc19b8b791d1e2d5204fc00b0b6a16b42bf82a3021e0c6204cc00b1689000e01c80030b020fdc25e836c80ef160419383d106a9016e024800b0b0216d42d981e7097a3b4c1aa83dd030500760058b7a800700740018b4c803b0de41c38b4a8017002c007c5810afe019a005c00f001601dc00e807306ea325200cc5810afe006401e825503b60cc4589405595ae121c57d400f83a2003a012c5110ced003e12c856b0b6606ec02a805b0b0215a42b785b50b5a15fc2b68677063e14441248101049a178c33781d3040206a42a4800f004a0b0c04f819701420264177819109361c1408f80d4813f0f2404f81fc8143321c77689ac80ab0744004825d08ba16042da85ad07ae0ee40de80a108363c242ff80bb0936064402a860f017d016e0ec856b0b6616d42d6800908960f5c1dc81bd08ba0fdc784835f016606b40ba80cd00b605b413d81fd8b0215fc029847f17922c8a080c5b50b5a0a6c080825304920b8c0d4831680a716042bf805283b306ec0e8c44b001106ee7278e790171066e0ee8794820316042bf81e7020105f62bf867680b71604113403980b6055401c4163891207b201cc17d0072002402d81630d5a273a0b1c03914862a540dd8163033620ac07b80fa8337066c0dd40fb84c209cc72580fa837700e455b817d80b6164c004824f00b5058e4c2897b02fa058c4ac896f0376066e02d8009004300841ac417d8072260402d859303b1035e07a80d68227156c2c581128073148c01c416380be016a089c2d50226306205bc089011e103c13382e51de605f40a1801680b7016c29a80b682b303fc00440d18906053205bc98302b2034441680b71426169c0cd40b79572034441680b7148a0b5404381631255066e1328aa6816f02dc00480ff00cd058e644805a827716441798e431c7503ce136813a80ab08d42f4403782c608545888037004607fc42440378406299449f803701e61ab44f388eb133a075c3bd8b16806f03cc586893f0336212401b89e704062994475899d03ae09846fd8b8d03a211e41688a27041e01545824037806e23aa0cdc8eb0336279c01bc51b0a6e00da0cdc20314ca2c340cd81fd1339085629688ea84070554079c0f3000d07fe2448ae483fb3d3c56440f395ca00044f38b17091211ec2438849160a2b1c2d380f3144d07b60f68a5b0a4622aa0f6c1ed147a07f42998a5c83fb00240fac593049d07b60f68a5d115600245ee852314b507b629a88aa83d7005401541e98a6a226a0f1c4070d3107863a3800683b30d5c00441c995d6122442741538392214206bc0d70c7e054a0e8c647044507262448aee8367072455481b3164a200438441b9934a06e400089f115e207642fd41b983722e944a241b983722c9457881d10e11) (q (ReplayFast.packedGroup 6 0x12e05a84a2807b003c0b187dc801f002c007886d110607b411c81d50bf61124025400f8016003c444851f112200b42d08302801f003c01e8872801f02d401e88e4801714a42cc8879111e00ac13085291166003c10f82cf12060b5c344800b04e222840ea8219010100f6034803c8103154473f406380c6027a026c55707c6024c1f0401d842e1b22006c00d0aae0f0c026801d067602341dd407b81360022036c471002101a603682d700d2020409b80911c9a1234239857700f6156435f820f0a8a16bc16b80911c9a1234004835d08861d82048c4cf0d1d01ee2c48d1280d3002403680690b1201ec2ac8f4d091a06240f440819cce1904390406984f20b2400f814708520204246849b00d20fa40cc85e48103051c41382c9037e056a036c589010210a4036864f0cf6166c29484c1018221f2040c52901220204154809105a6162411c81d505e6193c6fd867b10fa166a048ca25090e286c29483c3146a0ef40164055812202a459c8055014229e202ac05517890246008847b15f501562e382cd01320152023c1430432011c33185470122136c2484059828e086402c81c502d20c1411740a181420bc401580a3015318e442e40a385e20162050c2f1084a0284178842505e502863258e05162616342df85bd091a15640c4805480db051c16482f705e60664168803f02cd0196004855700c9012e0258a6300a622b4025800901462f74050404b87de028c234854d00da071c2d3804b14c101b6051846909aa15340f6800908f617642e1801107ea3d8403640a387de25c405486791c9611a40518a63004624840f6847b0022169c5028b9f1159028e53380a30a5e00e2054c0a30072299c071823c814b39a473781d50339028e5338469179a298c2d0851f006d028601b851d14c5000e00180a8813f000c1cd409d80060cd204dc00301d10266001832a810b000c0fb407f800609d203bc003039d01c6001807080d7000c073406580060eda031c00309b90186001823e80bb000c24f405b800616e202bc0030af9012e23c8010807b11ec00840218006300a00ec49b0292143a008c04b002200740108039007a29ac2e1845f01ca1484537403d809600f2029c52b0071012e0aa801c807b004401e4021803a055400880211002292a010c011003a00840048bdd02aa145c537403d890207b2010c011003a05545364011807a06cc004801d0042004201ec03d003a00242e1845f01ca222c29189ec808b148401c404384c20b5c319403d80121ab400ec04b007a014c0228043111622bc00e8874808b00f4294804480a7000401e404b804a000c01e804b09c600442ff854f02bd012e0088159008b23c4021c535007b2b2c5e48b2309aa038401c853711e500d62ac855b03c1006606b81728023004427480090d5a0064205403185ae18bc7258e050c9a335c1904019806206cc16b84f704c237ec179864f0c7638d410484ee802300040088bab003213dc00e840a80630044242401d8182193c5f181b8802300742748001002100be001874c804b000c6018008803b0024356801182aa054c00180190366002427b840b0022154c06086f70c861a340688814803314a40e4401183422aec245883a801f17ac2c48f4d00f615640088529091a14d4245800e802314a41b1400f88fe23440c488f0801714d428f86bf04263b0c573400380060074093802f088616b400584d10b0215fc01e852d0319002e007800b000616042bf83a50d2a19da005c003003a00642c080350ad2010c093812b0b5a133401880250ad615fc00583a50a22015c02580068017000c00e80190b02079c090800b024e00d4012857f002219dc2e78f0700b60114785805301ee2d62021c003003a16cc2da80190b02079c01d8ed30242002c0c181190192316c0938031006a15a42b7819f0532010a02dc019000600ec76981cd0b6615ac2a44045803a000c00c81270b6616d42c081e700763b4c090800b0306031c0b58035006215a42b58511074215b409580c9097a01ac1ca8c8700f9006600e80030256002c5c3805b008a00d4012801d000600641d481190eca0bac02e8b8f087a2d8200cc05b006a00741d680030b5a161400c811905d5016e0228035004a000c1d0805b00c2002c02e8b6a80c3002c5bf405d8b0215fc21b84e515f5015e5bb856b0ad215fc5c985110165011600e8003001604845ac40358006002c2da85b3008a132c01a40458fa6000a01ac00305fa000c00e81210256011401c80250b6a15fc0b880bf006a2d945a98b7302ba111c3b24035804a16042bf8034808b00740938002804b007400181270049010e0018065003a0464095800b0b6a16b42bf87fb0d3a0542017c01d0006002c0958b86804b0094016c5330071009600e802d005e0094001800b0b6a16b42bf811900ca004c000819f06321fea017c01d0256000a016c12100050096004801d000616b409584cc802316b474e40038022000c00585810afe028427a8025005a2d145bc8b75128e199c72a85db0196018a016c00b002202ec5ba40258006002c2c0802503ce0734747821f1da601245c28b4516aa2dfc1e6838d0109009605084f50022000c00585810ad615a42da857f0b6600bc5c28b4516d62dd401681c10a22009410f824b00ce032c03081df06d2176c29484e51caa173c4768b7f03f2) (ReplayFast.packedGroup 6 0x460f680010099003e000800f0022005416a8c890041005604f84870145003e4388001802a000406780c9013211ec09380828003003c00a800104c6006400f801701860304081847b021e3984183808b041e15642c683831869005e00c8015004639a431a8e4b0c5a193400b847b021e2f0c7304023803213542a781d509d9007e00c84d5001e153c00080a908f6043c33a84ec8033003c0154017802a02a474081ec801f153c0c280150002003c00e82cf0046000c02a85c9002e075473485170c5e001c72e84db01f206fc1a080fd026e3b6410783730a921e6403f8e7900dd005e04a8023059e153c00c81ed08f6043c30c833b083a041400f4015802a005c003851700aa13540708044802f0004048802b0b4200e200ac02300aa000429680908003153c000400f8022003c01f8015015207b406280170d7e1c64566820f0be2001a00bc1470ef50056007811b007e04040208027002a024c27c8080802b046c08080270052005c2c78487002a1afc6898055041e153401a4029823604040138029017e1afc54d847b041e01540878e60805311ec0144027818e02ec2c7848701ae153c23d8027021e001c2ad85170356015409b84d50aca048a020c101007e003c08d8041018e02ec025804d890e035a025c58f014a1a2c26c800708f6009a020c101007e003c0208487010e039a020c1650012121c05a804101ea013c09b8e6c808339bc725864d0e8500fe04f80f1014202cc23d8487014600a638c8acd000e1564092400f801e0334000854f10e1009e2a7810f09b617cc2a48559041e0792010c07b090e0232007c0cf0192032c23d848701b20264093800e803f043c091804100ba013200bc48701690046008854d0003007c23d80008023002400b80110055005606b80d902321dec07340118042153c00885af036e016400a86770052136c013857504da080401f82b301de068a01fc1b7002e0b2425c805b056e00fc025405b836e141418c4027802e00842a7867709b616bc008805905fe009c02d82b30302019a02dc1a308da101c74b854b057208aa014c05b0999008604d8020804f005c0088055004e018c014804b836e183c77b82b280530b240238017009611f401480d680c70b2400b8062809711f408c40278592005c008871f036202b46364011859202dc00f804101e6009c65d82c10a76004408e80f70095009e16480b701e6010400b857b04de047403c802700c700fc0db802a80b712dc0d14047802e011c071805b0a9e007a02dc01708f6030a023c017008e00ac2a6847d003d011e00b80090136153c071803d890e030a014c2c102620af2000c07b0002148c003400180f600e400f80010b42044200fc0b7005201e405380af0162007c008809b040900a6164805b005200f40798041008e012e04b8501004d011e164804101e6012c261803f028a009a01ec0f7021a0042014c2c900b600a40868011023a101c2db402980820b240798029007e08ec0f98027058200f40bb81c2805317240d28028808302ac07f811c804300ac00bc2c900ca008400f8089027e02dc0a180b900d20adc2a88047011e0bb403988ef1cee010400b82b50b2e018c04e811e81731ef4032808904ce02dc01080b90d1a0b1c2ac847b015207b42e580c4817338e4032801d04be02240108625011f154400f80eb0b51022603280ed01d201941648f3500ca008400f808f0112035407b80d10171035601e804b015605e2032c065016e0b2410c853900060afc03c810d031e1722032c0d5010a01942e44011816e0042076c1b1068103a623e847b01d1015e0768056828f032406181d700f502b605681a2828319dc22d8595025b04b4448852d13f104b62918517111d04ae02280391121035623c847d01a9049e04c85590ab6001c092c10f0be5048e0878010807314dc01c411f88ca10ca008c4750021047623b8010821f0f0c008410d878a0042082c141002103fe1e3801081ef126400840d18936004205bc147002102ae2178010812f10c4008407380e602da02cc1a50209007600e809901fe003404b855900b203340048021019e020e07b82d50105025e00682cf003a03fc0558870803b004423d80c8801b0344004810f021a14b402a89c7012e0d341a2842b003a003401340d181a2122403d411b84c60984050400b848a002a08cc0d903ba038a08ac0b5090e02a2052ce4b0c820292000c00117b501560008054806b000401a41038002040a003c001000d044600085ce821f0004274410d80021952080c00107b103fe000871c81ef00044cf40f180022832074c0011585039e00089d881c7000449840d98002262a06bc00114a103560008ad281a300043f640cf800225da066c00112d5032e0008962819300044cb40c780022722062c00113c5030e000893a8183000449240bf8002255205dc001150102d60008ade8167000451d40a980022c0a051c0011431028600089be813f00045114099800226d2049c0011229024600088a2811b000446a408b80022502040c001112501ee00088e280d30ae4742404b88e6004201ecc0d002100b62a7807a804b19c4734810c800314d4000400b811600e2000c0010016009401e800b001200b41dc817e804b0094005403d801203fc01683b90bfd003e048814c801700f4007800b08c20a3402580b511c9))) (q (ReplayFast.packedGroup 5 0x148c00d8089010a04b44f086fd008500464b082d7007d003602782d71111002e02882d7111d000e44882d700550006001801500161534006896d00120004279400d8066259400c86d7011626ca005c019000614b44d740038012000c00c808300ae148c01040038032000c04180870ae2003401c80e1090e0252001c00b0032000c0088481002d00460018093003200540148b310276036c03f40038aaa023400a8085026601cc62785b1064a0044210808109a6015c035805b002a052c09781090005002e0048087011a006401c800b00ee02562918adc80ef121c006400b826a038437e83470b4215dc2b880770015024e00480150032020c02b852313fd00d64d584fd0069010e24389d6806321ec015886503ba19cc0218bbb095a00c447c40638fa2018a048c12100c5016e031812900ae016a032c0650ef60dfa047c05d0015017e031805f010e04aa018c05d0061016e044805a80c7018c046c05d0011018e03180088117021c0044079891201e2044c059001100060e38000810f07d4000408581ca0002041c24f0001020608580008023004426b407f8022090203ec0df000101ee06e8000800b004400240798022195a039c139000101be008846680db00441a840698022123a033cbdd00010196008828280c716ac000405f853e000202ec45f0001016e2d1800080b3170c00040578b26000202ac0111049014600888b2809f00440f6404d802222a2025c011149d011e00887dc80830044174403f802225d201ec01110d900d60088972806700444bc402d802229da015c011116900a60088a74804f045c00040238022234c22787b2804314b459b401f8e4a11ec05b401d80220ddc436401991ca006424088fc8033034c000845f11ca128c0008011003221fc35688950b8622e404288a502ca095c00882e9080636d421a8db08033000400886ad112a21fc2e188b9094a12cc1ed83dd038e2294174840300e221a412b86bf061e2e32006c00d11ca003400081f5002f148c580400d801a21cc000800d03ea148c4ca400d802e0064008800103da3d3424685c308be13340cc800c8033000400881ed03ea1c6447040178002005444481f50a46278200ac05f000100460aa8000801f02dc392400d8b1e098416b804304120bd2003c4ff00d9000e66d805680030034000802d0002056402a852d004100060068001022a003c00b803d001e011c00080150006172400e82cf0022044c00382d5003a1c842a882cf0c82180471181b5034e083c03e874a802f004400780470002036405180e305aa0b3c00185c9002e06643008684802f0b540198051026e03d4027400f801e) (q (ReplayFast.packedGroup 4 0x34003400f81060164030805700fa06c403882cf097a05c405e8091011d001e02c80250c5e38142df840d091a00dc0318075092a001a006c01500d201e40418057002a01b403e851700dd002e001808300ae18f40058e8d077e079a002c001002a00240418057000a00742918010801700ec024808e800b002404180570002001401a85170a5a21ea002c0090106015c002803d0a4600fa002c009000200544ae8003000a156459040058f1e012402c813d020e1b447464003800614b40298517000a009c43d40058002000c29680530a2e005c271800900b2019c0a0803111c203ec24380f50045000e11c808b000a00040018015006a04b42c782610d1209c4005871911fd002e179820904fd0016045800500420142002c04f000a00e429186fd090e012a002c04f0056011437e84870099000e0098001002a0b44006804f0032022c005800f000a000c0228489003601ec1a58343008e07cc00f400f809e0b4400980150072148c00d807b0dfa0d2c1a1806d009607cc244847d001e0152005c00b0043148c0164019801a14b40298517002f009c015400d8002005416b800d09c6022c096400d80020b5c0098015002e002c006805f0011003600a800d000a0b5c168801b00f60d2c1a181f308f6122400787da802f000416b80150072) (ReplayFast.packedGroup 1 0x12002c02c80050002000c0ea8015001e001c01780650421001e041858300ae15cc02e80150082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20669 : (runProg 6 (evenMask 217) (s20669,get4 s20669 0) p20669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h76 h84 h87 h90 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20669 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4952,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5508 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),Z6817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3425⟩,⟨⟨Z268,(R Z5088 u84 84),Z268,Z268⟩,⟨(R Z1364 u28 28),(R Z5652 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7022,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3866⟩,⟨⟨(R Z514 u12 12),(R Z5181 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1640,(R (R Z5782 u106 106) u127 127),Z1640,Z1640⟩,⟨Z2651,Z7273,Z2651,Z2651⟩,Z4246⟩,⟨⟨(R u7 Z722 7),(R Z5358 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z6506 u24 24),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5545 u106 106),Z1082,Z1082⟩,⟨Z2074,(R Z6843 u28 28),Z2074,Z2074⟩,Z3503⟩,⟨⟨(R u7 Z306 7),(R Z5109 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u76 Z1439 76),(R Z5678 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u127 127),Z7075,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z5238 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1666 1),(R Z5822 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7326,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z4316⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨Z3107,Z7623,Z3107,Z3107⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5016 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,Z5592,Z1123,Z1123⟩,⟨Z2207,Z6878,Z2207,Z2207⟩,Z3591⟩,⟨⟨(R u7 Z338 7),(R Z5130 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1498 u125 125),(R Z5712 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2489,Z7163,Z2489,Z2489⟩,(R Z4124 u84 84)⟩,⟨⟨Z629,(R Z5283 u107 107),Z629,Z629⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨(R u117 Z2764 117),Z7388,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4386 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5433 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R Z6754 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7723 u24 24),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4666⟩⟩,⟨⟨⟨Z164,(R (R Z5063 u84 84) u106 106),Z164,Z164⟩,⟨(R u57 Z1239 57),(R Z5618 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2288 76),Z6928,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3689⟩,⟨⟨(R u1 Z392 1),(R (R Z5152 u84 84) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,(R (R Z5754 u106 106) u107 107),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7218,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z684,(R Z5322 u90 90),Z684,Z684⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7469,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4442⟩,⟨⟨Z897,(R Z5468 u106 106),Z897,Z897⟩,⟨(R Z1971 u110 110),Z6786,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3355,(R Z7760 u28 28),Z3355,Z3355⟩,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4958,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z974 52),Z5515,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2030,(R (R Z6829 u24 24) u28 28),Z2030,Z2030⟩,Z3441⟩,⟨⟨Z287,(R (R Z5092 u84 84) u106 106),Z287,Z287⟩,⟨Z1375,Z5657,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7038,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3881⟩,⟨⟨(R u76 Z520 76),(R (R Z5198 u90 90) u106 106),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1646,(R (R Z5795 u107 107) u127 127),Z1646,Z1646⟩,⟨Z2658,Z7284,Z2658,Z2658⟩,(R Z4266 u90 90)⟩,⟨⟨(R u71 Z739 71),(R Z5366 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,(R Z6522 u24 24),Z1829,Z1829⟩,⟨(R u57 Z3022 57),(R Z7584 u24 24),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4996,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1104,(R Z5557 u107 107),Z1104,Z1104⟩,⟨(R Z2080 u120 120),Z6849,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3528⟩,⟨⟨(R u71 Z319 71),(R Z5116 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5686 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),Z7104,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z4074⟩,⟨⟨(R u76 Z591 76),Z5252,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1694 65),(R Z5837 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7346 u24 24),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z4340⟩,⟨⟨(R u76 Z790 76),(R Z5401 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1857,Z6731,Z1857,Z1857⟩,⟨(R Z3121 u116 116),Z7668,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5024 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,(R Z5599 u107 107),Z1127,Z1127⟩,⟨Z2245,Z6892,Z2245,Z2245⟩,Z3613⟩,⟨⟨(R u71 Z361 71),(R Z5136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1536 126),Z5725,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2500,(R Z7177 u24 24),Z2500,Z2500⟩,(R Z4136 u84 84)⟩,⟨⟨Z638,Z5293,Z638,Z638⟩,⟨Z1751,Z5994,Z1751,Z1751⟩,⟨(R (R u117 Z2770 117) u125 125),Z7427,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4400⟩,⟨⟨(R u1 Z827 1),Z5441,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1919,Z6760,Z1919,Z1919⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7734 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4688⟩⟩,⟨⟨⟨Z194,(R (R Z5072 u84 84) u127 127),Z194,Z194⟩,⟨(R u121 Z1276 121),(R (R Z5624 u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,Z3756⟩,⟨⟨(R u65 Z422 65),(R (R Z5159 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5761 u106 106),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2605,(R Z7243 u24 24),Z2605,Z2605⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R Z700 u110 110),(R (R Z5330 u90 90) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1794,Z6322,Z1794,Z1794⟩,⟨(R u121 Z2949 121),Z7479,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4462⟩,⟨⟨(R Z913 u84 84),(R Z5479 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),Z6794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z7779,Z3375,Z3375⟩,(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4966,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5526,Z1044,Z1044⟩,⟨(R u56 Z2044 56),(R Z6833 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3470⟩,⟨⟨Z291,(R Z5097 u84 84),Z291,Z291⟩,⟨Z1389,(R Z5665 u106 106),Z1389,Z1389⟩,⟨Z2404,Z7050,Z2404,Z2404⟩,Z3931⟩,⟨⟨(R u76 Z575 76),Z5215,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1652,(R Z5802 u107 107),Z1652,Z1652⟩,⟨(R Z2663 u116 116),Z7298,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4282 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z5375 u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z6614,Z1833,Z1833⟩,⟨(R u57 Z3033 57),(R Z7594 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5004,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,(R Z5571 u127 127),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6859,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564⟩,⟨⟨(R u71 Z326 71),(R Z5120 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1476,Z5696,Z1476,Z1476⟩,⟨Z2461,(R Z7132 u28 28),Z2461,Z2461⟩,(R Z4084 u106 106)⟩,⟨⟨(R u76 Z595 76),Z5266,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1701 65),(R Z5846 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2681 52),(R Z7358 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z4350⟩,⟨⟨(R u76 Z797 76),(R Z5410 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1867 u116 116),Z6740,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z3203 126),(R Z7697 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5606,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z6906 u24 24),Z2253,Z2253⟩,Z3617⟩,⟨⟨(R u71 Z365 71),(R Z5142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R Z2506 u110 110),Z7185,(R Z2506 u110 110),(R Z2506 u110 110)⟩,(R Z4148 u84 84)⟩,⟨⟨Z649,(R Z5302 u127 127),Z649,Z649⟩,⟨(R Z1760 u106 106),Z6014,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7446 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4416⟩,⟨⟨(R u65 Z847 65),Z5452,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1951,Z6766,Z1951,Z1951⟩,⟨Z3328,(R Z7744 u28 28),Z3328,Z3328⟩,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5632,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6973,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3830⟩,⟨⟨(R u65 Z430 65),(R Z5166 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R (R Z5767 u106 106) u127 127),Z1606,Z1606⟩,⟨Z2611,(R Z7250 u28 28),Z2611,Z2611⟩,Z4206⟩,⟨⟨(R Z704 u110 110),(R (R Z5343 u90 90) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1817 u107 107),Z6374,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2955 121),Z7503,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4477 u107 107)⟩,⟨⟨Z922,(R Z5487 u127 127),Z922,Z922⟩,⟨(R u7 Z1995 7),Z6806,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z7799,Z3384,Z3384⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4978 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5540,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2058,(R Z6839 u28 28),Z2058,Z2058⟩,Z3495⟩,⟨⟨Z295,(R Z5103 u84 84),Z295,Z295⟩,⟨Z1393,(R Z5672 u107 107),Z1393,Z1393⟩,⟨Z2429,Z7064,Z2429,Z2429⟩,(R Z4052 u84 84)⟩,⟨⟨(R u76 Z580 76),Z5228,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1656,(R (R Z5816 u107 107) u127 127),Z1656,Z1656⟩,⟨(R u52 Z2668 52),Z7313,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4296 u90 90)⟩,⟨⟨Z758,(R (R (R Z5381 u90 90) u106 106) u127 127),Z758,Z758⟩,⟨(R u52 Z1837 52),Z6718,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z3071,Z7602,Z3071,Z3071⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5012 u106 106) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,(R Z5580 u127 127),Z1116,Z1116⟩,⟨Z2194,Z6866,Z2194,Z2194⟩,Z3572⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5126 u84 84) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1487,(R Z5707 u127 127),Z1487,Z1487⟩,⟨Z2485,Z7153,Z2485,Z2485⟩,Z4102⟩,⟨⟨Z609,(R Z5272 u106 106),Z609,Z609⟩,⟨Z1713,(R Z5862 u127 127),Z1713,Z1713⟩,⟨(R u117 Z2746 117),Z7370,(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R Z4366 u127 127)⟩,⟨⟨(R u76 Z801 76),Z5424,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1894 u53 53),Z6744,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7714 u24 24),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5611 u106 106),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2267 u12 12),(R Z6921 u24 24),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3644⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1566,(R Z5742 u127 127),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z7197,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4160 u84 84)⟩,⟨⟨Z654,(R Z5315 u90 90),Z654,Z654⟩,⟨Z1767,(R Z6126 u24 24),Z1767,Z1767⟩,⟨Z2825,Z7456,Z2825,Z2825⟩,Z4426⟩,⟨⟨Z877,Z5462,Z877,Z877⟩,⟨Z1957,Z6773,Z1957,Z1957⟩,⟨Z3341,(R Z7750 u28 28),Z3341,Z3341⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6996 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3859⟩,⟨⟨(R Z462 u12 12),(R Z5173 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1633,(R (R Z5773 u106 106) u127 127),Z1633,Z1633⟩,⟨(R u52 Z2620 52),Z7260,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4222⟩,⟨⟨(R u7 Z714 7),(R (R Z5351 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1821 52),(R Z6450 u24 24),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4482⟩,⟨⟨Z940,Z5494,Z940,Z940⟩,⟨(R u71 Z2012 71),Z6811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3413,Z7827,Z3413,Z3413⟩,(R Z4944 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4953,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5511 u106 106),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R Z6818 u24 24),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3427⟩,⟨⟨Z269,(R Z5089 u84 84),Z269,Z269⟩,⟨Z1369,(R Z5653 u106 106),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7027,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3868⟩,⟨⟨(R Z515 u12 12),(R (R Z5182 u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1641,(R (R Z5788 u106 106) u127 127),Z1641,Z1641⟩,⟨Z2652,Z7275,Z2652,Z2652⟩,(R Z4250 u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5361 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1826 52),(R Z6510 u24 24),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z3018,Z7575,Z3018,Z3018⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5549 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R Z2077 u120 120),(R Z6844 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3505⟩,⟨⟨(R u7 Z316 7),(R Z5113 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5679 u107 107) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7078,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4062⟩,⟨⟨(R u76 Z587 76),Z5240,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),Z5826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7329,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z4322⟩,⟨⟨(R u76 Z785 76),(R Z5390 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1849,Z6725,Z1849,Z1849⟩,⟨(R Z3118 u116 116),Z7627,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4586 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5019 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,Z5593,Z1124,Z1124⟩,⟨Z2242,Z6882,Z2242,Z2242⟩,Z3593⟩,⟨⟨(R u7 Z339 7),(R Z5131 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1499 u125 125),(R Z5715 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2490,Z7167,Z2490,Z2490⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z631,Z5285,Z631,Z631⟩,⟨Z1741,Z5970,Z1741,Z1741⟩,⟨(R (R u117 Z2766 117) u125 125),Z7404,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4390⟩,⟨⟨(R u1 Z817 1),Z5436,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1905 117),Z6756,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z3302 126),(R Z7726 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5066 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5619 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6934,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3691⟩,⟨⟨(R u1 Z398 1),(R (R Z5155 u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,(R (R Z5755 u106 106) u107 107),Z1585,Z1585⟩,⟨Z2560,Z7223,Z2560,Z2560⟩,(R Z4172 u84 84)⟩,⟨⟨Z686,(R Z5325 u90 90),Z686,Z686⟩,⟨Z1790,Z6266,Z1790,Z1790⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7470,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4448⟩,⟨⟨Z909,(R Z5471 u106 106),Z909,Z909⟩,⟨(R Z1974 u110 110),Z6788,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3357,(R Z7763 u28 28),Z3357,Z3357⟩,(R (R Z4911 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z980 52),Z5516,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u56 Z2033 56),(R Z6830 u24 24),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3443⟩,⟨⟨Z288,(R Z5094 u84 84),Z288,Z288⟩,⟨Z1378,Z5661,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7042 u24 24),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3882⟩,⟨⟨(R u76 Z522 76),(R Z5201 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1649,(R Z5796 u107 107),Z1649,Z1649⟩,⟨(R Z2660 u116 116),Z7287,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5371 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 Z1830 52),(R Z6530 u24 24),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z3029 57),(R Z7588 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4997,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5559,Z1105,Z1105⟩,⟨(R Z2081 u120 120),Z6853,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3530⟩,⟨⟨(R u71 Z320 71),(R (R Z5117 u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5687,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2456 46),(R Z7121 u24 24),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z4078⟩,⟨⟨(R u76 Z592 76),Z5256,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z7348 u24 24),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z4342⟩,⟨⟨(R u76 Z791 76),(R Z5403 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1859,Z6733,Z1859,Z1859⟩,⟨(R Z3123 u116 116),Z7669,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5027 u107 107),Z88,Z88⟩,⟨Z1128,Z5600,Z1128,Z1128⟩,⟨Z2247,Z6894,Z2247,Z2247⟩,Z3614⟩,⟨⟨(R u71 Z362 71),(R (R Z5137 u84 84) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),Z5730,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2502 u110 110),Z7179,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R Z4140 u84 84)⟩,⟨⟨Z641,Z5296,Z641,Z641⟩,⟨Z1754,Z5998,Z1754,Z1754⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7437 u24 24),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4402⟩,⟨⟨(R u65 Z840 65),(R Z5445 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5073 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5625,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,Z3757⟩,⟨⟨(R u65 Z424 65),(R (R Z5160 u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5762 u106 106),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2607 u116 116),(R Z7244 u24 24),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R Z701 u110 110),(R Z5338 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1797,(R Z6358 u24 24),Z1797,Z1797⟩,⟨(R u121 Z2951 121),Z7483,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4466 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5481,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z6795 u24 24),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3376,Z7787,Z3376,Z3376⟩,(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4969 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u53 53),Z5530,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u56 Z2046 56),(R Z6834 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3471⟩,⟨⟨Z292,(R Z5100 u84 84),Z292,Z292⟩,⟨Z1390,(R Z5666 u106 106),Z1390,Z1390⟩,⟨Z2407,Z7056,Z2407,Z2407⟩,(R Z3935 u106 106)⟩,⟨⟨(R u76 Z576 76),Z5216,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1653,(R Z5805 u107 107),Z1653,Z1653⟩,⟨(R Z2664 u116 116),Z7300,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4286 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z5376 u90 90) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1834 52),Z6638,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z3046 121),Z7598,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5005,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z5575,Z1113,Z1113⟩,⟨(R (R Z2131 u106 106) u107 107),Z6863,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3566⟩,⟨⟨(R u71 Z327 71),(R Z5121 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1481,(R Z5697 u127 127),Z1481,Z1481⟩,⟨Z2463,Z7145,Z2463,Z2463⟩,(R Z4086 u107 107)⟩,⟨⟨(R u76 Z596 76),(R Z5269 u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1703 65),(R Z5852 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7359 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z4352⟩,⟨⟨Z798,(R (R Z5411 u90 90) u127 127),Z798,Z798⟩,⟨(R Z1868 u116 116),Z6741,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z3204 126),(R Z7700 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5035 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R (R Z5608 u106 106) u107 107),Z1222,Z1222⟩,⟨Z2254,Z6912,Z2254,Z2254⟩,Z3619⟩,⟨⟨(R u71 Z366 71),(R Z5143 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,Z5736,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z7191 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z651,Z5305,Z651,Z651⟩,⟨(R Z1762 u106 106),Z6046,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2815 126),(R Z7448 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4418 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5454 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R Z6768 u24 24),Z1953,Z1953⟩,⟨Z3333,(R Z7745 u28 28),Z3333,Z3333⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5633,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6983 u24 24),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3833⟩,⟨⟨(R u65 Z431 65),(R Z5170 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5768 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z7252 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4214 u106 106)⟩,⟨⟨(R u7 Z707 7),(R Z5346 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,Z6386,Z1818,Z1818⟩,⟨(R u121 Z2956 121),(R (R Z7512 u24 24) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4478 u107 107)⟩,⟨⟨Z926,Z5488,Z926,Z926⟩,⟨(R u7 Z1996 7),(R Z6807 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z7808,Z3385,Z3385⟩,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4980,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5541 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2061,(R Z6840 u28 28),Z2061,Z2061⟩,Z3498⟩,⟨⟨Z296,(R Z5104 u84 84),Z296,Z296⟩,⟨(R u76 Z1426 76),(R Z5673 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2431,Z7070,Z2431,Z2431⟩,Z4054⟩,⟨⟨(R u76 Z582 76),Z5229,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1657,Z5817,Z1657,Z1657⟩,⟨(R u52 Z2669 52),Z7320,(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R Z4306 u90 90)⟩,⟨⟨Z774,(R (R Z5383 u90 90) u107 107),Z774,Z774⟩,⟨(R u52 Z1838 52),Z6719,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7613,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5013 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5586 u127 127),Z1118,Z1118⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,Z3575⟩,⟨⟨Z334,(R Z5127 u84 84),Z334,Z334⟩,⟨(R Z1495 u125 125),(R Z5709 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2486,Z7154,Z2486,Z2486⟩,Z4114⟩,⟨⟨Z620,(R Z5275 u106 106),Z620,Z620⟩,⟨Z1723,(R Z5868 u127 127),Z1723,Z1723⟩,⟨(R u117 Z2755 117),Z7377,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4372⟩,⟨⟨(R u76 Z802 76),Z5425,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1899,Z6745,Z1899,Z1899⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7715 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5041 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5612 u106 106),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2285,Z6923,Z2285,Z2285⟩,Z3647⟩,⟨⟨(R u71 Z370 71),(R (R Z5149 u84 84) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1571,Z5745,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7203,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z657,(R (R Z5317 u90 90) u106 106),Z657,Z657⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u56 Z2830 56),Z7457,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4430 u106 106)⟩,⟨⟨Z879,(R Z5465 u106 106),Z879,Z879⟩,⟨Z1962,Z6780,Z1962,Z1962⟩,⟨Z3351,(R Z7751 u28 28),Z3351,Z3351⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5083 u84 84) u90 90),Z247,Z247⟩,⟨Z1355,(R Z5642 u127 127),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6998 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3860⟩,⟨⟨(R u76 Z467 76),(R Z5176 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1634,(R Z5777 u106 106),Z1634,Z1634⟩,⟨(R u52 Z2623 52),Z7261,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4228⟩,⟨⟨(R u7 Z716 7),(R (R Z5353 u90 90) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R (R Z6494 u24 24) u28 28),Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4486⟩,⟨⟨Z942,(R Z5498 u127 127),Z942,Z942⟩,⟨(R u71 Z2013 71),Z6812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3415,Z7843,Z3415,Z3415⟩,(R Z4945 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z5512 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6819 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3428⟩,⟨⟨Z270,(R Z5090 u84 84),Z270,Z270⟩,⟨Z1372,(R Z5654 u107 107),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7031,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3875⟩,⟨⟨(R Z518 u12 12),(R Z5185 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1643,(R Z5791 u107 107),Z1643,Z1643⟩,⟨Z2656,Z7278,Z2656,Z2656⟩,(R Z4258 u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5362 u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z6514 u24 24),Z1827,Z1827⟩,⟨(R u57 Z3019 57),(R (R Z7578 u24 24) u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4986,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5550 u106 106) u127 127),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2078,(R Z6845 u28 28),Z2078,Z2078⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5114 u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1447,Z5681,Z1447,Z1447⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7096 u24 24),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4064⟩,⟨⟨(R u76 Z588 76),Z5245,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1689 65),(R Z5827 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2675 52),(R Z7332 u24 24),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R Z4330 u106 106)⟩,⟨⟨Z787,(R (R Z5396 u90 90) u127 127),Z787,Z787⟩,⟨Z1851,Z6726,Z1851,Z1851⟩,⟨(R Z3119 u116 116),(R Z7634 u24 24),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5020 u106 106) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,Z5596,Z1125,Z1125⟩,⟨Z2243,Z6884,Z2243,Z2243⟩,Z3596⟩,⟨⟨(R u7 Z341 7),(R Z5132 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1530 126),(R (R Z5716 u106 106) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2497,Z7173,Z2497,Z2497⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z632,(R Z5291 u127 127),Z632,Z632⟩,⟨Z1744,(R Z5986 u24 24),Z1744,Z1744⟩,⟨(R (R u117 Z2767 117) u125 125),Z7416,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4392⟩,⟨⟨(R u1 Z823 1),Z5437,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1911 117),Z6757,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z3303 126),(R Z7727 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4676⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5068 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u57 Z1248 57),(R Z5620 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6935 u24 24),Z2295,Z2295⟩,Z3725⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5156 u84 84) u106 106) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1591,(R (R Z5756 u106 106) u107 107),Z1591,Z1591⟩,⟨(R u52 Z2576 52),Z7224,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z4182 u84 84)⟩,⟨⟨Z692,(R (R Z5326 u90 90) u127 127),Z692,Z692⟩,⟨Z1791,Z6294,Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z7471,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4450⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5472 u106 106) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1975 u110 110),Z6789,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3372,Z7777,Z3372,Z3372⟩,(R Z4913 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4964,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z986 52),Z5519,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2035,(R Z6831 u24 24),Z2035,Z2035⟩,Z3445⟩,⟨⟨Z289,(R Z5095 u84 84),Z289,Z289⟩,⟨Z1381,(R Z5662 u127 127),Z1381,Z1381⟩,⟨Z2401,Z7046,Z2401,Z2401⟩,Z3883⟩,⟨⟨(R u76 Z525 76),(R Z5206 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1650,(R Z5797 u107 107),Z1650,Z1650⟩,⟨(R Z2661 u116 116),Z7295,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,(R Z6542 u28 28),Z1831,Z1831⟩,⟨(R u57 Z3030 57),(R Z7590 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5000,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5566,Z1107,Z1107⟩,⟨(R Z2082 u120 120),Z6856,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3531⟩,⟨⟨(R u71 Z322 71),(R (R Z5118 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5691,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),(R Z7124 u24 24),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z4080⟩,⟨⟨(R u76 Z593 76),(R Z5258 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1698 65),(R Z5842 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7355 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z4344⟩,⟨⟨(R u76 Z795 76),(R Z5406 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1865 u116 116),Z6735,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z3200 126),(R (R Z7693 u24 24) u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,Z3615⟩,⟨⟨(R u71 Z363 71),(R (R Z5138 u84 84) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),(R Z5731 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2503 u110 110),Z7181,(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R Z4142 u84 84)⟩,⟨⟨Z646,(R Z5297 u127 127),Z646,Z646⟩,⟨Z1757,Z6002,Z1757,Z1757⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7438 u24 24),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4404⟩,⟨⟨(R u65 Z843 65),Z5448,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5075 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),Z5626,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z6948 u24 24),Z2336,Z2336⟩,Z3823⟩,⟨⟨(R u65 Z427 65),(R (R Z5163 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5763 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2608 u116 116),(R Z7245 u24 24),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z702 u110 110),(R (R Z5339 u90 90) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1813 u107 107),(R Z6362 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2952 121),Z7489,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4470⟩,⟨⟨(R Z915 u90 90),Z5483,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),Z6797,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,Z7788,Z3380,Z3380⟩,(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4971,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R Z5532 u106 106),Z1054,Z1054⟩,⟨(R u56 Z2047 56),(R Z6835 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3472⟩,⟨⟨Z293,(R (R Z5101 u84 84) u127 127),Z293,Z293⟩,⟨Z1391,(R Z5667 u106 106),Z1391,Z1391⟩,⟨Z2413,Z7059,Z2413,Z2413⟩,(R Z3939 u107 107)⟩,⟨⟨(R u76 Z578 76),Z5220,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1654,(R (R Z5806 u107 107) u127 127),Z1654,Z1654⟩,⟨Z2665,Z7303,Z2665,Z2665⟩,(R Z4292 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5377 u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1835 52),Z6715,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z3048 121),Z7599,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5576 u127 127),Z1114,Z1114⟩,⟨(R u46 Z2147 46),Z6864,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3568⟩,⟨⟨(R u71 Z329 71),(R Z5122 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1484,Z5700,Z1484,Z1484⟩,⟨(R u46 Z2467 46),Z7148,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z4092⟩,⟨⟨(R u76 Z597 76),(R Z5270 u106 106),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1704 65),Z5855,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7365,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z4362⟩,⟨⟨Z799,(R (R Z5417 u90 90) u127 127),Z799,Z799⟩,⟨(R Z1869 u116 116),Z6742,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z3206 126),(R Z7701 u24 24),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5609 u106 106),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2256,Z6919,Z2256,Z2256⟩,Z3620⟩,⟨⟨(R u71 Z367 71),(R Z5146 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1557,(R Z5737 u127 127),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7193,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z652,(R Z5312 u127 127),Z652,Z652⟩,⟨(R Z1763 u106 106),(R Z6058 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2816 126),(R Z7450 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4420 u127 127)⟩,⟨⟨Z864,Z5457,Z864,Z864⟩,⟨Z1954,(R Z6769 u28 28),Z1954,Z1954⟩,⟨Z3335,(R Z7748 u28 28),Z3335,Z3335⟩,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5080 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5637 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6985 u24 24),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3854⟩,⟨⟨Z440,(R (R Z5171 u84 84) u127 127),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5769 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7254 u28 28),Z2613,Z2613⟩,(R Z4216 u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z5347 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z6406 u24 24),Z1819,Z1819⟩,⟨(R u121 Z2957 121),(R Z7513 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4479 u107 107)⟩,⟨⟨Z928,Z5492,Z928,Z928⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3386,Z7823,Z3386,Z3386⟩,(R Z4941 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4981 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),(R Z5543 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2067,(R Z6841 u28 28),Z2067,Z2067⟩,Z3500⟩,⟨⟨Z297,(R (R Z5105 u84 84) u106 106),Z297,Z297⟩,⟨Z1427,(R Z5674 u107 107),Z1427,Z1427⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7071 u24 24),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4056⟩,⟨⟨(R u76 Z584 76),Z5233,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1658,Z5818,Z1658,Z1658⟩,⟨(R u52 Z2670 52),Z7323,(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R Z4308 u90 90)⟩,⟨⟨(R Z779 u12 12),(R (R Z5385 u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1845,(R Z6720 u24 24),Z1845,Z1845⟩,⟨Z3103,Z7614,Z3103,Z3103⟩,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5014 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5588 u106 106),Z1119,Z1119⟩,⟨Z2198,Z6874,Z2198,Z2198⟩,Z3579⟩,⟨⟨(R u7 Z335 7),(R (R Z5128 u84 84) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1496 u125 125),(R Z5710 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2487,Z7155,Z2487,Z2487⟩,Z4116⟩,⟨⟨Z621,(R (R Z5276 u106 106) u127 127),Z621,Z621⟩,⟨Z1724,Z5954,Z1724,Z1724⟩,⟨(R u117 Z2758 117),Z7378,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4374⟩,⟨⟨(R u76 Z803 76),Z5426,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u117 Z1900 117),Z6751,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7717 u24 24),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4654⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5045,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5615 u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2286 76),Z6925,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3651⟩,⟨⟨Z387,(R (R Z5150 u84 84) u106 106),Z387,Z387⟩,⟨Z1574,(R Z5746 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z7216 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z663,(R (R Z5318 u90 90) u107 107),Z663,Z663⟩,⟨Z1773,Z6178,Z1773,Z1773⟩,⟨(R u117 Z2863 117),Z7458,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4434 u107 107)⟩,⟨⟨Z882,(R Z5466 u106 106),Z882,Z882⟩,⟨Z1963,(R Z6782 u24 24),Z1963,Z1963⟩,⟨Z3352,(R Z7756 u28 28),Z3352,Z3352⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨Z263,(R (R Z5086 u84 84) u90 90),Z263,Z263⟩,⟨Z1358,Z5645,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7009,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3861⟩,⟨⟨(R u76 Z477 76),(R (R Z5177 u84 84) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1637,(R (R Z5778 u106 106) u127 127),Z1637,Z1637⟩,⟨Z2625,Z7262,Z2625,Z2625⟩,Z4232⟩,⟨⟨(R u7 Z719 7),(R (R Z5354 u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6498 u24 24),Z1823,Z1823⟩,⟨(R (R u121 Z2964 121) u125 125),Z7561,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4490⟩,⟨⟨Z943,Z5501,Z943,Z943⟩,⟨(R u71 Z2016 71),Z6813,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3422,(R Z4950 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4956 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5514,Z973,Z973⟩,⟨(R u71 Z2023 71),Z6822,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3430⟩,⟨⟨Z286,(R Z5091 u84 84),Z286,Z286⟩,⟨Z1373,Z5656,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7037,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3880⟩,⟨⟨Z519,(R (R Z5192 u84 84) u127 127),Z519,Z519⟩,⟨Z1644,(R Z5794 u107 107),Z1644,Z1644⟩,⟨Z2657,Z7283,Z2657,Z2657⟩,(R Z4264 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5363 u90 90) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1828 52),(R Z6518 u24 24),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3021 57),(R Z7581 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4990 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z5554 u107 107),Z1103,Z1103⟩,⟨(R Z2079 u120 120),(R Z6847 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3521⟩,⟨⟨(R u71 Z318 71),(R Z5115 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,Z5685,Z1461,Z1461⟩,⟨Z2454,Z7100,Z2454,Z2454⟩,Z4066⟩,⟨⟨(R u76 Z589 76),(R Z5249 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1692 65),Z5830,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2676 52),Z7336,(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R Z4334 u107 107)⟩,⟨⟨Z788,(R Z5397 u90 90),Z788,Z788⟩,⟨Z1855,Z6728,Z1855,Z1855⟩,⟨Z3120,(R Z7648 u28 28),Z3120,Z3120⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5022 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z5598 u106 106),Z1126,Z1126⟩,⟨Z2244,Z6889,Z2244,Z2244⟩,Z3611⟩,⟨⟨(R u7 Z343 7),(R Z5133 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1535 126),(R Z5720 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2498,Z7175,Z2498,Z2498⟩,(R Z4132 u84 84)⟩,⟨⟨Z635,Z5292,Z635,Z635⟩,⟨Z1750,(R Z5990 u28 28),Z1750,Z1750⟩,⟨(R (R u117 Z2769 117) u125 125),Z7420,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4394⟩,⟨⟨(R u1 Z825 1),Z5438,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1914 117),Z6759,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3306 126),(R Z7729 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4686⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5071 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1274 121),(R Z5623 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6937,Z2310,Z2310⟩,Z3729⟩,⟨⟨(R u65 Z421 65),(R (R Z5158 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1600 u87 87),(R (R Z5759 u106 106) u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2596,Z7233,Z2596,Z2596⟩,(R Z4184 u84 84)⟩,⟨⟨Z695,(R Z5328 u90 90),Z695,Z695⟩,⟨Z1792,(R Z6306 u24 24),Z1792,Z1792⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7474,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4452⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5476 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1976 u110 110),Z6793,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3373,Z7778,Z3373,Z3373⟩,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4965 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5523 u107 107),Z1023,Z1023⟩,⟨(R u56 Z2042 56),(R Z6832 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3469⟩,⟨⟨Z290,(R Z5096 u84 84),Z290,Z290⟩,⟨Z1388,(R (R Z5663 u106 106) u107 107),Z1388,Z1388⟩,⟨Z2402,Z7048,Z2402,Z2402⟩,Z3886⟩,⟨⟨(R Z545 u107 107),(R Z5212 u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1651,(R Z5800 u107 107),Z1651,Z1651⟩,⟨(R Z2662 u116 116),(R Z7296 u24 24),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z5374 u90 90) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1832 52),Z6602,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z3031 57),(R Z7593 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5002 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3563⟩,⟨⟨(R u71 Z324 71),(R Z5119 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1475,Z5693,Z1475,Z1475⟩,⟨Z2459,(R Z7130 u28 28),Z2459,Z2459⟩,(R Z4082 u106 106)⟩,⟨⟨(R u76 Z594 76),Z5261,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1700 65),Z5845,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2680 52),(R Z7357 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4346⟩,⟨⟨(R u76 Z796 76),(R (R Z5407 u90 90) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1866,(R Z6738 u28 28),Z1866,Z1866⟩,⟨(R u126 Z3201 126),(R (R Z7694 u24 24) u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z5603,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6905,Z2250,Z2250⟩,Z3616⟩,⟨⟨(R u71 Z364 71),(R Z5141 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1546 126),Z5732,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2504 u110 110),Z7183,(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R Z4146 u84 84)⟩,⟨⟨Z647,Z5301,Z647,Z647⟩,⟨(R Z1759 u106 106),Z6006,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7439 u24 24),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4414⟩,⟨⟨(R u65 Z845 65),Z5449,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1939 46),Z6765,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5076 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5627,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6959,Z2339,Z2339⟩,Z3829⟩,⟨⟨(R u65 Z428 65),(R Z5165 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5766 u106 106),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2610 u116 116),(R Z7247 u24 24),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4196⟩,⟨⟨(R Z703 u110 110),(R Z5340 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1814,Z6370,Z1814,Z1814⟩,⟨(R u121 Z2953 121),(R Z7490 u24 24),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4474 u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5486,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6799,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z7791,Z3382,Z3382⟩,(R (R Z4920 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4972,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5535,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,(R Z6836 u24 24),Z2052,Z2052⟩,Z3489⟩,⟨⟨Z294,(R Z5102 u84 84),Z294,Z294⟩,⟨Z1392,(R Z5670 u106 106),Z1392,Z1392⟩,⟨Z2423,Z7061,Z2423,Z2423⟩,(R Z4050 u84 84)⟩,⟨⟨(R u76 Z579 76),(R Z5225 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1655,(R (R Z5810 u107 107) u127 127),Z1655,Z1655⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7309 u24 24),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,(R Z4294 u90 90)⟩,⟨⟨Z754,(R (R Z5380 u90 90) u106 106),Z754,Z754⟩,⟨Z1836,Z6716,Z1836,Z1836⟩,⟨(R u121 Z3059 121),Z7601,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5010,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z5579,Z1115,Z1115⟩,⟨Z2151,Z6865,Z2151,Z2151⟩,Z3570⟩,⟨⟨(R u71 Z331 71),(R Z5125 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,(R Z5701 u127 127),Z1485,Z1485⟩,⟨Z2472,Z7152,Z2472,Z2472⟩,Z4096⟩,⟨⟨Z599,(R Z5271 u106 106),Z599,Z599⟩,⟨Z1712,(R Z5856 u127 127),Z1712,Z1712⟩,⟨(R u56 (R u52 Z2685 52) 56),Z7367,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,Z4364⟩,⟨⟨Z800,(R Z5421 u106 106),Z800,Z800⟩,⟨(R Z1870 u116 116),Z6743,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z3208 126),(R Z7713 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5610 u106 106),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2259,Z6920,Z2259,Z2259⟩,Z3642⟩,⟨⟨(R u71 Z368 71),(R (R Z5147 u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1560,Z5741,Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z7195,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4158 u84 84)⟩,⟨⟨Z653,(R Z5313 u90 90),Z653,Z653⟩,⟨(R Z1764 u106 106),Z6074,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2818 126),Z7454,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4422⟩,⟨⟨Z875,Z5459,Z875,Z875⟩,⟨Z1956,Z6772,Z1956,Z1956⟩,⟨Z3339,(R Z7749 u28 28),Z3339,Z3339⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5638,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3858⟩,⟨⟨Z459,(R Z5172 u84 84),Z459,Z459⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5772 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2619 52),Z7258,(R u52 Z2619 52),(R u52 Z2619 52)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5350 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,Z6434,Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R Z7519 u24 24),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4480 u107 107)⟩,⟨⟨Z938,(R Z5493 u127 127),Z938,Z938⟩,⟨(R u71 Z2010 71),Z6809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z7824,Z3390,Z3390⟩,(R (R Z4942 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4982 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5544 u106 106),Z1076,Z1076⟩,⟨Z2071,(R Z6842 u28 28),Z2071,Z2071⟩,Z3501⟩,⟨⟨(R u7 Z304 7),(R Z5108 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1430 76),(R Z5675 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7073,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u76 Z585 76),(R Z5237 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z7325,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z5388 u90 90) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1846,(R Z6721 u28 28),Z1846,Z1846⟩,⟨Z3104,Z7615,Z3104,Z3104⟩,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5015 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R Z5589 u107 107),Z1121,Z1121⟩,⟨Z2204,Z6875,Z2204,Z2204⟩,Z3589⟩,⟨⟨(R u7 Z336 7),(R (R Z5129 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1497 u125 125),(R Z5711 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2488,Z7158,Z2488,Z2488⟩,(R Z4118 u127 127)⟩,⟨⟨Z628,(R Z5280 u107 107),Z628,Z628⟩,⟨Z1726,Z5958,Z1726,Z1726⟩,⟨(R u117 Z2761 117),Z7379,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4382 u106 106)⟩,⟨⟨Z808,Z5429,Z808,Z808⟩,⟨Z1902,(R Z6753 u24 24),Z1902,Z1902⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7718 u24 24),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4656⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5049,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,(R (R Z5616 u106 106) u127 127),Z1235,Z1235⟩,⟨(R u76 Z2287 76),Z6927,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3663⟩,⟨⟨(R u1 Z389 1),(R (R Z5151 u84 84) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1580,(R Z5752 u127 127),Z1580,Z1580⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7217 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z681,(R Z5320 u90 90),Z681,Z681⟩,⟨Z1787,(R Z6190 u24 24),Z1787,Z1787⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7461,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4440⟩,⟨⟨Z887,(R Z5467 u106 106),Z887,Z887⟩,⟨Z1966,(R Z6783 u28 28),Z1966,Z1966⟩,⟨Z3353,(R Z7759 u28 28),Z3353,Z3353⟩,(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5087 u84 84) u90 90) u127 127),Z267,Z267⟩,⟨(R Z1363 u28 28),(R Z5646 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7017,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3864⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5178 u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1638,(R Z5781 u106 106),Z1638,Z1638⟩,⟨Z2632,Z7268,Z2632,Z2632⟩,Z4236⟩,⟨⟨(R u7 Z720 7),(R Z5357 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1824 52),(R Z6502 u24 24),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7569,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4494⟩,⟨⟨Z958,(R Z5502 u127 127),Z958,Z958⟩,⟨(R u71 Z2018 71),Z6815,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3424,(R (R Z4951 u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20669 ok20669)
