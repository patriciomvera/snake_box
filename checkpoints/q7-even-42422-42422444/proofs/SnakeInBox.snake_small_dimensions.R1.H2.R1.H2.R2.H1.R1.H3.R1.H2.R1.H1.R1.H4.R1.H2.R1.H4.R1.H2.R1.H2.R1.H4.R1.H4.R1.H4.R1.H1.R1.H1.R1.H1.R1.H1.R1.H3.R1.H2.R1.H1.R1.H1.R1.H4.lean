import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 828755800930730020) (lf 57349)) (node (lf 1335331) (lf 1106026) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 119852807700532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1103492968507588616) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9731907717) (lf 3424633) (lf 999917876880851032) (lf 9731907717)) (node (lf 95669055742090) (lf 8412490002516081475612) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 136351656640566) (lf 7449747535) (lf 7449747535)) (node (lf 16040960209) (lf 1103512761596231716) (lf 16040960209) (lf 16040960209))) (node (node (lf 1204243) (lf 136348502523944) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 3892740136) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 12885770304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007709) (lf 666607518621007880) (lf 1007709) (lf 1007709))) (node (node (lf 85231410240267290920763402) (lf 109960223064122) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 1117018059967332392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 136354072559706) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 8781316788803793485836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597573) (lf 3424597) (lf 765703203097755686) (lf 1597573)) (node (lf 29139809902627) (lf 1117009265149542484) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852103) (lf 1008916274136809524) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 1103489670241091596) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 109960223064075) (lf 972886378143219782) (lf 95118293082253)) (node (lf 97318390292621) (lf 7379562406379015110684) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8486511180285328752694) (lf 16040845519) (lf 16040845519)) (node (lf 1007667) (lf 1103486374122078256) (lf 1007667) (lf 1007667))) (node (node (lf 29139004465171) (lf 1116987274916986924) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 100062672109608) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106603593) (lf 119860189937736) (lf 48934106603593) (lf 48934106603593)) (node (lf 16510599358) (lf 6272640657369000624136) (lf 16510599358) (lf 16510599358))) (node (node (lf 10478164980977407000588) (lf 9329000506) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575601) (lf 8412535047308448284716) (lf 12953575601) (lf 12953575601)) (node (lf 15101321423) (lf 981901274113589332) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 909804097522712588) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 891803992664358950) (lf 1409392645)) (node (lf 56628540153895) (lf 1035947770123173978) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485877828) (lf 119852807929908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738601) (lf 1103496267847827476) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 954848888546885643) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 125354795368476) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 14630469690) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 1103489673596534846) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 119852807651339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 109956934729768) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 1117002666804428872) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 972878683709308936) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 105562445267008) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8486403088396713525292) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 123152416637014) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 936830093333495828) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3441003) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 136348770959466) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819656) (lf 1116992771199549494) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941733) (lf 1103489671180615706) (lf 1941733) (lf 1941733))) (node (node (lf 1140957193) (lf 105562444922920) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8412724189696705167388) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 125351439925306) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 134704133898320) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376969) (lf 12214951990) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 1035944469373550632) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350227) (lf 119860995244116) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326223) (lf 1071931485487693832) (lf 3326223) (lf 3326223))) (node (node (lf 1302685) (lf 1106006) (lf 1302685) (lf 1302685)) (node (lf 125908377182403) (lf 1116987273641639980) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 9150621011627589025888) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 7969885235038023893014) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548869) (lf 3457353) (lf 792723701350400036) (lf 548869)) (node (lf 3422871587) (lf 16643981323) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 136347495383092) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616135) (lf 1103503963624030216) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 3539321) (lf 972881980096708670) (lf 106507)) (node (lf 26941055131685) (lf 954848888547082268) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8486457137089800208438) (lf 6375989319) (lf 6375989319)) (node (lf 15973843152) (lf 101166210834470) (lf 15973843152) (lf 15973843152))) (node (node (lf 1812127763) (lf 819749693805658123) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 116553870114856) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 8412670166292385923136) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 7305586267904576503816) (lf 2007261) (lf 2007261))) (node (node (lf 120407194837147) (lf 1138746) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 819749693805723692) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 136354475212896) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 7453178237092054122508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3424599) (lf 792724800862027814) (lf 1204363)) (node (lf 55528357437477) (lf 123151745466379) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 14227767348) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846534) (lf 1103500665357533196) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774698310208405636) (lf 774704900767711243) (lf 972888577166475338) (lf 774698310208405636)) (node (lf 103915728511141) (lf 8412580074508629049372) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 9150611981338590085174) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 1103500667773452336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981046450943836164) (lf 105557411659787) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 475176) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 13422641224) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 900825487650652224) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526449) (lf 94563771826220) (lf 12953526449) (lf 12953526449)) (node (lf 1008928926708908190) (lf 1008922871877861460) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 828753600833699860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 792726999885283370) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1035951068658057312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 136347495612468) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030211084387) (lf 1103473178237517846) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1695889) (lf 981870486713761803) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 954848888681562140) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 868410) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1103496271069052996) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 126452897726516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 1117002666804314152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 9150566955237920948296) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 7674728314962298044424) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 954873081225707592) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 11543429164) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 1117019159478976598) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522869) (lf 828752501456273430) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3244399) (lf 972885284000301124) (lf 319495)) (node (lf 26940786647049) (lf 900805692213231644) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 109963377180726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076833871) (lf 1103475378200330276) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957257) (lf 1138728) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 1026906484061798428) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 134706147213416) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 100064618528822) (lf 1515669) (lf 1515669)) (node (lf 12953559197) (lf 123151745466408) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 14227947604) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277077) (lf 6124985642184786214924) (lf 3277077) (lf 3277077))) (node (node (lf 1843359) (lf 14630469643) (lf 1843359) (lf 1843359)) (node (lf 1026937276696404162) (lf 8412724198492798189612) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 55531981545509) (lf 1103458883646619656) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 7305658335394219212826) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 999900283352629284) (lf 286739)) (node (lf 12013838499) (lf 981901276059746388) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 105558888153140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 1103463281961631756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 3391869) (lf 7969930296323065118788) (lf 1155211)) (node (lf 59926403964941) (lf 1026906483658752028) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448519) (lf 1008906378532274230) (lf 14027448519) (lf 14027448519)) (node (lf 15839396016) (lf 1103496269055787046) (lf 15839396016) (lf 15839396016))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 126450682724392) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 1116998268757917760) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 7969687068957837836296) (lf 1810621) (lf 1810621))) (node (node (lf 8043492070650799079562) (lf 5771837451) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 981879282806980652) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001999) (lf 15435907174) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260709) (lf 747674510937079820) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3342681) (lf 909828290939273254) (lf 1597587)) (node (lf 125905692565667) (lf 126452897726550) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 15301640244) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 1103464382010146836) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647185) (lf 85765799510027) (lf 1071975465952804952) (lf 647185)) (node (lf 130303739076749) (lf 8265042150715703230492) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 13422362682) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 134703463465030) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 1105972) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 7114014760) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 8412670170690432434248) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 7305703361494888349704) (lf 3260675) (lf 3260675))) (node (node (lf 12684861589) (lf 954868683179196480) (lf 12684861589) (lf 12684861589)) (node (lf 5033730115) (lf 105564659515436) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348696) (lf 9150611997831264501844) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440941) (lf 101165002719252) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 891806191687614506) (lf 11074084997)) (node (lf 127005875364007) (lf 125353386131556) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 1035951066443415604) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261609034) (lf 855766400827375638) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 123151745466426) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1103500669249847366) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 136348770959412) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 15033172008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 9150593976835685220424) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195149) (lf 7969885227341442498568) (lf 3195149) (lf 3195149))) (node (node (lf 1564831) (lf 1026930675263766600) (lf 1564831) (lf 1564831)) (node (lf 55531042021443) (lf 126455380754476) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 8486529214475047567450) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 747680008495218710) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3482023) (lf 972886383511928902) (lf 1368199)) (node (lf 10920940888539839889416) (lf 1026906483658653724) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 113263322349706) (lf 9150485880549023481910) (lf 113263322349706) (lf 113263322349706)) (node (lf 1648378493358686254) (lf 1103486373316771876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 11879456909) (lf 5771689995) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 11543085096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785989) (lf 8486403099391829803072) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267224) (lf 630578721601978376) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14564139157) (lf 981884783653765174) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244535) (lf 136347495612456) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 15301640278) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 1843357) (lf 15033524320) (lf 1843357) (lf 1843357)) (node (lf 1026937276495052932) (lf 1116987273641803820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280644) (lf 1103472077786349576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 101165405372442) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 972867686445547556) (lf 1106053)) (node (lf 15235080355) (lf 1026937272333533268) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 13422362676) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 1103472078054785036) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 24740957921293) (lf 3506557) (lf 909835983359918150) (lf 24740957921293)) (node (lf 11068532859376786292772) (lf 8412535038512355262492) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972619) (lf 8412697182392592056374) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 1103478677137915946) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 94563771711499) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 100061329932328) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 8486529200181396406336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577716415) (lf 7305649318299359805448) (lf 16577716415) (lf 16577716415))) (node (node (lf 1286173) (lf 125353386082362) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 7379517379178834346028) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913153249393488019486) (lf 1026937269984608340) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227943) (lf 792710507210866700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3490139) (lf 101166210678822) (lf 872488965)) (node (lf 1026915284114751620) (lf 136348770959446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 116554004594740) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 1103475377126588436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 10470088732) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 116558702215196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322158224) (lf 1035937872303685690) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 118759604838488) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 116553870114827) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1035933474257109032) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 1008916274136924232) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326211) (lf 855785093397463048) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 981890277923356683) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 900814489246040108) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212113) (lf 119853881704534) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 7969885233938512265236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 7969885249331675054128) (lf 13221601413)) (node (lf 1035927981531652230) (lf 126452897759334) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819716) (lf 12214288438) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 134700241584150) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 9060122664) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 85769021210652) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 119853881704506) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1103500669518282826) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 900819990092513334) (lf 14563860629) (lf 14563860629)) (node (lf 16711688377) (lf 16643981352) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1035937872572366920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 7969930263337716285448) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1117002668079775816) (lf 14966579355) (lf 14966579355)) (node (lf 11953940559313576148996) (lf 8265096202707324796972) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789603) (lf 9150621008329054142554) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 882806692101259286) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3506547) (lf 972888582535184458) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 774704901304713244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 123157516910646) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 1103496268921569316) (lf 1958095) (lf 1958095))) (node (node (lf 14026940553) (lf 123151745089547) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 1008900880973791272) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 119859653066816) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 7305577260705321746440) (lf 1007723) (lf 1007723))) (node (node (lf 14564139145) (lf 1116992772206690358) (lf 14564139145) (lf 14564139145)) (node (lf 34638576148511) (lf 1035951066443415592) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 123159932829786) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 1843345) (lf 15436144742) (lf 1843345) (lf 1843345)) (node (lf 56630687883331) (lf 1026920777309929524) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 134702523547656) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260741) (lf 828753601907441700) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 765702103586127908) (lf 90117)) (node (lf 2617548835) (lf 868363) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 123151745237044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820014244) (lf 1103496267042521096) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13490069641) (lf 3449251) (lf 118759604682840) (lf 13490069641)) (node (lf 94569476931722) (lf 85765799706652) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 954863182332723254) (lf 5302214727) (lf 5302214727)) (node (lf 16040960177) (lf 1103478676869480486) (lf 16040960177) (lf 16040960177))) (node (node (lf 1543675923) (lf 136348770959400) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 105557411659816) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 136352327729216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 6124994647185017716744) (lf 893021) (lf 893021))) (node (node (lf 85232590831888008332066826) (lf 109955995090955) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575607) (lf 126450951569448) (lf 12953575607) (lf 12953575607)) (node (lf 14832853149) (lf 125359358771296) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 828744804203675660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3490133) (lf 828759099599880230) (lf 1204359)) (node (lf 55528088969251) (lf 119855827861590) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729796874311) (lf 1026930672914726964) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 1103490769752735756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95118293049477) (lf 85770966990876) (lf 8781623065464292442182) (lf 95118293049477)) (node (lf 103915460059301) (lf 105563585773596) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1103489672657010736) (lf 811091) (lf 811091))) (node (node (lf 29139004465157) (lf 100059182432267) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461588500) (lf 1116992771199516712) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882133) (lf 123158724870216) (lf 66526426882133) (lf 66526426882133)) (node (lf 15973728446) (lf 6494001586253917896712) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279072873654419468) (lf 136348502523962) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115557171377) (lf 9150404810258172526636) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 9150566961834990714964) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 8781559983183671934988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 909818391173873702) (lf 2483134469)) (node (lf 56628540203047) (lf 1117012563415990362) (lf 56628540203047) (lf 56628540203047)) (node (lf 99135754527523827993837576) (lf 123151745466420) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731139051561) (lf 1103500665894404116) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 85770967367708) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 126454307012636) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 15033172026) (lf 5839151171) (lf 5839151171)) (node (lf 958565) (lf 1103500668712976446) (lf 958565) (lf 958565))) (node (node (lf 10256777031044682629126) (lf 123154631229492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 1026930672914726952) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 8265123239698251857992) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1116998270033264704) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 900814490588217388) (lf 15235326147) (lf 15235326147)) (node (lf 15101305049) (lf 1117015860944044118) (lf 15101305049) (lf 15101305049)) (node (lf 3391797) (lf 972858890352525332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3457387) (lf 104465953521726) (lf 1105927)) (node (lf 26940786663433) (lf 774704900767809564) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882211803272) (lf 105565330604086) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941677) (lf 1103496268250480666) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 109960223064104) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1008892085552283676) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 126450951569466) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 134704670769240) (lf 2023655) (lf 2023655))) (node (node (lf 14563860617) (lf 954863185621057590) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957843482) (lf 116555346772008) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245066907) (lf 123159530176596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 5534689831825006821388) (lf 3178773) (lf 3178773))) (node (node (lf 12953313437) (lf 704523) (lf 12953313437) (lf 12953313437)) (node (lf 125908377215173) (lf 8265123224305089069100) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139264581) (lf 1117015860944126048) (lf 57731139264581) (lf 57731139264581)) (node (lf 3350935) (lf 891795196571336726) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 8781442902787499622436) (lf 155659)) (node (lf 6644097059) (lf 16644137080) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 900825483422728244) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 134699302060040) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 3187075) (lf 7674737355146901635140) (lf 221195)) (node (lf 26941055131661) (lf 85767678754844) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 954863183674900534) (lf 7449731143) (lf 7449731143)) (node (lf 15973843120) (lf 1103486373450989606) (lf 15973843120) (lf 15973843120))) (node (node (lf 10134659219) (lf 864785695783780396) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 5771788328) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 8486457142587358347328) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007229) (lf 7969669054559328321544) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 116557292929082) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 94561892728876) (lf 12819292319) (lf 12819292319)) (node (lf 1008927827197329564) (lf 126459138850916) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490079) (lf 738667311682322444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3490135) (lf 855785095410728998) (lf 1335435)) (node (lf 55528894308389) (lf 123154631229526) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259986953) (lf 704564) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 1103503963892465676) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 139275) (lf 85765396856843) (lf 999910174930747466) (lf 139275)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 9150620988537844842550) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023669) (lf 134701986414640) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645083369476) (lf 105562444922932) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578662) (lf 123151745237032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 136352864600136) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 747672311913824264) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 12886007872) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118384) (lf 1026915279751823404) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7305658332095684329492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 909828291207708714) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1117015861950873696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 1026940568519524404) (lf 119311039013063) (lf 119311039013063)) (node (lf 59930565173291) (lf 747680009770287126) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1302667) (lf 1008892084880637963) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 8265096193911231774748) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 16643981370) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 1103500669115629636) (lf 2007269) (lf 2007269))) (node (node (lf 10671546515) (lf 9329000500) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 14227767336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 8412724213885960978504) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 7969876220142187741192) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 109960223178824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14161633475) (lf 119858310889516) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 136347495776342) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6494001593950499291158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3285391) (lf 999906881764573252) (lf 581639)) (node (lf 57727649128485) (lf 10469310492) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328513094792527882) (lf 900819986804178998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076833839) (lf 1103478676735262756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 116557292929064) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 900825484362317888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 5460866824533992112136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1777813) (lf 100064886964278) (lf 1777813) (lf 1777813)) (node (lf 12684992669) (lf 125351037157416) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 136353669906516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391))) (node (node (lf 15101075615) (lf 14630871130) (lf 15101075615) (lf 15101075615)) (node (lf 954873085387358340) (lf 9150593961442522431532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930430971973) (lf 1103463281693196296) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473729) (lf 828755800259641370) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 101166076461092) (lf 548883)) (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 981890277923356724) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214782563847118798918) (lf 666609718919331852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 3416479) (lf 936856481612562500) (lf 1269899)) (node (lf 26941055082509) (lf 1116978477548339228) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1026920777310191670) (lf 14966989007) (lf 14966989007)) (node (lf 974965) (lf 1103500667102363686) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 136347495333928) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 8412697187890150195264) (lf 47834326425623) (lf 47834326425623)) (node (lf 134156258083004) (lf 6125057697579801018376) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 981871590655615114) (lf 119855827861562) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 21475369022) (lf 1008900880973856812) (lf 21475369022) (lf 21475369022)) (node (lf 53332690001951) (lf 136354877866086) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309861) (lf 828755799320117260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3359067) (lf 936849888703545382) (lf 1597603)) (node (lf 125905692565637) (lf 126453166162006) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 15435874356) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 1103466581033435156) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 864776894657298443) (lf 253963) (lf 253963)) (node (lf 6936768500368374268044) (lf 8412616103305648078876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 954873077803057210) (lf 15101206729) (lf 15101206729)) (node (lf 2023651) (lf 134703731900490) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 425995) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 136347495383080) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 8486457146985404858440) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3285391) (lf 7969786148149640167432) (lf 3285391) (lf 3285391))) (node (node (lf 14832345237) (lf 954868679756480523) (lf 14832345237) (lf 14832345237)) (node (lf 5570601027) (lf 9150449846254446313516) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401457348688) (lf 1117009263874359380) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 972870984980430890) (lf 13221568645)) (node (lf 819750800901554310) (lf 1117018060974129252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1117015860944044084) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609002) (lf 1103489670912180246) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 1116978478823964700) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 7114244154) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 972886379418288198) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 100064618299446) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 15301640232) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 8486529204579442917448) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))) (node (node (lf 1826975) (lf 1035937874518523976) (lf 1826975) (lf 1826975)) (node (lf 55531042054213) (lf 11543593004) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 1026940568922259546) (lf 6913024035) (lf 6913024035)) (node (lf 3391803) (lf 8781397859094644441110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3359091) (lf 999907981276201030) (lf 1630343)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 119860593516682) (lf 116560447045686) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958119) (lf 1103489671851704356) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 9328836648) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 954857684640038952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 9150485886046581620800) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437720) (lf 5534689829625983565832) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1515657) (lf 1026920777309929483) (lf 1515657) (lf 1515657)) (node (lf 35738356211759) (lf 1026940568519524392) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321755) (lf 15435874390) (lf 6510321755) (lf 6510321755)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))) (node (node (lf 12953297041) (lf 15301640199) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276696404100) (lf 12214255668) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 107598678076773038304280612) (lf 1103473177297993736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 936833391868379162) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1071946878650482724) (lf 1138821)) (node (lf 12013887651) (lf 1026937269984591883) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 954873077803057204) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563297027211302) (lf 1103475376589717516) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 7969930297422576746566) (lf 80999653353768227677749252)) (node (lf 11068532859376786292748) (lf 864776894657544220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 981884781439172662) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 134702523826218) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 14161240211) (lf 14161240211)) (node (lf 100067571941522) (lf 1008906378532012072) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511405016791359471638) (lf 1116998268758081600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040845503) (lf 7969732104954111623176) (lf 16040845503) (lf 16040845503))) (node (node (lf 15944730714125) (lf 125351036928011) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575613) (lf 100067101294636) (lf 12953575613) (lf 12953575613)) (node (lf 12913148743045081579550) (lf 1035944469373567060) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260711) (lf 972878683977744396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1071957877524906022) (lf 1409359877)) (node (lf 125355399856260) (lf 1008926169741606923) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852041) (lf 1008922871206674484) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500754985) (lf 134702523645972) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 10469212171) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 10469687324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1117002666804314170) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 134705074077790) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 9060401204) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1116998268757737512) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1026930672914841672) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 981890281211904064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 8043681230626878980140) (lf 5570650179) (lf 5570650179)) (node (lf 15101321437) (lf 1117012562409111638) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 8191246162823429537812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 891809490222497840) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1117019160485757030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 981884780365168694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742821) (lf 1071939182941552662) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695919) (lf 3489988619) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1116978477548617756) (lf 16040468655) (lf 16040468655)) (node (lf 51132995624981) (lf 1117012562409111610) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 1103500669920936016) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237129) (lf 12214255623) (lf 1237129) (lf 1237129)) (node (lf 136352328261814) (lf 116554004594728) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 9150620998433449492552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 936823496263729160) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 9150539918246993887276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 1117012562409242714) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 111063023288394) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 94568469331996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 125356540198966) (lf 5436465227) (lf 5436465227)) (node (lf 1958063) (lf 1103500666968145956) (lf 1958063) (lf 1958063))) (node (node (lf 1450129) (lf 125353386082344) (lf 1450129) (lf 1450129)) (node (lf 12953460911) (lf 1026915279751708712) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 123158187999296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 7674512142180183867400) (lf 1007707) (lf 1007707))) (node (node (lf 972878684649324680) (lf 105562176487482) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 1117015860944044072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321693) (lf 125358956118106) (lf 6510321693) (lf 6510321693)) (node (lf 3244315) (lf 7969660049559096819724) (lf 3244315) (lf 3244315))) (node (node (lf 1843393) (lf 15435874315) (lf 1843393) (lf 1843393)) (node (lf 56630687948871) (lf 1116992771199516724) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260036) (lf 1103486371437723656) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342661) (lf 7969741127546529169444) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 828759099465662500) (lf 155653)) (node (lf 2885984291) (lf 1138794) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 125351036928052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1103500665089097736) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3473785) (lf 122058139566174) (lf 900799099506311300)) (node (lf 95668988559498) (lf 864776894657495068) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 8265096208204882935862) (lf 6375989323) (lf 6375989323)) (node (lf 16040730801) (lf 101166210785318) (lf 16040730801) (lf 16040730801))) (node (node (lf 1812111379) (lf 94561490010123) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 109955995041832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 954868679890862144) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711434936395595868) (lf 6493929528659879837704) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 85232590957989897410068490) (lf 1105978) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 1117019159478976552) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 126458870415456) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3539285) (lf 7305703377987562766374) (lf 1335431)) (node (lf 55528894275619) (lf 119856096297046) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 1035937872303685684) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1103492968776024076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 85764591550475) (lf 999907975907491910) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 7822284264148849655836) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 8486529194683838267446) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 1103490772168654896) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 3892740107) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 105557411708968) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 125357748158536) (lf 53332287348809) (lf 53332287348809)) (node (lf 135255903944894) (lf 828753600028393480) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10537361557) (lf 136347495383051) (lf 10537361557) (lf 10537361557)) (node (lf 12953559225) (lf 900814488306401324) (lf 12953559225) (lf 12953559225)) (node (lf 14967070927) (lf 8412724220483030745172) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 936825695286984716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 972868785957175334) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1117012563684425818) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 125351037157428) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 134700107366420) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 85767678558219) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 10469851164) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 15301640250) (lf 5839151123) (lf 5839151123)) (node (lf 958549) (lf 134702925938750) (lf 958549) (lf 958549))) (node (node (lf 10256777044238822162438) (lf 125353386082356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 1035937872303685672) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 8486484168583169130568) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 101164197412872) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 13422878792) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 9150485875051465343020) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 1035953265466703958) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 999880488116797460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3539307) (lf 891820490707484740) (lf 73735)) (node (lf 57727649128487) (lf 85765396955164) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1103500666297057306) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 1105960) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 136347495776314) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023607) (lf 118755511042136) (lf 2023607) (lf 2023607))) (node (node (lf 14564139159) (lf 954863182198259723) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 1117009263874179112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 125358553464916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157))) (node (node (lf 15100797085) (lf 1138774) (lf 15100797085) (lf 15100797085)) (node (lf 125907571875973) (lf 8412697176895033917484) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930162520133) (lf 9150621013826612281444) (lf 59930162520133) (lf 59930162520133)) (node (lf 3375425) (lf 972859989864153110) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 891813892295540772) (lf 286731)) (node (lf 11208532131) (lf 116557292945492) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 12885426228) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273252903) (lf 1103512759717183496) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 3219847) (lf 7969885260326791331908) (lf 352267)) (node (lf 24741897609229) (lf 981870486713958428) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 9150539923744552026166) (lf 7449862223) (lf 7449862223)) (node (lf 130857723101360) (lf 1103489671985922086) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10403094675) (lf 900814492534374444) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 123151745187880) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1008911876090413120) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 675614717875765256) (lf 1941725) (lf 1941725))) (node (node (lf 120407194820755) (lf 116553870163979) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144030826654) (lf 900814488306352172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 15301689444) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 828753600296828940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3178841) (lf 882806693175001126) (lf 1597579)) (node (lf 55528894341157) (lf 125353386082390) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 14630469684) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 134699570495500) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253969) (lf 819740903148535836) (lf 972891875701358672) (lf 253969)) (node (lf 130304007577765) (lf 109961632350236) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 1116992771199942710) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 134702926594110) (lf 2007267) (lf 2007267))) (node (node (lf 10537312403) (lf 109960223064116) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 125351036928040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 954873077937373256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 6494019600652427411464) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 12885426187) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 94565114003500) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 8486529211176512684116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 936849887495585812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 972878685991010346) (lf 9463472261)) (node (lf 100617059360931) (lf 1117015860944044043) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912455614601) (lf 1117012562409111604) (lf 114912455614601) (lf 114912455614601)) (node (lf 59930564976683) (lf 1103478675795738646) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 116554004594746) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 134703328591940) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 136348502523956) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 704552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 8486511190180933402696) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 882780300735184904) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 981894678989979720) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 123156845821996) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 1008926170412744794) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3309935) (lf 107764488405060) (lf 1122439)) (node (lf 57727112224777) (lf 954848888546983964) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 8265042165009354391606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 134702523777060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731940489) (lf 116553870016523) (lf 9731940489) (lf 9731940489)) (node (lf 26941055115281) (lf 819749693805658152) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 8265042170506912530496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 7305541231908302716936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416360585) (lf 981884783385329718) (lf 12416360585) (lf 12416360585)) (node (lf 105565801250972) (lf 126450683002920) (lf 105565801250972) (lf 105565801250972)) (node (lf 990912328639266970) (lf 14630469718) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 6493920523659648335884) (lf 3211543) (lf 3211543))) (node (node (lf 1286289) (lf 15033491552) (lf 1286289) (lf 1286289)) (node (lf 1026930679425286276) (lf 8486529189186280128556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 1103464381204840456) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 7453250302382673575962) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 891802893152731172) (lf 548899)) (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1026926274868150324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798886) (lf 1103464381473275916) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 3441021) (lf 972885278631592004) (lf 1400971)) (node (lf 59926672416781) (lf 100066027552796) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730831) (lf 1035927976699150390) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 134701315325990) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 954857688062918700) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 12214255656) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 8486511185782886891584) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847519) (lf 6493992579054663139336) (lf 16577847519) (lf 16577847519))) (node (node (lf 981870491076804746) (lf 119852807700491) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028272) (lf 1026915279751774252) (lf 175926223028272) (lf 175926223028272)) (node (lf 52232909938767) (lf 16643981418) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 972878685722574886) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 9329000534) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 868404) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 1103472078591655956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 864776899690758172) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 8486403079600620503068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399313) (lf 109956934729786) (lf 14027399313) (lf 14027399313)) (node (lf 2023635) (lf 134704134553680) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 1138740) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 12885426216) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495457864) (lf 954873079279550536) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293443) (lf 792708308187611144) (lf 3293443) (lf 3293443))) (node (node (lf 12684861581) (lf 105562176667712) (lf 12684861581) (lf 12684861581)) (node (lf 5033746499) (lf 109962706092076) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 1026940568519524438) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 882786897804951572) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 972878686393663536) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1117018059967332363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 1035953265466703924) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288167125515646877738) (lf 1103496267982045206) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695879) (lf 94560953106443) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1008892084881113116) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 136347495612474) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 134703462809670) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237141) (lf 100059450884107) (lf 1237141) (lf 1237141)) (node (lf 136902151184567) (lf 15435874344) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1026930673317609544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 891787499989942280) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 109960223342664) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 136350985551916) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 9150612001129799385178) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 828755799991205910) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3391859) (lf 108864000032838) (lf 1122313)) (node (lf 58827831877675) (lf 85769020833820) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860392116362) (lf 12214517814) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040911055) (lf 1103490771363348516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187977) (lf 119855827861544) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681310224) (lf 94563771711528) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510599237829) (lf 116561118134336) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437688) (lf 828743704423596040) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1777801) (lf 1035927978913873974) (lf 1777801) (lf 1777801)) (node (lf 35738356211743) (lf 1117012562409111592) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869909) (lf 868438) (lf 6241869909) (lf 6241869909)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231))) (node (node (lf 15100780689) (lf 15301640203) (lf 15100780689) (lf 15100780689)) (node (lf 1630279) (lf 954863182198259764) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 1103475376321282056) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195205) (lf 6272640672762163413028) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 828755801064947750) (lf 1204357)) (node (lf 15235113123) (lf 1035944471588290644) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 109956934729780) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1103478675124649996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 936857581124190278) (lf 9887580933094851559428)) (node (lf 11068532857727317475340) (lf 10469457948) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 9150566945342316298294) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 1103500667370799146) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 1026915279751708683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 1026920777309929512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 116561655005256) (lf 1777753) (lf 1777753)) (node (lf 16510730462) (lf 738665112659066888) (lf 16510730462) (lf 16510730462))) (node (node (lf 1279038238836817932) (lf 126452897726522) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 7822239236948668891180) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1117009263874195540) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 101164465848332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 7305766428382346068006) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1008926172627337306) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1026937269984591924) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273269289) (lf 1103486372243030036) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 10470121500) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 119857237147676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 14227767354) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 16443179112) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 5771788299) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 13422362664) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1035937872303800392) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1008911876090232843) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8265042159511796252716) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1026943867054456918) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 891794097059708948) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 972874283515314224) (lf 13221666949)) (node (lf 26940786663461) (lf 1117019160754192486) (lf 26940786663461) (lf 26940786663461)) (node (lf 936859236700815496) (lf 1008906378532044854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 1103472078994309146) (lf 7315742765) (lf 7315742765))) (node (node (lf 7600842271574581133446) (lf 100059182333963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 8412697168098940895260) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1117015860944044090) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 972891876976427088) (lf 2040055) (lf 2040055))) (node (node (lf 1515671) (lf 12214919222) (lf 1515671) (lf 1515671)) (node (lf 34638576050203) (lf 1008922871206674472) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 1117002666804592712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 8191327221019652587528) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 14227767307) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1008900880974135340) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 8486529217773582450784) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 909828289865531414) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 972891881070067792) (lf 9740205152082650513412)) (node (lf 783720904639398026) (lf 8043555121041219354652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 126456051843126) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 1103503965503078436) (lf 16040911055) (lf 16040911055))) (node (node (lf 1712273) (lf 125351036780555) (lf 1712273) (lf 1712273)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 125357211287616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 7969660047360073564168) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 105557411708939) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570974) (lf 1035953265466703912) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6241820701) (lf 126458467762266) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083))) (node (node (lf 15101075601) (lf 15436177510) (lf 15101075601) (lf 15101075601)) (node (lf 98530627489893313900199942) (lf 105557411708980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 1103489669972656136) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162439) (lf 747687705076613156) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7969786163542802956324) (lf 286725)) (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 7114014772) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273482311) (lf 972852294557827080) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1138699) (lf 3506553) (lf 130854232637544) (lf 1138699)) (node (lf 1417261) (lf 10469408796) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 15906513073) (lf 134702523793446) (lf 15906513073) (lf 15906513073))) (node (node (lf 5570207763) (lf 94567328546860) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 426024) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8265096213702441074752) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 828744803935240200) (lf 2007277) (lf 2007277))) (node (node (lf 87421711769747) (lf 475147) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 136347495776296) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 15033253984) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 828747003226963980) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597575) (lf 3359063) (lf 7969786164642314584102) (lf 1597575)) (node (lf 29140078370853) (lf 123154362794070) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 1117002666804314164) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 1103496267310956556) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 702640716170477700) (lf 774704906874748956) (lf 936859780147445834) (lf 702640716170477700)) (node (lf 130303739125901) (lf 864776896133988380) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 1026920777712959542) (lf 53331750363153) (lf 53331750363153)) (node (lf 679987) (lf 1103496269726875696) (lf 679987) (lf 679987))) (node (node (lf 10182836931262867980292) (lf 105562176487476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 109955995090984) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 126457259802696) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371))) (node (node (lf 10537361549) (lf 136348770959418) (lf 10537361549) (lf 10537361549)) (node (lf 12953559217) (lf 11543199788) (lf 12953559217) (lf 12953559217)) (node (lf 14967070879) (lf 8486511196778003169364) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 972854492306014220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 8781623047872106397734) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1026943867054456843) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 126450683002932) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282128667113555558440) (lf 1103472078725873686) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433745) (lf 85771235803164) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 136349911810076) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 15435874362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 958517) (lf 1103490773510832196) (lf 958517) (lf 958517))) (node (node (lf 10256777044239291965446) (lf 125351036878859) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 109958276907048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 981894677043822664) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 13422911560) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 116559775957036) (lf 14161600707) (lf 14161600707)) (node (lf 15101272273) (lf 1117018059967332438) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 828747003898052630) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3162479) (lf 936856486981271620) (lf 188423)) (node (lf 57727112241161) (lf 85765799608348) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 9150449851752004452406) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1103473179177041956) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 327691) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 109964048269376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 134705073422430) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220745) (lf 954863185889493046) (lf 1220745) (lf 1220745)) (node (lf 12953559213) (lf 119852807929896) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 126458065109076) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 6051198665889813790732) (lf 3227925) (lf 3227925))) (node (node (lf 1581215) (lf 14630838362) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 981879283881033772) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520101) (lf 1117018059967381604) (lf 59930162520101) (lf 59930162520101)) (node (lf 3408193) (lf 828753601236353050) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3244363) (lf 972878685588357156) (lf 548875)) (node (lf 11476967587) (lf 116554004594699) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 954868679756480564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 56631493189671) (lf 666609718516678668) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 3375485) (lf 891820485338775620) (lf 614411)) (node (lf 59926403964965) (lf 1008892084880834588) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448523) (lf 981884780365398070) (lf 14027448523) (lf 14027448523)) (node (lf 15973613744) (lf 1103490771497566246) (lf 15973613744) (lf 15973613744))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 125351036878888) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 1035933474257289280) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 7305604282303086018568) (lf 1941693) (lf 1941693))) (node (node (lf 711654513434574986) (lf 9060401210) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 11543150636) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 136354743648356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7453232280287582666764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3277145) (lf 891813892429758502) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 125353654517846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 15033172020) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 1103512759985618956) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385041) (lf 819740897712504843) (lf 999917871512141912) (lf 385041)) (node (lf 130304007577741) (lf 900805693153017884) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 12885426234) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 134703329247300) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 109955995041803) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 126450682773544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 8265096218100487585864) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 10537312397) (lf 12886040640) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 1116987273641410604) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 1026937270387376212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 972878684514615316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 101166479114282) (lf 10000343173)) (node (lf 127005875298467) (lf 1035953267681312868) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125705) (lf 1026943867054456884) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076604459) (lf 134702523662358) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 1026906483658555403) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 954848890023739420) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1117009263874179130) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1103496271203270726) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 136347495333899) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 14630469672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1008916274808094792) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))) (node (node (lf 1302679) (lf 981894679258415176) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 125355869110316) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 9150593986731289870426) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7305658333195195957270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3342703) (lf 936857586492899398) (lf 1237127)) (node (lf 57727649128457) (lf 85767678656540) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982089117834) (lf 8486403093894271664182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1648378493627121710) (lf 101166076616740) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1187981) (lf 9060401192) (lf 1187981) (lf 1187981)) (node (lf 35737416572945) (lf 94561892663336) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530437) (lf 8412616123096857378880) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 7969624018563054534664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563844233) (lf 981884780365135883) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 7114244136) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 15033172054) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 828743704692031500) (lf 3227927) (lf 3227927))) (node (node (lf 1581213) (lf 15033171979) (lf 1581213) (lf 1581213)) (node (lf 8412670170696942895236) (lf 9150611975841031946284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162274341) (lf 675614719150833672) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522881) (lf 972878684917268506) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 936838889426518052) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1008922874092453972) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1035933474257109044) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 1103466580496564236) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 3473789) (lf 7969903275824812474438) (lf 1663115)) (node (lf 59926403915789) (lf 819740899860201500) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 1116992771199778870) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 1103512761730449446) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 954863182198259752) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 9150593972437638709312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577847487) (lf 828752500516749320) (lf 16577847487) (lf 16577847487))) (node (node (lf 981871590588432522) (lf 119856096297018) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 21475369008) (lf 1116987273641361452) (lf 21475369008) (lf 21475369008)) (node (lf 105784551419033653416149022) (lf 1008922871206690900) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 765688909446594572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3440987) (lf 999900283486847014) (lf 1089541)) (node (lf 125355869642914) (lf 136348502523990) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259970569) (lf 16643981364) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 1103473178103300116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647179) (lf 900805696441352220) (lf 647179) (lf 647179)) (node (lf 8707655931444491223180) (lf 9150485866255372320796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206673) (lf 981894675969933370) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 134704671424600) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 116557292929076) (lf 14295408773) (lf 14295408773)) (node (lf 135802505339063) (lf 1026926274868150312) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 9150539933640156676168) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3318163) (lf 8781442887394336833544) (lf 3318163) (lf 3318163))) (node (node (lf 14832345229) (lf 981890280943468608) (lf 14832345229) (lf 14832345229)) (node (lf 5570617411) (lf 7822320301741961707564) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401323098192) (lf 1035947767908483158) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178801) (lf 7674737328758622568468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 101166881767472) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1117018061242564708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 1117018059967332404) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176132714901618730) (lf 1103500666028621846) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433759) (lf 94567328481320) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1026906483659030556) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 1026940568519524410) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798679) (lf 1103512763877933126) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659209) (lf 864791193073483830) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 868392) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 9150611991234194735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 909801898499457032) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1117002667811340360) (lf 12819095707) (lf 12819095707)) (node (lf 11953868501719538221060) (lf 954857684774584364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369789635) (lf 1035947768177016922) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 855785094336987158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 1071965575314260038) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 119858981978166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 1103492970386636836) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456905) (lf 119852807553035) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 981879282806915112) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 12885606464) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 7231790284410349322248) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1777849) (lf 100064887128118) (lf 1777849) (lf 1777849)) (node (lf 34638576148527) (lf 1026943867054456872) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869853) (lf 16643981398) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 1581201) (lf 15301959780) (lf 1581201) (lf 1581201)) (node (lf 56630687899719) (lf 100061329932340) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 1103478674856214536) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 6494001601647080685604) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7305676356389798494246) (lf 1335429)) (node (lf 1351717) (lf 1117009264881107028) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 981894675969933364) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 134702523580428) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652990688889487364) (lf 9060171787) (lf 8191327255104513048646) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1026906483658801180) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8412724203990356328502) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 134702523875376) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 1035922481355735084) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 1035927976698888232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287348821) (lf 13422477384) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510730430) (lf 8781388844198808289288) (lf 16510730430) (lf 16510730430))) (node (node (lf 1279072873654468620) (lf 7114014731) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575609) (lf 819749695953223724) (lf 12953575609) (lf 12953575609)) (node (lf 15101321435) (lf 8412697198885266473044) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 7453376395475658784780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 7969885243834116915238) (lf 4630585349)) (node (lf 125355869642884) (lf 1026940570868416602) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745161) (lf 1117009263874179124) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 1103489670777962516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 704570) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 134706147819630) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447049751) (lf 9328836660) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 954873077803057192) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 109958277021768) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 936849886690279432) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 1026926277217255488) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8412616112101741101100) (lf 13624713411) (lf 13624713411)) (node (lf 15101321433) (lf 1035951066443415638) (lf 15101321433) (lf 15101321433)) (node (lf 3326257) (lf 909808495569223700) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 1071953475720249392) (lf 13221798021)) (node (lf 22542605918217) (lf 136347495776267) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 1026920777309962294) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 134702523695130) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 9060171816) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150566931048665137180) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 1035953265466703930) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 1103503968455868496) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777815) (lf 12214255627) (lf 1777815) (lf 1777815)) (node (lf 11585104751532957909034) (lf 1026937269984591912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 14227783764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 972852293282758664) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 14228217940) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1026915279752052780) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 9150612004428334268512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277119) (lf 101165136936982) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205152083120300038) (lf 3408249) (lf 114361558171728) (lf 9740205152083120300038)) (node (lf 783720904639398026) (lf 8264916049926136627228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 12214681654) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 134701181108260) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 126452897726504) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 100059182432296) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 126456722931776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 8191020976244990836744) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 105562444922938) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 125351439925288) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305051) (lf 14630600794) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 666609717644263436) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880251736208) (lf 868359) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217785703672605851654) (lf 475188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 1103490769484300296) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211591) (lf 6494019616045590200356) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da643587688eb7019405f80650eb621ec3b791bd0281479607e8690a3c702348c151e18ffa1d0a239c09708e546fe1da91bea28f0b248a34813902612b28efc7ff101b223440651dd812a0b5406e51db81f603723abc065017e1d5c445874300f6001c8a451d9860203728b4c0bf22d2050a400c0bf0eae1d6c445887b0e86200403c800907f911de04b8476a3af01c416b80dca3ab10c425451d386521e728e8c329230511ce2478472a39f00e404f475f817e1d7c8e6c84310da19c2397c0e709061cba8e4c47b00ca0ed48e451cb80ca472621283fea26302fc8988756a38f039c244860d0e5d470e8e180bea38b025c24d8472a3871d6c3a3807aa383171c25c47618ec202fa8dfc64f08d946f61928252a3771d1c40b472f84de10ac032872ea3731d5c05f4cd986ba193c2aa8cd8a293452412351b1a36202fa43ac89310ea1aa28dbc5ab095946d61de84f707d546ce032825f007a01da8b8c7470f75454e032803f086e01e23cec06522e2210c3ce82450022001c8a9517180ca1d2c3b99170a3631d743efc86b0fbd46be8b5877a8f57210c3d5515b812a456a141c20f05051fde43d87f6a35b083c15c48078fc6201a39bc737017d45661ae80bf22b206028d5c2db0d11465e04a9196a35346641cb4283812a0a7c1415163841a458a8d3c06501c2026c03c91a58e8e1d4a8d1c109028109de1ae8276a34315cc260858f0ab144fe038913ea33f023413b519d85d60e5a3e9c8930fa51ea643587a8a33720643f18754881b01cc24883bd0819029604880f1055602928ccc8810fd1465e10a82dd0509465616b8252a3271bb48c8c70510fe224c44847a190e21e820cbc093032d1cf639e8822a27f0b5c89f4835909216c23e8c89310691d063a087d09103220c440518f8ebe02fa40fc893103d4636363830b063d462e3198ce0a3130c2c18e4197839a04340cb47658eca22343a25181892a03723d2c6c7061646023acc0bf0eb21e923d1c88b0f45461e10386110495461643d87988e8f21ec3a3517580d2098c8ba518380ce02fc8b48148a3030c7410c8360a2ff22743e8517d812e11ca8bdc6c7063a44cc37640a9812202a23dcc7a50f720bca8bac03b00ed1d464468750a28b451417950c38d521c148618872814b015c0525167911a1e923cac06922e91cde3ab888b0e9d1ca63ca879d0e521cdc3a1880522cd45e63ad80be8e5f02fc3ab875b0e521cbc3a1880122cf459c03d517790f620028bac207048d45ce1da8515080945c603b800502811ee644687b8a2df025c8b6c48f01b91cce39980bea2d721ec3b751698ede21ec3ad47338e661d723dec7370f79459e00483fe8ed7222c3b5516580ee450e05f91430e85458e1718071066a094a3b8c86b0ef91cce39987710281458604880a6a29f453c3ca515f837e05028aec88b0f291de64468778a2b7083c14247fd91161ff28acc7790eb322343ac41938126064a8abc0c5060945563b8886b0f35454e0a0807722a31dac8a7c88b0e8545364468764847f025411f50dd812e43728a5c7370f39217e449885ea2931e7405f87370ebd08fe16f8280846f08dc00f823ea28f081c1225145817e1edc8a1c88b0ead450603882e3227f0834129513d80e60ef4208513b804244e60198234a193014c864488f911e1c12892c093032d1f3e339871e8e7f1cfc3e74219a24a1f4210bc21704321afa89bc6dd226b151436483590ded1bce36485410de51cf639e8886a22f445c3e8513390fe1f0e44987c28e77220439d87e9072144c63948813095544be36b83f70a2d44b610980348e831d043f28392a2570e4c19691298fca1f2e44e87caa24f152c8894bdf8a4e2f7a3e2c7c507261cec3f45125913a1f02891c31f21c31c1487087c4a243128c34446ef8d821bba851c52507ee428a88fc30904820caa43bc8770d5144763c2882191062082419c833113a1e0288dc6dd0e3d446644e8832a22f227443e511581f60c12889c6c90de544463548837110621da413c89d104d177e2ef86bea21f1e14886c8830f890bee18182fb01b9177e01780310bbd442e1b4871284fb0b7c13e510985ba09fa883c6eb220b16bc424c88111062122881c6cb0bf61c3427d51018d8a148425e84e6a1ff007401883eaa1fb127486a50fb86ce2e9a87cc097092e0f1423b50f7969635ac3208d64a1eb43d47ac84231ea143d68768f5b084e3d3a000c00700020b0c12382f30f2a222c3db50f3818a03242d450f1893a07742d450ef86ce1c4a876c43908423d52875c073081943a640190e790d61dc2872c0cf01aa00d2871c70510aa438644188948427084410986bea1bf01cc24b840ca1bb126423b50db8d121a4416d90d98942037286bc49321ab074c2d4483d911620f2869c0c301a207fa868c6c90dba1bda867c06d01ee0212866c5c50e2511be04b83bf08dd432e2488073088a0ef420750c980da03e4229808488df123c23750c78922113420650c58e0a0e4444888930fcd430e44e888ea1830b8414050bf8d821bb42f990bd90fe214e4498852a177189467650b98236064285bc6c10daa1bba85ac4cb099a00d2859c6fd06220dc41af4ced842a0b7412d45578ae61bec2c784c10aad33ae67585270a5233b2675cceb0a623432636cc6d18d614c46484c6d8a4e14a463646eb8d821baa220c3f70881) (ReplayFast.packedGroup 6 0xffc7d1d1e100f13e7e7d186111f3d42e62b190b8a4f307141948140834b04340e681a5031d49de0728045013d49d60c781930236159a939c74300f549c602c80a8a4df1a0c38946218a9e16a2087c031021e044420a861d8c3a188435f514784be451a1e4c5890e250f1e1e483c70d7d456604682cb22b11e4e3c98734a4db453c12350d78652435c8aa8244a4d745241f55269874e1c4a933c491081d0abe15780a89fbb056c7ee52658cf21c72931c2d901f60e841825261840646cc8a78244a4bf01bc0ed80dca4bb00e42189252a4b710ec92cc079095b1d3440c84aca4af066c04e439d873a0e3292ac2db060947ce03791f2a4a748d403c46878d0e1c4a928c0fb09721a1c866524f8b8207fa3d1c1df071909ee1ae82cb0eee1e8c925801104f5493602a9160a48b03c402b9244a4970d740e08180a4930dac33182baa48f0b640ef91bca48b0aac05450d983be4362921c3af07f9490602f83eaa47f127420a523d8586182c33650d985ce436291dc49d082548e61de9237893a43aa91ac7450ea20272919c30b06bd48c68c4821906bd46d602e91b4a45f1244875522d863a1f0c3f38390a457050c8738730a453124425c5227877a43aa912c3bd07d5488e3648712a4431c3c348521f82861dac3b1521d8a2a052290dc4e302514816902838ca43304a490bc7690e6148561de8414a427009411a52118c0a1052907c05722c14836109823ca4171d1c03d5209893e0ef420752078e721f02902c2e70e39480e1d783fea403124420a51e7809a45828eac4b30d21473e17382b7893e0372159c2b70e1e0aca8e5d0e30bed20ae41586a8a38f0e3c1c651bf81361d4c3a38076a37303cc05451a7877a0fba8c3c7050fde0e4a8b9c1b5036e1c4a8a4c3c307821afa876c1c310990ac602b82b0814f015c05342b1856202a244ec48109551ee61608289040a1ee413c489b90f2212c2d7489981fa12e21a7c055035e029a1a3c3470d6e0d3a3adc0710eb516560e48594912f1234338473781121cda44ac06922911cbe047872e91270b0c8e3472980d61ca213bc08d04ed224607491d4911b023c8df488b80d6461a441c48522e521ee04491a690ef01cc8f3487388fa472a438c089239d1e9637e87a490df016c11a486d887643b203dc06500f501de032807680fb019403e407980ca01e203fc06500fd195e37c86568cab1be432a46538df2194a328c6f90ca1157e37d855e8ab71bec2ad45f58d8617d22fbc6c30bed06060458180848b01a4122409f8112027a13cc08d04f1060e0458182830b022c0c2440180d610021ffc06b07fd026e044809a88d7023c23543fd80d60ff2202c06b0809100e0358402849701a4125424780d2091a124c0690491052603381488287019c0a1414580ce05120a3c067028d0506033814088d3023c234409d81120272190c6c706410c7e363831e86471b1c19144ed8d8a13b2275c6c509d513a636284e8863b1b1c18e427b811a09ea236c08f08d91bb636086ec86bf1bf41af455d8df615722acc6fb0ab10d9637e836486c71bf41b143618dfa0d82378c6c10de1139e36284e68be31b0c2f845f38d8617ca435c88310ed20a6441882890ab220c42a4867912621ca3c1c8930f051cb643d872c90b721ec42d476790f61d9a426c88b23711c9e44587269017222c43347f19116202a3f7c7f10fdd1f6e3f887da8f931fc43e447b58fe21ed23c4c7f10f11072e42681ca909721344254839909a20e2415c84d1055208e42688228f0f21343c3486390e2218a42cc87110b12026438880890af21c442b4739913a1ce242ec89d10b91f8e3f1886e908b1f8c42248318fc620c240cc7e310311fee3f187fa9087210c436479390861e4a263c86b098d20be435882e8e57223439547f5911a1fd23c7c88d0f1d1c1644d870490f32264382487391221c1240dc8970e091e2e44a87048d5321e4354473990e61aa2263c81b098d072e3c581ca802f1ce400b47358e6a005a398c731002d1cb639680168e571cac00b47278e4e005a1bdc35d03820b2c1bd514780d2451a8afc10900ce457a8cac071232946263639188a3431bec8d05109812a442213ec09504f9431e03990c68bfb1b2c2fe50bb80e242ea129c07104a511c604b847088eb025c23a425b80e2096a12bc07104ad0956038825484b301c412c4285812a0a1213fc09504fd0a0604a828089fb1b3427e440f80e6103a0a9c06f02a517ee36585fa8c071b2c30145ff8d9617fa300c6cb0c01140e366850289ff1b3427f44fb8d9a13ea280c6cd0a01021603680848deb1b2437a46f78d921bda85cc093217106460498190831f024c0c7419581260652208c0730821104e0398412a3ff1b7c88950df878a437a867c051219d33b60388ceca3fb1f1c3d9c8710f6545d60739174a3630d9c15a51a384ba0bca86bc1c100d20ca48d147a98b82435a053c09101de029a2cac59502921dcc3f083808b2b16548d88380882b01cc20a477d8f521df23f0c8430fc11e663cc887b0fb920463f18810a3f71d3c3bbc88b0eed47e601883f0a3ef024c0ec91bca3eb00c400e845307dd47ce0e780dca3e300cc1f851ef829a04728f6c20d0471430604a90c0a3d701b402880848ebb124c34640bf8eba02fa8f4c16106a1479e07f849101b946f607f876f8926037239bc737013d)) (q (ReplayFast.packedGroup 6 0x4e7e08b8152a73b06a49774ff5838a05223d6c0ed010909e6047864f040e09e412382ed9fea1e7a13cc2ed04f21eb47fac7e30cd90bb61768ff50cd94e6e95986f0a733126c1e68470a72f21743e045e38d861f043e487391112178c375539580e2095401580dca72720cc0cf53918ce64e3e371871ca7171b44375520188be4804231536d8b9e17c29b2c6990d364db2956c6e507061c82936c69b0dd947e60e8930c8d471a8c26e85f6a1c317542fd43df87be0f9401a50c3803a47e2825c53f25a93f5636390e09f0f3c94816841f205d3c8680e90310c9e40ea51ec241207128d6810809893bf151437b49a187c6117a4bbd26d00f525c637c89a092cf1b04298857b2531026604c898890471b642e890c28f9f1b8c3e740998132208c505496186de4d1a483c0970126160c2b546df8dbe1bd2411cf210d531b7437a42918a921bda04cc96126ca3c84489809903de1aa49b488bd052207ec51e42918d82033404880950056024c2bb817f06221bf47f58f871f8e0a4438287db06c20ca41298fe68d53244c04c81ef117a28144ef81fb0cba15f436086fd10ce21fc36a92ad145516ce354882309cd02660f788bd12261b0437e857b120e02644bb8967111e4da488c897102fe46844b54099a6ca3c8404c891286f316a439140998daa15ec36086fd012e0244043809501264dbc43c8867109621fc3778527146a0c442bd8275268e3fac7ea8f9320960de41bb8099266e11ec24285b2920f244c790857b0a5a4e2c41184d503321bf404880290036241c092813b09d21a643778f6f052e21fa483c52d0af61b0437e890712c14e36333836f0e3d241e85b887f120e219a9c5c6c10dfa221c43c90b712ed4dc62bf9370a70b21fc3e1918c9e433c849c25389824a4e1e18f87c911121bba9c2d02112254e0e333871ea70315dc4f5537f8122006c04a802b04760aea9bec091012a0ae4159866526b14dee29d84faa6eb17cc9b0c8570f8d40861b38091012a0bfc9b04fff86120c7a790cf2113113fd6421918e9e5b44348c44f21a6ea23a40158287003608d479080cd0056094c14380951fea3cb47ff826520053cb6066933c9e4303340158253050e02540b98f2d1e4209b48104f2d819a025499e825f04ba3cb2870d0e123114de643f93778f8646229bac27514094dce2e785f2a6e3025c049859f0ad54dbe32e8a04a6d3025c049858126d14db6274831f26d71f244125369899215b29b3c01b005608d29b2c0cb0052054a9b1d27f05754d8633182b88faf218c3eb535f9036215c2f8535d90c6194a941c48325054d6e15d9359803600ac11d52a9a552194a39fc73f0dd9252e37e8866920f241c32e894aa68f1bf49a353558daa4d529abc7d30f993fbe3e48feea6ab0cb4377873f8e7e22224bbc65d12ed469601c8079234a21c29a9c9f10a5a277a39ec73d09d14b06960878aa6a34b642734fef91121bb27d7cfaf1fde066c7cd534f85ba085412a534da2a64d2e8a88140a6930b5c9a142978d8e1f0c433829706454d1e32e8275111e45fc1af421b8436087435f5345811a0b048c75343841a09529a0c483076a10148ef846ca67f01a41018726a67b03ec1d48304a677121c1da861108094ce63088402a66f04248b45335811e1214426533384de40e2998c2cf039245e2997c1d7031d4cb607d932b83a20372994c0fb264f074c06e5325893e104a991cf9d00823ec2990d0bd0dd94c7e2e785f6a63b1b048c890b69f473e8c1fe531b81fa03bc7bc53198c9e1ee298bc2d907194c5616c8304a62746ec25553118b8212e290dc04924354c3e327866ea61b025416f80dc8ecb10d4271876500f14c2e08181091ec91d963b28128a613198c05453078b7606dc0ff530582324492981c72b0e8945a60339168a35f06fc0c091af02854c0602f8034a5ff122c30483fea5fb07540898152a5cf125c97352fb83ae0b7c1c652f98a92434297bc5cd0be54bd625e851f09d14bce2c284faa5e31b8437a52ef821a063a976c6b90bf54bae26484faa5d314f496a52e7878a103a972c6610d214b8e3308712a5c31b241f9c36b0cc61c4a1f4c3e900420fca96fd11325bb1acc2fe52db86121f2418e52d9904621e296bc5730b614b562c084c909f94b4e32d929aa5a3132428052cf8a621bba966c3e30a054b2e07d85c903a6436a964c6b90bfa17ec02f83c107d51ebe42e87aea58f1f54886918ca587148c96184e8a58b0f3c27d510387c6440a961c823110e1bba960c82109d14afe43f86eea57b17642eb8034a52f15ec94b52bb8992159a8ecc2f923b14a462ba9290a57319ec33c81f4a56f19ec06e52b58da61bbc959d199072507d60fa81e501b94ac609a84fca55f04940d052ad8a461bba955c52325314aa6431881aa54f45fc3c052a58e0a1a5437752a3a3221baa950c2ff0d194a7e1858364a53b083c13f529b811e023432a5299a3221bba94bc08b0112067a94ad1a1106e22043775293892612dc06e46558b9e1952948c4bf0ab94a3e034880522ee452c8bc800d048d4a3604880ef01b94a2e00e8234a5130ef422390eaa50f01648b0528586ba0e02927c0fd249d4a0e1da842b25030ffc8f0807aa17312740e690b90ac607d42d4476f83a603f43b7488380ce145444190e9029149fe365823aa4fb00fc073826f086e01ea93dc03f083e) (ReplayFast.packedGroup 6 0x292479e4ef79de63bf4039806d1dee05c477c4efb884650a277bc6311de63bf477d806d083a3bda77dc06d02e23c0277bc1711ded3bce77d84371de63ed4a1b80731f793ed6318807328353ece149809e9df73bcc3188efd00e641940b88fb29deb19848704ef38856107c3188efd00e6506c0b88fb48c633bf4318841701aa030c01380191dea0fac27b8ef3084a10ac7e0853f09713bce0368417004e00641f584f701aa030c0378ef327f23c0428a8efb097214f451b864511dd3bd603994131dea3edc039806d1f8a3be277acef5286f05c477e543584ea42caa09cefd082e504ca0e541981a2008c8924ef59dea105c77e93b18b8e4ec277ac06d28323bd479f842b20fd3bd6a0c806d1dfa10940b58ef4a83301cc837806d00e65062a19c6d30ddd50be3769133063d50b60738263058621348b48743000a01daa0ec41727613ee621384331e8d3bf6039806d283a3ee477c8efd084e3c027dcd41d1f7210ac2148fc29f7301cc7dc843f1f795076039941d02d2507aa0ec16900e601b479e8f41084e3d1277fc07300da508c87a8eff08423d6a83ed07d211a10fc847507d886a10dc8504f439e763b4421a8ec69e77107c215842921293bfe039806d21ea3d7a318cf43283a10a42128eff1e7618c40b4907ca103081c44a46319dfe18c479d8f43283a10a42e081692101508e214842b084a42b2a0eceff1e763d0c039941d284610ec0b4906ea84701cc0b49070a83b3bfc31885c128391e561648794a4c3097c930541d80e605a48394f439e763bfc7a1816900e601b479e8f4108423cfa7a1ceff0c6217047a154119eaa106c7a653eba30a091a835cfef1ffd419e01380190d9a1b2c1f74f4380da05a47a14f3b8c623bfc03690671e7616f40b88f429e773bfc318906720d64fac0b8853f083201b479d841728454fae77f906700da5072835d067285e3bfa833c6311dfe419c20f8431079e01cc83585bd285941ae03981712821419e3188eff082e01cc83585bd02e214fca1193eb20cd50b60b89072a0d7105c29f942302e241aaa11c02700320faa524cf45083a3cea318d4230c6229241fb8a26a84750cc77f9423285a01cc0b8941aa8673bfca11942f80e601b40b88f3ca84701cc0369423285e3d42a11d42d082e03540618073285e42342189422a85b18c49e98a4b285a3bfaa18c69b063d50be31893d3285e292aa16d42d285f14a4513542d882e035406184b9004e00641f584f700e601b47a88fbb9f7610ec21e90a09f77426c21f909c9dff01cc0368eff1df23eec7db8fc5887a3ef27ddc6311dfe01b40398ef91f763ef421f8fb90b7a4f4c525863914934f045244eff882e03540618eff084a10ac2148fc31f823f142de84b8a827009c00c853f07d5082e10582090e71502e39c887c9dff01b477f806f1de63bd431881771dfa10842868efb0b82289a318c41701aa030c03685ab281618c4a0984b91df5504e2d59412a85709044805429883a3d22a13c5cf0cb617caa12c5d50bf93cd679a8f2aa827105c06a80c30c6212e4a0593d300da5094a098f58a84b01b4a05941d82e23cfaa0bc2cf23a53eb612f89008c6318c47d6940b082e03540618073283a505c21f8171284712e484d5417a7a6504ca0b541d885210ac3188fad2816105c06a80c302e212e48564631a816105c06a80c30c6210ac25c8fc09f571f0c1914631a7a601cc0388fab1f7a099c31893c111fd18c631c89008c5b18c4359862c9f5b502c20b80d50186507425c8faca83b05aca05841701aa030ca0e93d32825507ea0f843f284310a483a541fa0e210ac841541d897241f2a0dd41b086e107c83a541ba0ca10ac8365411a0de107c833540ba82201cca05806d28333cf421e807320e95046a05941102ee10f421d80732141505e0398171214150563b58140a5c71b2c9715411a7a65044a09c5310a4a28daa08d40b00da01cca07c1771ea1502e212842300da502c7a2540d804e006433083eca81701b42118425084205dc7af53c18dc64f02a04c4c90b0205c4280540781aa009c2385405876a11a299bc1bf266d500e43f94018f860c729ffc22b23114e169c286f0a7fb4fac79e53fb80e601b479e84231e894fe6039806d1e02108c77c53f78af216c2940c015000e4a029fac6610bf54fce01f807927e30f649f7c7f50e894fb625e912e916f272409288b6a7af4f5c47553eb884a10c483253e98dc20d5437a53e784764f963328712a7c746cc3a1824310994f8625e84e6a45b0c24916527b875e49ea9efd20706394f7612e825f1e654f6e9b0831ca7b345c417953d7943a09044b153d58fea0f5a9e9d3c527a31b7488953cf946225a412088eea79b092c8aa81489e6b097479a53c3a67e4f0c4264f1584ca3c529e5c5a90e414f262c18712a78f098c12f9004a78b1b740bb86f4a7870dcc19553c180e601c43398630a77f01cc03893bd8baa18ba415c6d7105644ba9ddc07100de0e0c1a353b181aa030c25c53638e164d8a394c729048d44ae0df81c1225547ee07281c30336155404e91fb27614ee61d7841b07f9482e9058816a76f11ec23483d70fee203a9dac49f081d4ece1df8476a76304140cd8182a75f1b9438f45638ac644929d6c21704a54eae2aa8184a75307241698380a74f06fc0848148a74b0f3435f53a38aca43e29d0c2c90495))) (q (q (ReplayFast.packedGroup 6 0x4d8aa32c11f063d518e1748396a35346a437754618a4e366232ac65b0ca9517e0f080dca8bb1be42e886d110ea5132a2cc49b05c25162a2dc3cd077e17ea10ec21d041e17f2988c66726215166142803308ed515e2918dc0a8ab0f3c2fd41d583aa044c0c854538dde507e43f87c3103e507aa28d36b09d1513ea0186f0a89b21fc376543190ce1e2c43f910d28621bb2a25c7c1063934b629385311a593eee7d5887e90db3eec436544980be08ea8ccc39723321bb2a21c4bd2885511e24d868ca58712f496148238df20c244114219a53e08648c45445824a4bd2a21c12525871b4c9614825904a1f247ff5441a56642daa1fc6c10d8a30faa1ec1cd01b924b6158892ca21f443c191543b824a13b49b5832293930ac44e4543985c21a2aa1bc44b0c5950a636e87209a83043409d452b8a5614b428f8d40a84707340ff541f89d25076353831ea32346443784c078dfa1be4603541b8a5a147c62453b786b63ada9b1c527253145660e09158a6631c1c9b1528587624eda51ec63b1479487e03493309107071c441510985964a1286bc2cf21ad043e24f810ea13f03ec90f507d8da644227d9c4a3213d3bf60828efc8087010c7d94eed80d23bb277dc42b1df53cee79d907ca757070c9d5530981e64c2299cc48b26715066072809ca60f074c983532d85b24cb28d7c109235d4976072925c84ef0b2c13b488d89062232445c2cd111521ee01c887aa6f716149bd4a8188f62a027dac1d91f694c7e32d931ea5eb15e497a524f83a6493a157c0f3055d21c607088708ac707642b149718dfa25c23d6c04d0f59504e8be847109920efc280540f8c221ca2a06c08b011a4a7a14ec29d12654fee25082e101b94fe624e9288a76304d4280529b8a761722488c8810dd91ebe1068252853b19844fa86630cb202240468911045a280c14e87af25354e861c193aea6230dbc9d752818c6e08a432f92f6a4a30b5c12c4fa3805e007411d48019002000c0078fa2a43f0ea40ff5213841a095a8fdc31d0d4e139a8f3c6bd069947061d784008e534a0439451bf840e4e828bac05b027543d62ba90f4a213148c25e851aa1eb15f455e50a58b0a13f284fc4251f6d3eee7dd90f490db3eec7ad886d1ebd2ace6118d31024a2aca7ddd4231f7542661e98b3c94cb00e453245638236158a84bc203059e0912076c0ed23cd419e26485689e1b039424087369e17177401a4a81876211a253cc2152211299607091be94c7298c5328a7904562a02532c22704522a42531ca6314e208b45324eef8cc60c121f9c58707e5289e106825a942b0b5c12a437d8dfa0df22ccc599142a149c50645998a5a148c51342b19dde1664158806f1e1610a42158fe49e1701bc0368f0b084e3c32832c74300ed41662ba84bf09cd228e2ba84bf11453f8e39d86f08c4316f43104fb58aca06427aec2350c013c4636686c90a993bfe19292fa8b331664777c1771f69228e40f84e68c6323ac451812511b116661588eff0c623c442e085ab05623bbc0818599056210ac21490ae8b33071c244851514921dd442285989e23105c06a80c309723bfc1584eef85623bfc3188eef0562109c286811f283a17142e081fb03e226d44618f11146e14bc50684fd0d6a3d747f0c39306de1c827aec7e911021bb4368939114613c46286811f1276049450684fd0d6a444a777c2b11dfe0ac4318841701aa030c25c810301a2030c0368023003216ac2e08f5d038e122428a8a490eea07c442288c30b2e153c0c88f11033645847774fbd8d6a1af41a84fb59f7a01b47da93fb1e7d3ef6158842b084a105c06a80c300e6507c8e0907e9f6b105c06a80c3238201b4318811f1e1f01bc0bd4a49838e14540a142b19e1e0ac40398a49082e03540619075087a47048374f0f8c6201bc524806d023e05ea524c2b10c6201cc52481771e1e416421f905a9e1f05dc787863105623ed4073811f082e0354061807300e2018c7dd8fe11fc610fc8209099058645d43a193111f7a42927f1c0e701aa030c039807100c640fc84b82c322ea1d0c9888fbd213d3f8601380191f8b3d4c2374fbd838e4cd27dac07300de3f8421f8fe29e1f0ac4039841720fa4ec47db4a499f6a3c3c5244fb5882e01cc7da93b1281a3ede7db8431086e42727dbd08b087a423a7dac41700e6503483e4a4980e6047c20b80d50186009c00c81771f7641f425c925107d60fb42e284fd0d7217f41548a489e330714a0b4f0f882e01cc8338ed51e1310dc7634ef980e60064012927f1ce9292600c9212856301cc03686311e7a29241584eed811a081c39542b180e601b4a07806d00e6105c01380190562135427183eb1e8d0ac60368073023e03440118ef91f6a3bb41588f0f034e0642158c06d00e6047c77c8fb51dda030c00c916100da01cc0378f09020606fc0a1876d229a3ed477681990252011c78c80c3056201b40398dff22e53ed6036807300de3c2408194191e1e06fc90f8efc9df3147496a8a0c949301b40398ef91e9e29244368f509ea74b541f54efd8082066c0944ef3809247ea524cef31df214fc20b802700320fac5244ef99de601b4039806f1e1217042e38f530a123d4277bc6b90a013bce03680731e7a503c292852927a6292a524c07300da29247a38f4f085e3d52524cefb1e9a10647ad46319de618c4039806d1dee) (ReplayFast.packedGroup 6 0x15a2916c371245956b6132826f1e4956ae2c38712ab53028415c55a7899e11c2ad2c019004e01b403983f108bd17de36a85f68ca3173c32855a389661182ad0c5751afd55ceab9888eab3f151c23155918d865642acec3d31a55566e2a493d0a5734ae438e54eb897e53aaa72c4bf29c956662c484fcab2f15e46b253638d824d8aa9cc5271889547e2968d68a7bf547c2f94f0b8bb63c2a2f1c6d50bc54b161e7953897af149c2968bd68bef08b432f86c327be12ec11686d506120c743e387c910ae22242fb92c50ddd564611683092b214dce32d9372a52b149c94a4c8f8da61b546474bf18cbe196c5f854c781d612aa98fc67327221a2c9238688a17b42f437845e38d860c2439c85b30bc621f418e85ed0dd52de6319864116f14afe36a92be89c3121c23444dfa98e137c270931ea6e71bac85ed0bd26e5565633d81f301b9564e1e98d22a7bf0c249ef55918db6481ca5e550584565412ac7c30910d71b6c435558d8b9e194a871c6f921c5562e11693dba7b64dcaac4c6fb0df2374a9aec81b0b9e4d72ac3c2410c29561624c85a8ab07126cac0c3cb08ed0ade03982b6a96f15149e854b5a96a52daabfc3c7082951ce3619472aafb17ec02f8234aaf7152c9e852958da64a52abcc0d9097155de06d82e106f155d68a687feaae744642ac55718df61be46bf556f87be17ea89cc05f22720faaab6c3570de955ae017803309a555a62bc8c28aacf126423855658cf212bc344556385ca094aa4ad4951b114aae36992aaaac3163439054e38cc25092a6ad4d529c5557e1e7955d8cc2180aaadc3cf1de9556663f94c98cba2e6aa5dd1050ddd4a966b4865d178d4a66a5d8c349b9b007c01983ea9b871bec37c8dcc9147228c6e1526da54a1f2418e86a10d364a626e1cd7f0cba2f2a6d5cd870cba2f32699cd330c7218ec59f4da1a4da0c724e2c2b1138934ce699864516c1354637d86f91b4134be18486d5065534b617583908a5734bc2958d2d2ab134be69794c91aa134be6cb8dab0a5234ba6a8cd510a42370aaaccd9d0a4a34daaabc527183955562938c40aaa745f4aa8c499093653125fbc6d50da62fda8c8c6c12321553e2b98c2caa9b128486a41bb812602440dd554b859e4982891c6c72245552637d86f91bb5326e37d86f919354a9644492a4aa8f15cc63b554581b616a2aa1c3bf08e155066ca865d17a954fe2c481350a86140aa9ec51d0a05519625d86a728c9488e3309222aa77089c18e5539897613eaa9bc62f0c56127c8755535823e4e1aa32d4650a0154ce1098234aa63089ca5e552f8daa51faa96c8672a571f9c1cb5529879a17eaa93c293064554962bd8ac4aa470efc23a5521a17e21fc3529400aa3f1a6c9ed4fbb9f761bc2a8ec5731afd546e1b7873aaa330d648685517823e4d862a292d4a5ef4d8497b4d3f8a4e14c469f52db8cbe4b6aa8ac5731af5544e116822b15f1544616b868aaa1f36042b98d88a5b708b496d550d845a08ac57e550baa16373c2bb8ae4aa1715cc2bd8adea76316249d855098d824a62a83ccfb0ae633e2a82c22d15ed4a8e36092a2a11710e421984272115540e41a86eeaa0342f437554ff84522c1a5decbbd0a522f72a7ec5291b79532e1138b76a63f532c98f54fb8a52310aa7cc54309f953de6c1857b158153d667d857b154553ce617857b150d53c62c084c900be016c2804f5d8cc23d7296dc6c725b553be3308688a9c7538c6b054ed8cb63592a75c4c117ad4a8633192a08e771cec37654e7a9ce369aa74c6891dde1a3a990c65b26424db2a73c5271b3553962608d9ca9c715cc6b154e18cbe219aa6fc4bd1b75526e296949aa9bb198c34454db8aea35ea871d0e326d9535e3e494d6a9b315d461652bf861221d495f54d78d360c72a23d44722f953562ba85791af1534e13982ba993f14b464f54d18d561ab431454cf8a3a4f42a66c3090db21ce2a30d4611b49532e9b08322a35746ac3484825904a4bd2a28d4511ffd4bc61ab92f0a993148c2978d38a6a31b149a85403a80642daa63c6ef10fe214c3e1931f09ca0c8aa62c6dd0e39530e36c86c30c66464aa41c6d129055306174868ea97f08b4a5ec30906394e9625e84e887970f2c9d254b3a96611c2a5ac65b29693d7601980211eb952ce06d80c9296552ee32e8b8ea97303fc18252dba5b61c12a5bcd8d0cbe2f4aa5ac65d179d50e635a856884ff09fc16a9438a9670c14a234f5d879a0efc7ae54b18a5a52be0929452a95b52a455c94ab8af6358aa54c5790afa2afa564c5271591529e2938d5ea94b0ba415a54a38a5a514aa50c6332715527e24785c8a93b196c67e5453a6ca514aa4dc5231add52662918c42a92f0ad415c805722c203cc34854958a3e35daa49c65b1b05524632d8ac0a91f44cc375548d88e2123c24d8688a917511c2385489a8b611c2a23c48f288d521e11592f695af148c56b5485891e11c2a41c6330dd95076372872089d7507427554818a5a360aa3fc6c725314b6696c84eca8fb0f14a3dc49708e151e632d8866a8ef12fc25e8db4a8eb148c56a54738df2173c32d9471a1c617caa01c309280551be322863916f951b62938db8909316c442486eaa58b1474962546b8d821b0c62b4dc18a6214a46e0544186e25102a34c2b113ad26a615889a893ab0ac44ea54678d821b1c4a653638da6)) (q (ReplayFast.packedGroup 6 0x54d496a45118fa60ee2105c20b1262591c4f680d501a2144430785a90e2a1cfc3cc86cf0dde221c425889f224216ba3ccc60f2c8e24c428880d101aa16a439f8798913f15ec45c47998e1a1ad406a80d1004e008c238818f0ad91cfe35583690b061c4c36786ef10fe1ad4a03856d02fa26143e9929f0cc6280413a890e8c1f591c4f689310a22082c35a860f0e7e501cad8473f8c1e1ad406880c3004600640c785690e1a1c442c091610d9e1b9439f88f5115a4e244b1473f8612500c9c3821f0c62089caec8915024a229a38bc17f2341183e307857313cd183e36795028a2327b41bfc52713c1082e49889ed2c8e082c4f086cf0dc61b9429386ef10fe207c3e185110b1e163436086b306fe25d4520899d2c861bf48c48a1d257e087c2bc93e10bd24d8c1e78a4f0cb21802287c1251ffd0dfe36785270dde21fc288858f0d820dfc2bc858d0a1e590c4ed437f8d9e1b9429386ef10fe1f0c28885150b1e163436086b306fe143cb21896313160c2437e918910ea4d8c10f85cd0cb217f450c450f85621f0c36786b50a1e273450886fd061646342a18875023e173427f83e3147d146e2c4813529f10dfe40f852725ea049428d837e8b27503444f437f8d5625b4456858306d21c4c4a9865906fd146e26a807300e2164c28d824102ee40fa28dc4d50a35164eb1d82410a3707bc318450f931e163c4c943b986160d821bfc6fd26c50df62a192d4841724c4b2386cf0dc61b94105896914620c2447793cf0c761cfc197420b8dca1b8c2c6893113da591c36086cf0a4e164c2c7859106fa25d4520830928664d5443f887d0f861f2c197820b097a590c50e420b871e143c1678827056201bc036851b04161ce41dc83ff100620143ef914b06fe091c8c495cb04be097448f82ff1e09143e167806f00da1bf46f7831d06fe097c10193eb0fb90df64f685932c8e149c49886c1071e1b3c037806d0a1e1bbc43e87cb104e146c1fb837d06120cbc9aa860f0482090c95f86fd1bde4e1c1bf803b0fba1d1c03e437d8d9e149c377887d104e146c43f87c30d820e3c47a87990d9e01bc308860f06fa1ce438b8e5a8f3301c40378e4b0e72181c7e8437d80de01b430787391ca237bc18e837d04be1e6484b48f58dca0c2c4a9450f93da163c37286e30b1a01cc038806f097a143c7e788f52c864f5a47ac07300de01c47e786e512da090447a56438d6a590ab24c3110655591e9e98a06ac8b107c84956438b02501c2b356418a8640d2885c589221558fe1f193f4ac7b15e4296950289db15f4276563b80e601c48178515206d58e637e830b0e7158de3e186fd06161ce4433857128c949ce01e933f24e51cf639e86eaac6b0c441b8832aac67198c17f868a9def3bdc30056318cc243861f190e09497166450f851f1495581e170958d84360a12a95c6252b8144260e091088ca3196c32854ab8cb656329b6c57d2955038e32d936c8087038c021530781de4c1a0c5c5830315549e3329606a5d71604975546b8d8e51aa148c6e106ae0a429f1c06927c516560338594912f0b4c44b473380ce1ccaa70c431007e01e214bc05122590a56a7086ff052a0a5ca9554e190ce1e2c3f3910d2a4e0e5a96cc6c329c10bf636292d885ef0bf417b80dcac5f176c875562d8dba1c741739428ac571b8c33f871eac534c7c3e75627824a4632b12c0fd2301588e29f90a4a5674acc37652b78cf24adab10c5a124c9587e16d9328ac3b0e1c1c280dcac3715ec2d841e58b92079486d56198126025c2b655cf9e763d2cae78f5eac2f19dc34756158d6a1adc08e554faa9e30bab09c5d707c217eab08d5dd0ad956f6ade860294cb0a34532560f8ef21d12451c87f11464a92b06cd1d0af2348ab05c4c9099a4492b04c3710f89581e2ec82310bf9087610e8284ac0b0a0c14280c701b60b8425c868eac071764af15601a0323d7c12f9044abff0aec15e82f905090a6613a8298abfb56846b454d9a9b230a2afdc13525a94e5e13a95cb272e194aafcc3e109961402afad5f5198557de32e8cc8abeb15cc66055f3a3120a2491955f18cba34026c4cd6b0af23622aeec0972bb957be2bc8cf4abdb03040668304ab5f030c06983048317062cad755eb85aa0a02af4cf5d08e155f606d957cabcf09d41af55e58cc23bd489c9424aaf30314abc515781ae455aaf1c6610bf955f60648304a8330114a0c42118d760844abe55e183ae449210cc27504314a2e017928aabbf017c2fd55dd877e00d223ac4750bae0efc30055db8206050aaecc2ff0579575e35c86008f8b1f1418e55d59e8241541319034a87f1b1ca1f55d3869205941a855d186a20d6a99bc515266d573e20e8f50a9cb160c268818b29ca5736ab3856ca9cb160cad8856908e2062c87254dfa9ca537c6d153c7807601e2797cf2f1e2e4f1c7fc55cb844e4622ae4d055201e0a2482655c7884610f479e55c5862e57128dcc059237156ee185945d8d825172797d5bb1e5d571618c8034ab87124c25c55bfab7e1a42ae0c2e504a956fe25c84950d1509e61688278a85b01a4a1655bd87d6175c2fe55bb84d2097479255b99e8a415c1319038ab6f18e458255b58d7a0d22ad9c52f19693cbe81193c71e5d20060358800a8bf07b4a2f55adab5a408c1338f2eab63160c2b34c5d86160c2462e4de196f609046f055af89a2) (q (ReplayFast.packedGroup 6 0x2e4e5868c4f04522e4aa65d51329962fa2b2ac22b14ed594e352831c80a31b2c028823b041e08dc38587070f5a433c15c56358ffa20b26ccc6cb0d9a2d2cb1a822b1b31594636586cd1b4a2d741158c3aac9f47c411d51e1a3c222b2a99c65f2a6559368f0807cac971c2435790f125fa39442b65649888a3b32b23c1c52bb5590e07494e0ac531b24b144ab78d921b3469b8c27024a2ada871c65b21c558d63668c28ac53312436486cd1b3a049456d561f8d921b3406e95b58b3228da8d3c053234d4b2e36586cd234d04f609e817a9b7b1c1c2578689093e1182517c7090e0e4b2a479d0290d11079628e87090d921c1cada8a2f11de2c2c5b888f3024a14bc2968a6f168207945b44a2f945e1b246bb41e583f212cc0f24a2f8a3a1c2436587070a5e14b43208dbd1a7628bc51692cb89664b2c8ea55b58d921b34ada8d9c960b2c140928a68ac1f12d434855e58cee5892adac6cb0d9a36643208b5a8c33012430c55b18e121abc0678d97ac3216a256ac6cd15aa310c0928d9691871b3450688c3024a24eaacfc6e706a10d96185827506c9561e36c9586a81f1984a77940f0d15558650892510d1552961b890b3072209cca5240a181420af2891c57d22450f26366836b079154d617193acaa6708b450047a582fe1e92a90c2e3066a4eb2a81c22b140153e633285fca0531284b0f4ffd8482592279acffd1e6a3c727fecffd04c6097c8044ffd9ffa09a481454a384d6097479542f1a31a09a4178549f83ce0e0c9d781f7256d50ae36685810e25503ea6292472235441e369858f220d501e29f850297571c3438882b897172eac5c5822b15dd4fc602e84faa7bf162428053d9812a0b84b1253d7859e09229e7c6b52b694f0e245940ea71300fc1d893f1270f038403d535d85c20a129aac6d9048258d282bc49108254016802901320ae097481c5005a00a09ac1309022a00b40141328ff8a5af587439052bf81fa1722958c6c50afa219a94fd22f00420212939cb81162608b457e4c57844e08a462b4ba1a4e62fe41138ba0a4e708ac1148b88a4a70144a994a5794ae24841168950a31b00f48c6521d84de01fa8e1c03d00f1026e01c809aa36304240a151a18a9e0642178d17105e14636134807687470e8c343516d8a1a14ca895c445081944861da848307fd440e01c807898d71b543698c6aa1a7123caa15061803a41821b0c31106c1425e0ec818ea0cf02340458f84a0c300c41f64fdb85820bd23aac7fb0ea93f5e33285fa9e0b085416e82529cb737746d6852d1bc9394624b83c50829003e00780151129392e1df95669bdf019c034832e9483198c8d84a3f8afe167c2b44a1185ca09622cec59d293e159a500ca010d2e4f7a500d5210dd9279e092857d28a5278607393d900f527362c792d6937f0b9451349b78d8e4afa487c6730c5115062a08bd5121e244c578863b0c822f445e789b58cc258a2379c47b0955150657885412af62ed431e864317a257945e74541936a2bc42a091ff0de62f4435a86b30c6e440c5e749b5976a1514578863d23fe2f424d8c24f046926a608f90a4932712ccacf43cd8d7215a42b683cd2acd20fe2cb81830ef220fa4c7c3110af6067c1b8878122fe0d824c5c05f2bb925ee361935c92eb15547f3496d8c22182c83a495d839a024c07e916c92b307340c7495780ca470a46bc09501220acc46b47bf81d60bcc25588190f7d254e0c1960f00f1249e0e385092bb5247e24493b8922b11f428693b882571db48a6812a91eb025416e80dc915b120c1da83fc9143111491c489f886a494a3ccc1131f691d9601d876487370e6c389461b838e487230cc3af0836138c1eb420b8c36082c19745118a221f9a2dac58120cd164e12086188a3346349b592f48a2f198c87743f986de55821bfc0e700f50df612f92728417144c39c40d38af2528a031c6dd13da018c1bf80d28397147439f859881a7082c86980630d6a28dc28e873f1495018e10586b30d6a27b403180d327a6519c4a681cb0dca51a44bc8799143e15e49fb83f9108e219c3e1881f297a0df49f043f98dfa268a1bec3cf043e19642f7860114a5072e03193d3146d034e03180d30dba28da069c6dd00c61b9410586e314b60d6c4bc80d301a201cc038806f03963f6c8178329071a0fe20e5c07100de1454a158fcc80c7082c0318927039627b436786b30a2e26d437289571352500c10f86ef10fe207c1849403270e047c28c837d136114662bc93e1079e25ec37e93630cb217bc30089be8a2f27b44db858f1369018e03186e512b9018e0e589ed1262018c2bc86cf0dde22243f7839305620dc4456898104161ad43cc40638d9e27b437788890fde0e5c443884b0b6e03ac0318393058a072423f887f0fa6164c158913087f301cc0378fd70a2a41820e5c6e50dc627b436786ef110e212c44f961b13c221f441387cb10fe1f0c15888f5125a25644e988a1061252f49c38517039614649fb83f88a3322243f78887109616d40758396839704fc1ba912b0395145e08184c50a310fe602382b100e601c4036806302521d8c3b4874900f20fe428b8f2709864cfa1fcc3fb07f24f0a121c2430c2923d64f686cf0dde221c42593f70d6a082c3cc89da915b0dc44c548a79e5e23aa44fc9ed04161b3c35a89a92c7a26c43ccc54321a61cfe2c492b08c1f) (ReplayFast.packedGroup 6 0xd3472c90d902da05e47738e451dc614240a24e039d2e0be4017825505fe0c043c78b7d0d561ac43318ee92186380c0a681790699380e17f82f90cc60c0400e878f16fa3ba470150c38d920d6c758860d1d0d3ba634480311dad3a5e17c866305fe0c043c78b7d0d1200c474b8ed7893e105274bc78f0d963e8c76b8e9702f239b276bc2f905fe0c043c78b7d0cc63a5c00e80850d9611540bc816302de54747578ebb1c9e3ac42f685151b893a5e17c82ff060200743c78b7d1c07021436586cd218611626facdc90c822db25bec01d010a1b2c7d18023005200bc35686ab0d9a1a1422691f5096612bc22b862901ba09540de814b16fa3b347298ec71ce63b2c7468de90a1a09845b64b7d8d561ab431486cb1f4604045be8e7f1c8e39ec73a8de90a1a35ca5bec6ad0d5618a40258b7d2cb23ba472c8ed51d2a0c940338141075e080c30890e713f61cc25bec5ed16fa37a66f4860b0c1a3b5a6f4ce970c123a3a5bec6cb0d921b345be8e5b04c23a4a3c7c2f90f1e380c342802300521aac3b7871c8f1f1b3436590c309460bfcb3f814d1bda019c19286cb1f4637c40808023005200bc33182871bfa012c70586890bda40a470481c702821db43a8878f24ee37a41508df5011a0814395822f075e09846ff952b1be559fe364835b1bf159ee0b88df8acf3148c629551d804600a435886af21b607740ec811ca597073c0e6811ca53f466c2554a2f83fe151c517525f8d561ac4706c14f06a121c65828b3e80a30c0420b967b00a221c47068ee11d923b3c215965f1c05383617f967b00a221c470684170d5a1aac358870b0cc61a14314925f1d9a3b1c213842b1d9637f40bc87ad02c639841a6525f882e59e2730d34f26920aea706c6c906b659647588eaf1d6a10ac8648df890e3014420b86ad0d561b2417c82ff1c1a1a14438835b1d5e4b2c865801f2a393836028967b082e1b2c36683e91d9121c694f8051082e21c42068dfc90e30c94b428e0d05f223a443b849100a2105c180925f03ae59fc438968122be3982b42c6850d561c7a706c051082e1b2c36683e91d9901460288435086e3b8c0bb80511c0310dc75e4051acf6105c35686ab0d621c2c17f86631c023b8470596590d0a01443d6929f0c520aec76a934f08363b8c0bc81630699380636482ff083a38041ad8eb1253e37e2700c433083a59ec20b86ad0d561ac438586631c023b3c6ff8ed10d0a05e402887ad02c618a41a6934f05753806b3d841705f24a7c7018685092238048758033050a5a0a700ce0d0d961b2415082ab1bea37c42f6947d1c02193c5bf86451bcd59663649658ad0700cc0109330ad030364913567f8d961b341f48e5290e310fc20b86c90d9a0a1c438967f2cfa3b2c0f4854c90e31db43a88870acff1b2c36683e91c414a7eb3d8417060202140108053253e48bc764529f882e59ec1808085004259fc219929f1db605e475a567fa45e3b82b3dd67b085e10b42188ee31c1605e475e567d80b24b2ab3dc4170d961b341f48ecd087a10e46fe8ecb02f23abab3cc6cb0d9a0fa2b3bc2cd261d59d600983fcace73c5c809903904be3d1278bd67304ce098478b56739ff209b479256718b8a2262adcd5ad2b713fde10882369e6b03ccae14a6d8af215ec5364f238232063a6decf351b7a3cd4135826d04c23c8a6decff71b79599e21284191e99597e0298084a13710bc84d5503803600acb2f48e991d2599c45089fc91d3540c31d88e8aa5b19842ea86730dc654b431448a18baa19cc9c886e3114218a2b37c6c12189243e35c86b5121d4e0625e852309d1448e0929122a22f42dc88b90b2a6f74e0445e52ed87c64bb49bd566d8b0a14ec966566b8df61bf44cb566993e215cc4f55667aa0627dc32088e8a493024404a9248accb14ec852565f846a538a450cef50cc222843445657805a43aaae8c2cb0e6554b6067802d0ce61a2425990eaaa3b094c31555138d6e1aec3144fb788563edaa81d3d314153fde133826f04da3fda2acc4c10ab154062bd86fd2a59500607091a49e2b0dac15c4f138cc21a2a6e3c0cd019602641c64dbd9e2a3c4a6d0c02d00360fb218dc03300620c6a6cec5891b330da49714d11aa02038a56ac70314571904a8148c78af615e456648c3aa3a361a078c2bb01e24582187c30f02420c7a0f2c3831469072e106952a828b072c0f281451d79072e46386c90d5e230c0e58a36828b05141d482e9118e079436486cd2a2628ac6ce8d991a0a0e5c3f387e90f8622046d04a2b918e544c0a283a905d2079436586c909c628ac2968dc71a222dc411583970fce214ca0086a50be928ae463814501f605ccb2f96570a3a2b5451581e11b7a5742a89c6c90d9a544c61c56638aca4352b30c0e901ce3a9ab2ed17105e905160b9965d2cae07943648e0b1cb23aac01d810301ce0512b2fc8c72c513b16384870b213e03ec0dd95d0828b01e43a1876b2c8e05147628325073e0d6aae8c6ab0d621b2499683a923ae5742b2ec8c70d921b34b2e42098406082418e565d882e14aab14c6c90d9a14aa557d3d50e8924fe6d8822b16c9231e49f851d03e2230cb14965d0a5e049455788c7145d59763668d5eacb71b547f794bcacb30d6c75e493f8a3a07c446186c90d9a30e4624893f0a5e28bc60e565783ca057475e525981d24962a89d41b1885))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac5178e1f02ee05a47088e29028a1e3c0f886c906b60c940ae859d1c2a457c70b4a2f90e203a40288e228b3b025499781cd284616740c8487180a2198c3858181043e0aec089830105f20bfc1438871012a05ac0b4815514b20744517819903e221ec7138e290f1e2df4b0f4a2f8d9a04ec00c8a2e94b31aac358834b1e0a393c70f8ead1d0e0384194954a945f074498681ff09625004713487180a21aac17f828710e23904708868510f60664927871c90e30144331870b0302087c15d809502260c0417f828714b228bc4384cd984da097c74a4a2f85fe1b241ad8685012a1ab4355870b05f2198c0bb815d145e21dc3148e6119b23b8472c8ee31daa14340a24cd98d961b3425984af2b4a3b12517c1d1232e497a438c6cd1c3e3af443d826d0332066c31888711cbe07345174a59812a389c43d81990336398c99781cd0322508c75a859d8e121aac35886c90d5e0d6c0bb815d06a216748eb44aba2ba1d0c8d9418180a22964074818119b21b2c9ac82f91c4a38b471094e10e9a2064255847908fe11f47158ef9265138b60c08fa319b1389652c828701d2469252cc05114b1388e14391a494b3060466c829f2d0639747138a59290a389252cc6851c5e0a7c3568e2d1c361b2c9ac86ab05f2193c73988771c4618a4304934914b23b84257814a9ce71aac0e8871e9cbb0a1ca004cd983020a1c70c80e100a246924a9c47f0b5a0df20c0c2ab19b2254c0c08417086259f4739418192a6336486182ab054239a4046830105f2198c73b8199034e06bc72e8e350076041403984a301220194344849f205201e494691f3265a39f43a181bd1c8e39c423f876b0eee21340c08377028139de4a9807319b2430c15582a11cd20234048806502261b3417c8ab71c6a00ec73c801f00b239cc73b849f205254ac9468e7d1cce01e40de847f0592450a73bce691d0251f42408e770762205273cc30122c1254e66c84a321860aac03a81130d9a0c0473a84251dbe39fc4a9845d1cf221c471a8ab780aa04ea438c6cb0d9a2adc559864110e139e61558e750602430c66c8edf12a639cc1d7803f084a11f41508e69012201940cc81a7035e397471a810500f245643a28e711dda0744733867923ad254e21282ab01221b2c36680591cf239dc1f89287004e06640d381af2052397471a8e7d020a00ec2aa81c312a53b7e66c84a329b939e602c86cb0d9a3ba240ac6f30c9e2054406846a99b3430c15582a11cd20be473c86851dbe014474082cd19b239d424591b699b30aac1508e6901221c243578cd8a1870aac1508e6901221c24357830105f202bc05880e91cf21a140288e81218646dc66cc073092221dca3e876f265a073473b85671cfa39c466c8e5ca36f39cc3428e811cfe39d41d792ff0c12473440250c381221b2c366805922c20fa41f884af004e517a7d1c29f2d061b2c366805f07e13ba61df83f09dcf18347334ee18d961b246f48d5b168a19046a94edf80a21a1436586ad0d561b3417c83e9088a18a474b8255289239fc7408e751cce0b4413393c29d2f1b2c366801f23e1391616882670ead052e365870b0602198c8ec91dd01224d6a089c11302d2044c0a582ff06021b2c7d18e6d007a3914011802923b211e4096816b03fe3adc72ac5ab09620df475a4e4581b2044c085810d1cbe1b2c7d18e6d0296008c014802f05f24cb41f7ce4f0d561ac41a58ead04a63a1c12f820321ad044e35886af2596044c0af86cb1f46052c0898023005247647228e7b08f200c400e8e551cf238d401d8e9708f21b2c36486cd07de39cc2188ee129c139560a58113004600a48ec8e451cf611e436486cd007a395476f805100f23b863a68819236e153276fc14b007a11e474bc4171d274c4c03c4e55829604040898023005247647228e7b0602198c72a8e930e861dac74b8ecf1492547476f4e97893e1a22749c14b00a2470a73dc0e902ee3ad2722c6c90d9a12bc258854c8227044c0a580750d963e8c08082ff1cf600f47018325029a05ec72b80b90282439c3a4805100fa09b477140b9864a02e405681c524c23b0c19a8e929c071b249db41138296008c014830105f20bfc0898b7d01ba1ac435792ca96fb1b2436684af096214aa089c51d0d963e8c01180290e120a1c5be85ab0b924ca424e849908f2044c0ae8ddf1c6a390401e837c9bbf00ec0a2837d1d9e143472a437d81d2496a089c51d00ea1b2c7d18101005e05ec0a6811304a6397c75a8e6d1d623acc743808b01d210ec1da837c96fb1b24366852b082e1b2c7d186b10d5e2df408e815d1cda24fc71d4b7da84606640d3887b1c22386449fc1450f1f1b24366878f127e147c2938c3e927f1e3c36496792ca11e3e36586c90f1e59442918ddf04562dea3c7c6cb0d921b3428f8527127d052e180801d0f1e021417f86cb1f46008c01486ad0d561b2436682f90cc62df43448e030cea03740a58e971dc218bc7228449089e0d6c7368eaf1d6e3a1c2f6826116be2e042918b6a9dc31a240a58675005e1aac35891951dc205cc1a54ee1804600a49964e97837a181420b81011dc2596472c832502821dd44038e450c4a3b5423e840307fe14341d78ee308aa3b32722c6ab0d621abcacf834d03ae05b408e4e038cc60bfc17c83010f1e2df43448023005200bc35586b104aa380cb2c814d06a2) (ReplayFast.packedGroup 6 0x53c7b18f7f064a095430281bd028e1dd487388070e9229e4775842b00fa00242004edb81ae09547bf952b1eea094c1928605037a3dec213814f1ec614340a3877521ce201c3a484012382100c0048f7308fa01f47bc90c91dd53b662458481090e3dd47bc8f771dab112c86f4ed18a2a100a762cf05011a3daa761c32504a5225644a884d000e4192756c07311d2037498682bf05c60b647b58f691eda081c75682470f3e1f8c91e864f28fa3dda75fc2d108f219c275ac0fb1ed93ace28681771ef5103e20b8437081e0ef47b94ead91d218343058f75239e3e0274ec60505ba3dac16b8f6d05ca3e0403382bf239a4d1274dc7e30ce1092e0e2806706523a048bc9183230a00441254e81801600349e64cd985c633647b44e7d857e0b5c16c8f691ee2081c1948e7b849645549d34279890e09e273ccf6306823dc273bce7701ea3baa73bc6251eea3dfc06f803d085609b403d874b01f61ef47b68e7385820a2417942f185820a248e382f09ccb145471740eb838e3d8c0ad80eb1dd533b63fe8e27217633b47ba8605080610ac7bf4e63882e037c7bc80f91dd6397690e8f7e9cb30e747b74e579ede458c7b34015802600540a19155048d3956401880521ce452c0a18011048d391603680f701b9390e04682cb22f1390605880bb08fa11ec23f84811eea3ddc7be8f81012e394481481151ed938f61338f7e9c7702c405d931b01f611f423d847f09023db47ba8f771efa3e0408a8e509c73453c03f4e37a2924c02719cf6f0f1f0ce47b146318c1a3dfa075cb7d00d63db40758269007a01ec3a1915d0f1e3da4161820314b209147c083250942126c7be8f77266a071c0e186311ec51e3e5be8f6d01d609a401e807b0e961ef43a187fd0f1e18147198f810942126c7be8f77115a14542838f6302be3dea719cf6d04d203ac163934f05e60a247b5478fa3923ddc24d878f1f0138c607a931b1dd62df4134803d1c5938be0a98f629c5b03a403d4b7d884a10845be8eea9c570a248d14e2980fa099c1368f690f5e3d9a713c3351edd389686f8f749c47457c7b24e178892597a70ac08d2101380e97d8f649bbf09947bf4cd994b21d725becf7b14f305e47b74a5981d60b441318425278528be0e98f7c92ef436449fc8e91efd09f69d18f7680d30b0c0348895228a0804103828704fa3daa3dbc60b0cee39123abc1c903823df42b28f648cef000c0068976822b18140e9849d00e618947b48f7f0586099447486770ede03747bc80f51dd610f43ab81151eed1d5e047847b0ead04567bf8f7901ea3bac21e86251ed2099430281d31c221c6c7b881151ec61edc1948f7327ae453c93e411584ca181408a832527ae45743a1921c90b701fc77547b7877a559a08ac153273e045430e4791a3a63d8a3c7c6471efd1df60ae8f6e8ed34d3c7b546478c8e09bc3aeceeb0eb305cc7b746478c12108c23e864707fe45dc3ac4647884611f43238759902e531a323c3af1ee6005400482c701d61d6417982870c12108c3a3918510b601ec12386471dd63da42f0805323da3d9c1448a791ed51d6630482c708fa1edc40586708c634bf47b243ef8c220ebc2458404854313f439f92ee8303037495b875d24c9052e074920b0de501460288181054205a40bb815d1bd638146f681450a1a14246ff8e0900e6052a150c0511bf2060617f8181054205d470142a185fe1b240c0835b02b6393c0b38e3b00da051428685091d623aec0a5c1d3029506060b9818102ea3ada0c0c1671c7601b40a2815b0d561ac4727834b0a1a14240e88eb11d76052e24e814a82270ebc97f40b9893e54ac31280330829014617f86c907de0d6c1928051054202440c081130e121aac3588301050e05a40bb815d0eb216ac0f481f10ed218c41a891d708f212c42e4849d1bbe395c05c8ec31db6040c0748e9d011a5742318c6ab0d9a0cd466c86312c424cb23b4ce391c621da44ac8e328ed30814192915f0eda1dcc8b3914b04ee1df23acc3ef0d920bfc0ae817702d20d6c19280510542060418082870eb2390c71c8e310f1e08143b48199034e38cc8af91af0ee60d748a5877d9c7a0cd48a38e368ed3427ca1181bd03a238cc0a38e3d0eda459c13b475987de1b2417f815d02ee0d6c19280510542060401e806506020a1c49f8e9d1cae02341028103017205043b691670e561d6484f942303a2399413b8ec28eb30eb436586cd01460fc476583af07623b44a3e8ed88b3b1da43c843ef8d9a044c0288871054202440c0830105f20bfc1438e9b040a38ec1f78199034e07c40f08e5f127e041475b815f0b3a3ab413b877d249516767278e5f1d361aac358838d064a0d348af807123ae1dcc95b847924ca210c75f84992cee3aca1f7c0510122060401e830105f20bfc1f7815f23e6073c75b84791caa07fa1f7c6cd0226014443882a11d3602440c0807506020be417f817b0b3a171c0ff942303a2397c1f7801f22c1167671d8e4f00ea05ec102808d00ca0a1c75a8e7b0b3a07fca1181bd03a6074472f8ebb1d5a11fc165875904ed167603285bf1d7611fc51787430b3928be75d81c7020602343b5884d2bb6292416582c9059a58ec7588ead1d7e127c9964871835e2ada2cec6cb0d9a470ca70841707d23aba028c181007a087c089870b06020bfc33182bb00a221c407480790e86)) (q (ReplayFast.packedGroup 6 0x1d64775814302320c943be8f6300ce00bc8ca8f0504a63dfc7b68f6b05c629e41378f71038a04549a283710f7a3f6a0a1c75d028611e408c8325005200bc0a7861d018e3dfc13782671eda475c7b4461d84a638f47b44143828602c423c80312185050e01181431c823de20a1c03108f2040405d877d1ec61d0c3b5814321d604642258f7b1efe14247be85951eda09bc71d874b0f7a1d0c8ae80b108f209e408c80230052053c06e861d1ed2189417188f51f023dc47b58a6706e2045230ec2790c0a04643be8f630046053c19487951ee24c347b545958efa3d8c0118029029e165213cc03104f210522cad24701fe3dc48eb83291ed109f601f814b04f909e63be8f63051e040423c849d092e12447be8f771ef2071c047840122d212447bc84010efa3d8c0338479093a3df40e3828f092e3ddc047884d0e8600c428484111ef6111c2278f7329c23baa08cc119093a3df43be8f6308f2071c2488f790802040414784971eee023c3994119806243ac20b811921ce1d243ac8eeb0b2a3db453c8e5c823711147bf91531ee504663be8f630fba3dc443980bb037e16547b28f6d0eb2046408d8eeb04f23da4131828f0062384420a86050c3a09247c08e9b0f3d09e6171827890e71df47b1810102811f763be8f63020207140a0477b8c4a1a3a2cac77d1ec604042ca82db05ae0b6416a8f811ed23dc47b58f7f0c1646fc8a5877324f11dc68aa91be8b2b008c014814f23b509e60148023029e03743be8f63005e38440e381bf1efa3d9485c81190596095208ac08d0efa3d8c1478101005e053c0e281151eda09e47b482d706f61ccc4398f810c4a09521bdc2d705a700bc76142798efa3d8c0e2808d00ce0a3c19482d308f2127424f80bf1efa3e043ef93a8822b1df47b181c500ce0a3c01881151ed20ca413c8479093a127c9a28f7d0b2a3e0208ac1151eca046c08c877d1ec60714033802f1c220b2c1bd80db08f2127424f825b268a3df47c083250b2b1f849d4437b9c2204547b2811902360b2c8a342d38efa3d8c0e2828f00620ca413cc2790fba0e0213cd185242246fa08ac77d1ec60714080837b030a153c16981010efa3d8c0e2837b030a0a3c046854f0ef61dc47b483290b2a3df40338031082a181413c81151f011dee24e84971efa15547bb4771851e1df47b181c500ce1dc49a2884300621dec7c091470c0a43e47bb864f0cd945268c1877f864a095a3b8c03108f21dc43bdc62508291dc67c0848705a50dee3be8f63038a0234033828f0ef61dc43a380bf04ee3da43bf837a9cc749f47bf477f85ca3e042408f7908f200c47bf90c721d63bac20b921c86f711e401880230052053c06e84150c4a3e042408e6321d509de3bf87e10f561dec8c28207065209dc12282eb06f5451e0188414a1af09bc7bf47b78f6e3dfa861c07f082e43aa756c14f1d5a3dfa840cf770c0a3942832cb7d27863baa7d1cee11efd3be6133807e9ddb0614241854f1dd311dc7bb4ee1829e09941338f6d1c8a3baa3b4d31b01b9189e0118029029e037c20080dd092a3de230fc2851ed50d163058f7e85a743e47bb42cb8c3e189c35f428f9dc20afc01782531dc20b2c7c082d3051d0d061a2814885973b8415f8101005e0b2c24a849f0942126c7bc8f751efa3ddc774825b064a2df41a08f630a2a186c1a2d0e911590d060178ee1057e3ba412d8e11022e0d141a08f712c0e1da2774c67d059539de4418f6285973b8415f8023005200bc0a780dd050a3dac1658f7104aa39dc72b4ee19ed20b247b582bf1db700bc1424ebf838e38be3be8f628fc7182c1688267048e1e7c3f18ebe8ebf193c7b544ab805e053c71784810802181401980671db612ac7b482151ed60234166918f108619b4327947b1eed12ae76d8401040200ac0a782d10ebe02340478f6b1eee0b5410784971ece3914775825f0956091a3afc2d100ce1204200875e9db700ac01281c7038a3df47b8849d265939ee16885150c2239ea439c4810916121c7bc8f751eee025c43b476985963daa004c1c500ce10040048ee10e861d1c3fe876b0282002c0098edb1f0202e47ba847d10e6390c30287689dc3100403c8edf887a3dfa004c1c500ce10040018009000a00f40a08f670eea45ac9a488070c0a21cc7ba86251f023b6e24082d322f10dfe131837e9c470b6c8c04e138f3e4574403874307fe002403e4e0f811a0a248a24897a29646fa200c0e90eb9053e3ae8f7f029e3da413381cf039a07447b18f651ee20ca420090d70ee6439c003914b0e92225c30293d68f6f099c16887b696571d0c03f4b258e1a1a4253cc0e70eb9299e16382f4912f01dc03e80e9086e10ac7bc8f7321963dd2200c1cf039a388c7b1414f839e053a147ce271ee1053e7b181d11ee2074c7be81cd1eca100406b828f04aa094c0a78605064a3e048af87731086225a147c1d11ee207347b2840101b2035c06880cb1c1e384c10682151ece3dac1ae81e928be079c5958a67164a15ec0d187890f0e1c143f6828f15de518c1594a2f842a0a12200c7591efe3bac0de80d71c22074c136826f1efa3d9c7b78f6d0f5e0ce419a8333064a0cec7b18f71039a4cf47b2930b053e457c7b5876d0ee60d743bc87e1275606149d48f770a9e560c7c0414faa563dd476d80d704a6053c7b184010a2a28ba200c0d704a6) (ReplayFast.packedGroup 6 0x189c25081191eca00c4456837a851f092c7c0861d1ed209dc7be802300521d648148eeb04c63db2125c595029209dc7be802302323d941f78f6d23ee3de4313877d1ec618747b482d3051e01a47ba861104963dc4014875926520e845be8eeb093255f499c825f1eee20147b38843053e1d7c3364595829209dc7be802302323d941f78f6d23ee3de40348f750c3a3da4169828f0eb241921f7c0691eea18747b482771efa052401180290eb21dbc7758a591ef10526313861d1ed201a47ba877d1ec60a3c31281490eb63e04308824b1ee20b6416f8f6d1ed6377c66c87951ef21e7c403933b07de3ddc2378f728293036c313861d1ed209dc7be80691eea1df47b18101015a100453c8f791eda165416d82d502923e047b587730c22225a3adc6270c3a3da43be8f63051e040417382e11ee23dac0e2832923c51896313861d1ed209dc7be81191eca1df47b1828f020215947bb808f0c4a1d6c7c082e71ee207148e8475b8c4a04647b282771efa15947bb854f0c4e18747b480691eea1df47b1828f0c22092c9a08f710c9e0b7c7b5462581b6189c13b8f7d0efa3d8c08080ad080229e47bc8f6d0b2a0b6c16a81491f023dac3b6880d0c49189e0348f750efa3d8c310ceb31edd0dee1bd8f768c3b187431082d71eda29e43be8f6305c63dc40e28e9c8c4b04647b280691eea153c2b2888d1eed188630e82dd1ed6023414782d71eda29e43be8f6300ce0b8c7b881c50ec220441728f8101b609dc7be81191eca01a47ba86210a1a3dec2df861f21aa3ddc2a7888c8c43187416b8f6d14f21df47b182e31ee2071416e8f6b011a0a3c080802f229118763ae877d1ec609dc7be82d3051e0404017861d0eb607147b8802f0c49187e24c96628c3b09dc7be81191eca00c40478f770c3712641bdc56508ed0b4e0118029029e037c20080dd09263de213bc02f04ee3da416982e31d8609dc7b482d305c61df47b181c700d23dd428a828f02020dec8c18405811a050a1bdc02f08090b4e13b8f69005e0b4c1bd8a791eda0b5c202c769073b181412a437b9ee201a47ba81010efa3d8c169861b22d609dc7b481c70a2a019c14791831c863dac16e839c85a709dc7b4837b1eda29e4192877d1ec6071c01782571d3a094a13bc2d31eda01a47ba84051f02184430e877d1ec6071c28a828f029e09dc0558e8104960c943f0427785a63db40348f75080a3e04308861d0efa3d8c0a782770ed20c94439461d80d23dd43be8f6302020b5416c8f6b1ee20ca43b8861a880b0b4c7b6877d1ec6071c0348f750a2a0a3c08082db0c4e45a41cec02f011a187a169c77d1ec6071c0348f750a2a0a3c0808a79073a3e048b4802f05a50e7653c877d1ec6071c0348f750a2a0a3c007c6111bbe003a169c08d26ba3daa13bc77d1ec60a3c0e380691eea14540809168801f4a3c0078404823309dc1ce8f8102323da43be8f63037e022c0348f75051e04040118029029e0b6c31382d301ba03fc7bc847d266e1ccc7be83290b371c6c7b842d3873a3e043be8f63037e022c0348f7500ce0a3c23c849b094212543b08f771efa3de4403859a84ef0e747c0877d1ec606fc04580691eea019c1478f6d14f20b4c3b0880704ee126c25084951eee3df47bc859b876a14545be83fc84ef3db453c877d1ec606fc147808b00ce0b4c3b0884502323da413b83291ee20e747c0871b1efa01a47ba877d1ec614540df80310b36153c2aa8ee885a71df47b181191ed209dc1948f71073a3e040348f75091209e213bc2771ed909e638d8f7c84ef09dc53c827900d23dd40118029029e0b4a13bca79073a3e0408c8f690efa3d8c0df80691eea0a3c080803101b60b9c1708f711ed60ca41ae82771dda09e21cec1191ed21df47b181bf00d23dd4147861109161dfc3108f6d14f21d641ce8eeb065218747b846218efe036c0348f7502323da4308877d1ec606fc080814f05aa0b647b58f71040e39f41ae83291cf61434445839d1efa3dec3cb84010ef23de431081848eff01a47ba81191ed218443be8f63029e1dfc3ee8a790ed23db4439c3290fc339647b847dd8efa3d8c08c8f6900d23dd424581bf051e022c033918f10861844338439d80d20e747ba477f80d23dd424581191ed218443be8f63037e022c1478101064a1ccc3b4c0691eea1df47b18101004600a40a780df080203747bc8493091e3df44418f76823300bc08c876914f228547b6476982321da4017877f04f11da60348f75004600a40a7848b08fa3e047bc82e52c490466017811905c618967138252873b122c13cc77d1ec6022c0df8101051e1cca08ccf7102fa01a47ba877d004600a40a7811905ca09e4169c47908fa1da213cc77d00d205f408c82e50c4e3d8c0df808b00ce0a3c8c787e105a644240a1d1971ed50466b0a95130c521ae408e411589223de2034c7591dd609e43028119064a1df47b1828f0062008c01481151ed20ca47b88f6f00d202b40e381bf1efa3d9424e839f25f64cb47b58f6d040e098c123915d0e86430a034c1151ed21df47b1811906523dc414782790c0a050c3ac8eeb0c3a0c940a78f6f00d20e747b64069851e29e40a182790c0a1d6477582631c2a3dac3be8f6302320ca47b8832500d21894045838f1c05189653c806905ea00349f587ba8c3b0b6416f8f6d1ed629e41318e14822b))) (q (q (ReplayFast.packedGroup 6 0x1d64775826314f201940138f810c22122c4fd8894804f03ac7bc801500f63da416187591dd6098c53c814f1efe183421589fb0e5e224c7bb8f7d004e3dac71c8794804f4f64013956681d7005403d8f6905861d64775826314f2109423e86310e5103360e28e2e80f703ac1728015298203ac00a87591dd6033486b82bf05ca3e0416e8f6b05c63dc403d841714f21d6477581191656202c3374119857e0b947c082dd1ed60b8c7b8807b0eb23bac53c848b090e12347ba8f771efa11147bf8f7324fa1d0c3a587bd05ea0e3c2e0924f033209ec30f8f6480f71d647758a79082e0234032864f1eee434c7b9803f00f61d0c7b7815d1ec60714426848b28fa3dd2066c0eb05ba3dac1728f81002a29e43ac8eeb1efe09bc0668f670f7239cc32787bb1eee1d1c869927d1ee5033600a80eb1efe1d64775826f05ba3dac15f807114f201a410680cd13163dcc21b927d0e9604643de82f304ea2c9a08cc7591dd609bc8698f73086e2d1a066c20d002a1d64775826f01d60b747b582e51f02036c066807100d23ddc327814924fa3dcc02f8035077a3dd42158b4681d701c40a780eb1ef245bc7bb814702323dd20a3c0eb1ef201c40a78491028d04660758f7900e2053c08c8f7d0926051e49f80dc823303ac7bc80711efe00543ac8eeb029e23a406e84951f0218241638ebf0e5d03ae038801505d21d64775814f1efe23a4137843d01ba051c16a8f750c8e3e0407584a10936096c7be8f77064a0b4c7198515068222b400288070e9a04620a3cf7f002a128c17481470ef63dd20a3c6050eb23bac21e801514f2191c7c0849b1eee4724403874d243900567b680151efd04662128e2c822b10c40a540158eb23bac034814f11d2005430283ff02323da413b9349075a3d9c01e81151eea18242158f8100f6126c25087431eee3df43fe88ad1ede14543c78e64822b0b5c3ac8eeb028e045208cc01511d2053c305860d1f023dd416d82b6802b1d64775811900e23da413388ff0232005403980710c5a1c6c9c840158eb23bac0388f6904ce01bc00a8f71059e01d208cc8e90eb23bac034814f1c220464103826704da3da47b38f6f23ae44fc106833b0672458c23c8333002a38dc7b9828324f63dd2141c49d0e49081e08c8f8111d21d64775814f05060b447b4862d040e477406e8f6b051e0b6404687951ee246148ae874300fe1d647758437087e3dcc7bd93f91db2487c7be42d1850604647c088e90eb23bac0a791d708163dd4a89842b05a23de424784931eee3df41da824b100e1d3419f913f1ece00f403e433f8eb23bac1da824b100e1d3421588e90dce0cfc03e42d18eb23bac21588e900d2384420082d11ece44fc10686e71c6e3dcc1bd803f100e1d34716440b85ae23a4034814f10ee125c2058f791eee103401b90e5049e12aa206c7591dd60b5c474814f10ee3de421e814a850723a43ac8eeb029e0a0c7b4827705ae4d247b383ad05a23dd443b81471ef1100e10b825485a31d64775842b007a11e4034814f250601ec7bb874309321ff47be84031da238cc732428382323e0447487591dd6053c168820723ba03747b5828f0f2a45743a182831eea122c1f742838eb23bac207875910b5081e3ac8eeb0fc6081c7b5828304063d9a1f7c42b0e510eb63ac8eeb0efa005208cc8e90eb23bac0a7811905b63de406e8401087a127c24d8f751eee4724403874d07de0ffc941803d1ece4d241d68f6887ff1d64775826704da3da49a48f6687df053c47481191ef21d64775849b1eee127c7ba91c9100e1d342508f7d087a10041d68f690c4601e419fc7591dd601a47088005007e00f47b98f67227e083471b8325067e39da1d6c7591df23baa1bdc47d0832480a075c2e91f0212847be806b080211e410682151ece3dac16080eb1c1d0b567b68a79093e125c7c08f7704aa083410a8f671ed609ac98c42d3838e072473c4147a6923d9c01e8147092e3ddc7bf843d04da052a0a3c147029e4e5214fc49d082a0a7c7bd843b080200cc1d683c51eee11ec9a795c11ed620547c0429f893a4fe476f8f73082a394401f802d1eee3dfc13b8f6d04de052a13bc14f23ae051e92880ff1ef200267b7832506720cd47b180091ee102be1318a790e8e01fa03acf63038a1e4200ac8e914f23db42008f79029e01d414788771eea3d8c3108f6311d229e47b684011ef2053c03a828f10ee3dd421580b1015a02bc0a38f7d237a124c0388f691dc2183400a8e5507fd051e7b188e914f23db42008f79029e01d414788771eea10ac05880ad028e09dc76880710c1a3da20a3c42b1006201c873874d028e292419280051c510a3e7758a791eda02c416d82d705aa3e047b48f6b0c16099c3ca828f1eea10ac709428f9dd61df47b18a791eda0b5c7b482d91ee20ca413382db1f02182c16a8f6b0f2a45743a1879b21ce10047bc80ad0282001403e8417086e10347b94277829e037c2008f7911d229e47b68e231f0221dc06e8f75091e092c1da8f76849710ac97f4149829e01c447a8f6b0e86202c47480dd05ca3e042439676823303fc7114069806201a47ba81191eca052423c848909060dec7be4149804600a40a782771efa05241258f810942037498d828f029209dc7be82d300d23dd43ac8b7d1dd60a7c403874d00fd0a7e0348f7516fa092c7c082771efa) (ReplayFast.packedGroup 6 0x4bea002c0031ed210143be8f63001e037c3ac8eeb00ca4594002803d0e663d9c192800c800700247b7839f0eb23bac0a780071ece080c00780df018e002403a80030e8645741228325004e3db41788f6b048e1df47b180af25f64f8c0df8f64800f01d400780df004e3db4075838f2cba000e03a800f01be1d64775807700fe000c00340eb804e3db403a80090efa3d8c00787591dd602bc00381c71efa4c6c03f874322ba03ac7ba8a590e363e02075c00f0efa3d8c98d81c71efa06fc7b280750192030c06087591dd601a4075811904fa3dca08cc05f077a00d410082470c0a4852075c00f0efa3d8c98d81c71efa1d647758431087603ac7b9407f801e1df47b1931b038e3df406f87591dd6538403f8f7316fa10ec7ba80eba7f23dea003c0271eda01d43be8f63001e037c06487591dd60194426917922ca50b43a19185000e01fc123841707ee18142098f74815f1df47b1800f01be1d64775808d011602cc7b58f651dfe1e7203ac00f0192031c0608fa28013003c0048eb480173d9c1368f7e801300243ac8eeb001609a413180af1ece08347b4400b801e037c3ac8eeb0efa3d8c7b881c50016505c7b4400b80121d64775800b007a3d9c006c20d001e031c129400b8efa3d8c7b881c50eb23bac032800f01be45940048f710efa3d8c00780c7011a000c0068f6b00163d9c10780af00ea1d0c8ae80cd0f5e3da2066c329048902be00780c70eb23bac13182531ed101d600780df0eb201dc775400b80121df47b18f710eb23bac134800b1ed20ca446e400b9d8a00263be8f631ee2071400780df01861d647758069064a01d47b480af011a023c0058f6b1eee08540668f7313163d9c0048f7901fe03aa004c069011a3dac10a808f1eee003c061898b1ece002c192877d1ec6071406f87591dd60024075c0eb1ed904562df861e81d705048a8918c819b02bc0058003064a1df47b181c5001e037c3ac8eeb019a3db407f8f7908624d2c03c40cd815e002c3be8f63038a0c943be8f63282a1d6477587431cc502be3be8f63038a003c06f87591dd601944268743019a00240578f6d1cc63dca066d31b001d02be3be8f63038a1d64775800f01be030c06080691c2200247b68f6f06660cec03d8f67007a09a476f895680f7083471b40098eb2002477540758efa3d8c7b881c5001e037c3ac8eeb1c7a505a013c0fb001d0056293852d1a09003e0078f75004e005424e8ebf1ef900560078f750eb23bac00a807b1ed2098c01380751ec607147b8814f00e64c347b582c314f202bc3a1874b22ba1ef43ca82f31c5618141438f672276105203ac0751ef2003c7ba801500f63da416187591dd6098c034814f02a60c94057874322ba091412480070c0a394490a8f77022a3dca057c0751ef2003c7ba87591dd6005403d8f6904c629e4066807f1ee6105c913402780ea3de4013800f1eea005403d8f6905861d64775826314f202bc7b9803f0862255c33b808f210102be0758f6b012a009c0078f7500e6005403d8f6905861d64775826314f201940a783bd015e45e40478f77092e03741708f810232181433b811b882e437a08cc07b1ed20d144fd40af801e3dd405790eb015e003c7ba84971eee023c2088605023503ae03a8f79004e003c7ba801500f63da416187591dd6098c53c8065011a38549a291790c0a210c3a380cd1ee60ef405792e7276a3ddc9878f80815f1d64775801500f63da420b80ae819b00fc2188e2c80eb009c0078f7500e6005403d8f6905861d64775826314f201940a7849100ea3dfc47480dd05c23dac04680cd22f238543a3860524fa432c7b940cd80ea003c7ba80730922053c7bf88e901ba0b9c0668f7080eb03ac0078f75028e01d47bb8f81001e3dd4248814f00e603ac0a48119261a3dac327807b1ed2009c00a82c30eb23bac13182ed0f29052603a8f77011e046c0078f7501d6051e30290568237009c00a807b1ed20b0c3ac8eeb04c629e4032889482333dc40e48f7d0f9e48ea075cf81004e005403d8f6905861d647758417015e3dfc434860b0ce101d603d800f1eea00547c080751ee2009c7b487591dd629e407584170f6e1d5c87c40eb801e389203ac00f1eea124401387591dd6005403d8f6904c63ab2013c00f1eea01cc00a807b1ed20b0c3ac8eeb04c629e40a784790efa01d47b8930d1ed6009c7bc80eb02323e048658f73007e01dc3a18f7f22ba182c3ca4027804e3df400a807b1ed20b0c53c87591dd6098c3be80751ee2003c7ba8073090211ec7c08f77012e436208cc14f001e3dd403980eb1f02121c7bb8479002a01ec7b482c314f21d6477582630efa01d47b8930d1ed618143ca90df22ba1d0c08d40eb804e3df400a807b1ed20b0c53c87591dd6098c3be80751ee2003c7ba807312ed009e00a807b1ed20b0c53c87591dd6098c3be80751ee2003c7ba8073029e11fc24684851ef23e047bb82e722dd003e01380bb0efa003a013c07b1ed218c43ac8eeb002a098c1618a7907de3dfa007c01500f63da416187591dd6098c53c8f631ede009c302800f1f023dfc21583ef09123df4759859b04c60ca49eb879b22ba439c3a18ff5000a0dfa007c0270c0a1d64775801500f63da47b180eb1ef20b0c1318a79029e4f0c245800f0562385428a8f6b1efa124c98687ce804f005403d8f690586)) (q (ReplayFast.packedGroup 6 0x38e62c485029c6703d40ba965f0a0538c6330854525bd38be2a180bc97bb176410685fc97b30c2c3e1918910ea087c2e595e297af2f5c5ee852317b138b602780849b5f2ba44f38dae9727532c5c94e2b8e0e1a22714c0932879389e20e909a9c4b425485084192159103620681250641388e044808f1f11027e23d84a92336027a70ac66323a9384e3f184fe87b7138c02483da9c231afc26884cf0069383e55c8ac7157643d43bf4e038a4614b45b44ddf8082495a6dcd3531415277e39084790b911b861ab86e113bd36de02b823a99db126c2384cd9812a4fea5f8c08b21d92df6284872896cf075c79140018586039c00089e090571734115882a95d74de43754a7795d629dc3198a7295d718dc3208aea92db421c4b69038968f1c7c8148720965714344564b278912107c5934b1b96362c8c2968b16964f490c01f964c956b1edc8ef88ac91271994449952707bd2a3e35b86bb0c5529e65f88bef0cba379a534c22b27fe18dc97b4a6786d62b1a52cc21f231120ae31b85f48a2305f428845258a4a13042c7882a86570cac1c94a4182fe21a2512c86926ae4d52511c6c321c528561b8874110d1262e360943092f71c84425858d2c3525de07a91ea923f247c61286451621255e368863b0dd924fe55a863b14d114462888392923f18ecadb48f58f220ff2479c0910565224e44985fa912f08ac9bb48958062008409d488b8032008c036888a91274af41198602911b1ba41ad488b827605ea441ccc30af62a72439cfdf1f9217b47ec486986e20d8242dc579151d177e79185df031d1dee185822b0ef52136185877a908b32f42968cc290871aec18c956e906b1c4438783cd0c01205667a8c0d13ce2a8a408d3990acd0c869b5832090171adc35886bd2b1920160ca856c8fc704bc09b803489571604255447981fa11e2066c2cf01991f8621196668533197414c47dd84d2528a3b9c02f0ee51d863b087ce8ebf035c3af47d78afa4aba3ddc57b033d1ee613193328f6f120ca02475788961d5a2cac5850b2909ee356827a8b7316e479a47af81c2440a3d1c2ff14811e7e06595b08f3b00e49c3479b8a0e247a3aec6630eb91e5e2c092ba8f2b0224833479181e64a1a14bc06d052d1e3e10796048eff1b1495545b38d8a16ca3bec6632bfd1dee32d93da8ef31b1c9364773803a53923b8c65d2b151da6363958e8ec34f0498f475f870a55da3aec3672bb11d6e2be94b08eb318fca37475789220eb23aac0ef250d1cce22292288e5f016c8964729837e46c204dc28b01351c96185940a8d3b01641df83ec8cef0b8494e4113883a044a338c6b523cd19be9fe906e84f71acc35d827a8cdb04e40988f0a8c9f0b8c12c42d3a7220b4c3e746478a864b32318c6630791164e31e85928c4f1b647fe46258606188e330960e8c4319cc9d0461d906a50ca2f9c5a524c91776231921508c1146e264851a8b37130489745938db60fdc2c945958a7a13f2276c57702fe55ca255d2eb21a64aea246c6cb27c9121e1b7941c88f312540044413a5325422208c63d04824102207d4f12419103609284ec88171af418b818f2c21101693a856a88031b0c3628d3087ff177414243fda6ba0aca1f7c8f30d210eb62e3889886970d2c1a682e308050b7616e8720865744a41954217842e57021cec6d506f71b048c9435f8a3e2f821a2c22b06710d0637e831110e90cfe02283d70eaa027219cc6c710361c1442b87c906710cee32f822d10a61f0c19cd6530be50cce0a6835085e7149ca1942f18d760c6418b83df27e90bb631986d122f50b761d590290e3d06560c7819503b2159a168c2d116a50b561e390ea85a70b8c3d142d1a1322d2a165c57d28750b1e902872081631ffc3a283fd016201e2160c26d0bda01f49f783da856f04143b2429f83a207fc063838c851f030406581fe85071e2c34e85f084fb194c3eb835e801f0d9c007427b878e104213cc49b276509de29692a284b71bf4a84424983be1f3a123c22b061645ea122c65b1afd085632d897a840f1b1c862414f8cc60bfc348414b8d3a42fa0a0c6d30da2288c6db8a25028226d46da41418da605046208a2b0cb636e20a4c6990d2a15f49604147a0c6413c1ae8ff08287198c34841418da62d9a08cc09709324c9a003c0071f323e2c1448f9681d758840fc80dc80f701c403d40bd87c613fc35c93f4815f1994300407f8ece04a203ac51d0e7d01a63208b68804f162427e845127bd003e331942a801b1aec3598348801711fc0e4884c80130b9c9954007800e41241469008800f0a4c1459002800b0164aee40038006003c07d8f6d058a3dc41608f6b058e3e041618f69017a1df47b187591dd600147ba80070e8633b428a8278800f003c07d8f6d000a3dd400182c51ee20b0c7b48e311cad001600182c51ee20b047b582c71f020b0c7b48e272175000e00780c30006390498d40038012000c7b480051c4e1d64775914100150016002807f0e961ef43a187fd0012000c7b480271eda001c19e8343001a3dd40348f670286003c06f8e7280d3003c98d80c7018603040348e11041a01ec7b9839d06f50036007931b0efa3d8c0e38f7d037e3d943ac8eeb1c220a7c85c82ca800f003c002877d1ec606fc7b2800900063da40138f6d01be031c3ac8eeb00d2053c0038f6b05e2395a003d32f03e6) (q (ReplayFast.packedGroup 6 0x1be60c8d1d024a2ab2036ca3f03d20a82031c6fd1961008e07f91d68033008c00c83590046006419589ed00c60ac437b91350a9624b44e489cb130214640f788b6804b1a5434f873c803323944e28295003200942c088970ae201bc01183530b0601b44bc894d143e23440388a3680db276c49894af1171009614a806f00c6006406a807300da150c01280d081ab008c00c829503de162a037c019052a01bc5034071897a0494a28406f80464eec031857113da01c4036896900de1bbc443884b0b6256e42c683a10e4101be039806d0a3a166471d802589f2117a00cc07100da006401282ad00de08ecb39406f80de0f8c338955c81a3008c06a80d125aa0e7c9e542ad80de150c366802300e601c403684610ce20e8a037c29501a201c444688970e4a0e9c037826f04ce0ab484f8177204d0ab6038806d1e2e56b474382ac80df008c037839f06a611da037c671004601c40378e5707420d1c23bc295111a225c4f680630e421634453857b104a28dc4b48848874f008c038806d003200941b383a5074e11da412c8bf143e25e44a68125104922fe2bd86d31091229e4688e65117d222e12e8df28e4b1c940bb888a855b008c93482ad25c608da445c07100da19c4b394725852a225c44680d100de01b4338888b1e36427c3924897949656d21d1c3a31b7922360f780228ce30064012867104691c964718f328ce3008c1b38019004a49fc9f34477846a3cba123c58125a1034e2a78476818719941e44023912e19c49e080d30046030c1ab85430e4a091c5278a5b111a28c2123c02301860d5c9e0867101a6150c3929467048e25345298a37143e268c2e684bd0dae1bf49ff830b240d091e01180c306ae4f0433880d30a861c9431d8247128a28b450c8999097a0c2ca2e8a50848f24c4368802301860d5c9e0867101a6150c392863b048d1c96a33890111b223ec47f88eb11de237ca4186d10b9a12f437e8724912f2394338802301860d5c49b890d112e008c0618357146e225c3388a2d126e1b4444b88a7127524de44b93c11461225e33893c10046030c1ab8897149e296c446c6411119225e338802301860d5c44b890d8c7618dc5294897912e27b401280190046030c338823b06ae01c4036890d129a149cb0048e380e201b4471490d8dae030c0118897135627b4338835700e201b44538a5313320bcc293888915d61fbc1cb88e384d2097479448a78186008c1ab8a07048f091c4c248979cba034a446c6712782008c0618357149e252452d86d30dda21fc44b899c8ce3034c338829500c5211e1b582b48ce319c447247dd8df24312338c0c30ce2008c1ab8a068ce34f04061807100de1f741b78351060e1aec423888d043e0c743e4888912ae19c44ce488d80e201b46de94f92b5d19c637e80d30ce24f0401180c306ae519c50e8a310da6148c25e86ef17b221fa423c0d3018601c403787dd06de0d4418386712782252449b893b0c7612f4a2e8c348fbb24c40698671278201c403688470fba27e44ab887f0f8646244c2484793564f0406983910fd222044ab8a1d1caa50cc51840d38046030c1ab82b128d2238c49680d3056208ac4e88227121a199410f89ab00e201bc03687dd29f2509435d86b313a60d4431d86d12a35034e01180c3125a0d5ca3482b111c6034c4e9895710fe1f0c8c4898081a70ac437393bf13a227543208ad528e5030e06982b101864f4c4eb47c58a4e1872338c07300da150c4d04511815a01e2069c02300e601b41ad854b224e1184259806281872234011c0231356034c19580c3126e27b450682f311121fbc2cc807100da0e5c03182e90a22258ca01821f114d030e4e280d10186150c71d813503fd0cae4e282958a8e398a069c6a9140d008e3548023129a034c4f684d5138a151c14a40d380de01c4069834706de14b401189ab256a24ea069c0d3004624ea069c4bd0af214b4a19887f103e13a49f08049110e212c2d5802301a2030c0378e650b6e034cb218745229a07fc0cc925d024e040c0828f83034e3f1a011c9c50d5226ac037806d0046047c72c89ed00c605ec28e88470b1a0cac28889690dde22243f78fe08a2301c4037806d068e0d341b7830707261f149cd87e9043e3c5c440943311dd0cae4d586a9138a008c72c89ed00de01b408f817b0a3a211c2c680d1018607fc0388a370b1e290c2c1832b068e19c41b785690a22268a195c9ab0d5227140118e5900da01bc08f89ed02f614744238a3701a6163403189790db60c24390836f06563eb43e2484780e201bc03693f7108e213c3e187ef07260e5c1b782e9068e39944bc94bd043e3cbc4804e6592d258f272cc11f0a8e38ea438c0e72351034e039806f00da3c1c28a8f3c804713544e286a91cca008c06989ed052b01bc72c402393561aa44e28e650d8a135420b806f00da008c51b817b111621c40cc81f113da292c2bc8f411d723e6c14a887a9ccb147473294530af2151c4f64e65946e151c4f685191345398e4e28e5d80e601b4ad14e5983e2222a72bc07100da3cba72ac07300da14742968461096627b2720c585253538f62c285c89bcb09a479449698da61b544b44d5bac3a0b7231ac635170a37943218d5a970b18f431b8d568c6b2d245c0863517091f863f08f5b2c8a427258fc6d10daa2c7a71dc06d1e1d1f867d987e11ea9) (ReplayFast.packedGroup 6 0xe8e3838690867b2c0c3208c1485a3139434440238ce6008c547833d0f9d008e1f682d10dce4e445a082510cde008a127c9c90745008e3738b41049e094436688e900460b5431486b90bb61f8c28087cf071611c42d49061116e2012337c0c9092653a2011c8e90e1a2864344957900450fb6168853f05a20fb433986e7177e09443148bbd09960ef497943ed8b0a1ae42ed8b4707da4bca168c67305a10e8e446950885a30e8c37386e90cde15349c88b410f9e0cd44ef864507d20b44834463f8c8a18fc5a94b418c5a18ac24e962e967f0ad46db82b88cdf1b9c37488e927222efc1f482510f9e077c19e83350d321a3c715962113be391416a8efb0cdd14be5a08523167d0e8e29783a2977b48bc5de90ea977f18b4547862b0d5a176c16a922f01b62ef606494e8977301448ab488d911a34925a3d3f109f92d16a5a8866964b03ec25b8b25257d14be322863f0a5e2d7a1d1c3a31a492c16397850095cf19d4204862c881f13242074ae189220b5242dc57d10b52ace0ef80dc94b74ab425093a085fb15cc17e4a538dfa4b62528c1f9001101ce2bf8072949f15f4a21467f8afa15d456e467d8cfe19f406e485d87062172207c6cd081d292e2938b6a94871be46704321897a049419084e8946328c46d64a37918e15f45704a3198aa1d6c5734a2d93962ab250fc21f29a528763e58d2e94331c3434542ad93be52dc1564a0d8b520b1a503d3a10cf64ab4331902113f318741f749ed8d9a442a4efc9df1a550bf629382fc93bf349444689de935312ec4d449df9a4a30645158b3c93b705fc94a49d78c76354a4ead3930ab9274e13a94aa8bef173c2fb49d1879e047ca9e485d8dca0d4c16e485190a22174a554937926e1c72036c585099201b24e5c5771a412726556857b1a4521ee0cd887a938b0e8449649b58706371c46f49ab8b461c824d1c7212a9a1c7a4d0c3cf1c7126761e78999a8ca26da4c2c573220d26065de8527177125e6aab8c2092d342f461a4963858e074439049619a9a149c69e41fd83fa22fa4aec663219a053a4a6c6d306f5006600c8cd89293006471449458032356a49dc0191c2124de00c89de92630064709472f80321cba496c019168d1f8e00c87e29127006444948438032210a336c0190cd9102e00c840a88f3006423c42dd80320b721f7c01907dd0bc600c82f08233006408c490d80323c2a075c01901d5001600c80049203006471b4009803200220c0c019030123fe00c92bc91f70064a4f48ef80324b5a475c0191369239600c940e91c70064af242f780320bda46fc0192c39236600c962491a300644ae48bf80324ada45cc019205122de00c945e914f0064ae24897803256521efc01907bd223e00c91f890d700648ee482580324ca23dac01926191dbe00c932c8e7b00648ec472580324a320fac01903e91a6600c92928c3b00643b7459980324362272c019248d0bee00c82fa88bf006486d40dd8032037201ac0190069100600c90b4874f198c3b042fd8b1e1872156cd1d1a3e117c17e8d25055a15c42bf8699111a1394658840100c60e9c031851f097a2c1496042ad88be32c417e84e51a4a166439286991a3e223428f84bd0802018c3c59351221a0ab416846999a7212f46a7865b0d31166636e85f30d92167c390939109f2075c0c784d10bbd13e62cf8a3f2b4e15aa272c45f05fa32c420084f91a6207bc2c192e1176e197c0318ce909ca583438287b51a6a2cfc11482eb053113e60f782fd08be160c658840109ca16642728d230b064b8427c8bb50af2018c3c5910d183252fc9788c688d47147c9a84699ab26018ca6793508b334b840318cef1a962efc2bc8d550cba1c143da8b4305d61cf414c44e580321b742cf937125710bf668e888f10d616642728cb1080214ac34c94b5112e20941c187cf0d4608ec17e8bc48d47018c3c588810d45225ea5a852b0b3210040318d3b097a2acc96046998b323494695888d2042198c031878b0d3222041c187cf0d45223e0fd84e48d331a6431987611a4d21ae0f784e4904b34ac44680630f161a6441286331a5231a4693831112c21f3a351d4a11a4d139627285990d4621ac446c65b1a5121ae2728cb118320c2c031912315591a8e6ab8d3b15664b0a2ccc57d1559139665884e51a4a21acb0684010a561664351486b88be32c42728d250b06198c1b5871307d214ac2a685991d951396658845f0802167c9b893911a4a22341f9888f296a21ac6958d1f183234a469386d30c661392447c0190dca4ae2446c01926e2167c35592b890d721ac031888f22fe339c6948275216631a2435c063178a2f04a618b988d472ed417ec65f00c61e2c9a882fd10aa12f4351822d18391666295960d00c608ecac98c191a3e0c2c2cc9362904b018c5e18bb91732173c25e831110d51cf61138c228e4b15f42bc8ab08def09d413e46a986e20e4a34cc06318d64a8a338d3510d3254222f5c22b0b9a0c24a66944a8b3317bc2f5944e8a330a149ae82df0e3d13e632f865b17851396185932109ca50ba23bc3590d51117e2008d21196234746928d29167a196c2ba8063074f1e2c88682ac8747190459e432b8c8218cc5a242b180321b949d792470e390ab69ff8c18852b4b242b3423b9a6e56746ab40d584024c0a068c545222501ce00c859f26e2277c038c59f0e39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ea26fc91f16a62d5c58386d50ae21c0411685f709be2d2a19ed4b50a821ba40118b0b06b608dc3608cf1189e349c61a833d0df20bacb37836f0f9d349ea9882270f9239bc3824c4f96a6008c58586e906b633c411b8b0725b608b47374b0b9a4e33c43608b0b0c82290c3c5910d2a6207eca9c8c4e961b30f42918c44961707ec5858b3125b6292e5258b7696172c342938b0a9a4f33c4693931d16631bf437c8b309a4f1b543208a432a112d1e36a86412a121be45a34cf180462c543208c7a9743008c58a80230c822e843bc8bf899c755e446c4cb98dfa1be46714c958da61b5464a4c479b22311c63e47418e8232e2623cbd119fe202c6634b6d8d821bbc5b6887e8c7f311c31f863b167918fe623863f1a4d102e2bf840a9783371c15a47419ab22f043a08cf088171acc205474184ea42cc1b887409a67087caaf4c478c7e356a620cbad2b7d2ef667792d496cf2ed432e8d28894f167c5b38720894b14c485b88890fde221c42586d5072615ec1b98375235216dc25384a522892eb607982b896df3edc77d8f47085e3d3a584d5c71e7e10ac8374af5a0e210ac7a04a898aee31da49fc5310a5235ba48fc023162924362bb8d7a8d3323a437196210ce61f3c9c88387070a0bec34c868e8d3f1bbc43f881f0f861754a8486590bf650941e7821f23f518fe486863e8ce32c24a018b1689cf19c434f84e68ce319c49f08af50cba2dba486c8e911d52046a0192988c7f18fc156480b84ea445a297c8e9074d134e486862a82c3035caa2402382c2008c3308b69151103ae6e286e5135603aa25bc6fd0df22eb2205c6b90b3e2044038434986d61232199c6d30da2311a178ced7247e1c7216bd34f05ad08d6945913b046a134c10942b18dca0d4c1a442978baa4ef41de953682c3008c33082b10cf223a47018161052e0bc4634876f0d210bc636586e50bf223a417886bf0cc20ac433c8dc511d61c84199811703ba01ec5e18bbd2ba61772199d34306a10a5e701816100be008c33082b10cf223a43728dcd046a0a5c390838b117e094425b8898852f380c0b0805f11d2008c6e682350cc20ac433c8dc5052e26ac34c8250852f1b940b080230d96380c02f926b1b9a08d433090ff03a6371440582b10cf223a445f82510e7a16a40798bab1e2a102a0b0ce030046198415886791b8a23a447586e50d964fd435d957f052e05841c58c690d22391422e41618cc24fd42ec8d0d188235540b08d9a852f008c9fa86b91c06198415888e911d614bc14b871b06650ac6474868905621a2a14bce0311d2008c475852f0cc24b24199838b27ea1aec36586e50426343438e88bf052e0d3459242979c0623a401188eb1a6614bc48f866125920ccc1c586e50e3a22fc9328dc5043a4fd413d86e90a9a0a5c94582510e7a03e407995cf05720dac4f3893e852f23a401188eb27ea09ec2eb86cb0dca0a5c6d7433391d2008c47593f504f6175c33086cb0dca084c6868dc518823554199829702ca36beae78dae9c07008c37288e911d63714af186610bb23434aae8a8907be55941998c690d220e2c07d80dc9b6f3714372862507064ab406e81dd06a10cce35d8332951323a401188eb1b6d216e42d8a890af630ea6e2c3890cf64eba6d6c5232a11369e2e594549b371aec35985d72ba6480216bc25505ae0ad2581ce031605355e20087e32c452c1600e83e71aae584c36588e90bf61ae43598b0496db1be4433865d0a812b4e56984e691eb549c47a86028a5f2db46d6852e96db191431c852916d904c609893de9a9b0f8ca9f4b5d96ba35342bc863b16952d765ae8c6b0c763612686c2552b8254425b4c3e30a8637125adcb6916b6149c5ae4b698a5a148c6df863b16d1341e1c888149883176412a800c82e305c40b6920096bb369c31d8b5c96b7366c31d8b5a95a712fc25e8c410d4e12fc25e840d15a5005600a8d0d0a46341a708cdab0a5a4a92565d475159537d676b868892cf36143818967158537769fa92410bf9371e90782b89aab198435d8d549b8b584c47485fb0d7217644984db79ab636be59e8dad8c76349a6adc6450c722d526abc8e90c0617f41f388fe84231aec1084d558bb20d44ae093490d15084610885fc9aa717643f14d4f819203640ff49ab8dca0e2c4d54d4d8af2359a6a5c667275d34fe3ad8d649a7b196c6c843f9ac360fe41c94d1589261a22687cd150a4e343a69bc52d1a6e396a68cc6330c822de42968b60966f346431d8b36847300cc01082389a6f18ec5af4a438dfa290a3acc75916ed008e0118b43968634da69dcb6b0c76371269cc5b5093233ba69bcd8b0c762d4a69ad4f7168718cc3208b5493af1ba43198df48eb318ec6ee432b8eb20cac3ac89d71685008e31080229a6334fc6a74cef89921604402c805021a15b266cc711100931ae2bc8b5094c7298c2bd8b9298d30e2c1c48bc28cdf1b3426486be8cdb0084238425191d21cf40a140278d7219b401340238ce623a4011866f04a24e443e781df17861a3c3b086632229308e777845e8cdf19cc3e7866f00462b9c4748c1d8ede1a3a337c02315ce4e4447484b50cde1f3a5e1c4af096a03725dfc3cf27c12ef68f48348968f36bc61a434d82ee057c1a64b0396b6149c5ae49df8cc61a2a034c6e921ee5204291852d00d119be0ef85db871203721f6c70f0d15) (ReplayFast.packedGroup 6 0x2d0c958839d10ea0c3c2bb83b30e62005c26387fb0a520f5a5a1c0470dda21fc42f86f90d82173c9699321044a21d408383b3242e486a2a9c3090aa52ce611594bc8e771b54a5e873b04ba34ba59bc3f70c2d2cbe2e8824126aa185c5d283f717512c862c492e283b7098c0ed4b199ffe30c23d5c57b23211cd637c91908ca319745d8455386222ff226cc65b216e21f437c86d506121364a3f4551a97e0b3602592d30b9e1be436a83091ffe08944db8def0766041c39a87310f56131c2a885530ca2195443482cd233d0c9e25e86d50ba251741fb8617064e41f2335ca89152919a64ce8c0c8bd30e742b885e887f7174433483fb0c25090e2e8866b04852c5e6499533173d2c1643f87c310fa5194547499987ee4142268c4d1157917a6a0183cf0bd2266244fc0e1113d18ee36396388c6b18ec5c2432b865618d2573c0e51bbd026e070809a82971a540a549858a4e2612253c6b7094d2b4ea9688ea8ee700c43b94acb8116388a564c6c72c6d13b637e84ec95831be495442838d860a0a349c06522c90b0601e82c082931a4c0a442778af209da44fc045113d20fe0e1883e842b1be410a414b8dfe052a150d60b05412a3e36394cc94631bf47ea477186121dc24cec6f110fe1f0c42986f90b9e267407149d7950e15dc616495d959614b45644855aa2a360a408ccef08e203649778d388eb30004ab894d52321129e35e84a7147d1c06ab891908ddf59a48c846718ce64e441c2861d0d1d18fe1e780e289b31b042e7932109b21ce2319caa90aee344a307cac50c0b15dc6bf45e3aa4a361a2d1c6c10f160dec42a86970da61b542f88c928b4331ac5a54541806211c229dc90d158114be29184bd0bc50636297818d190914be29685271905139e5ef8be887fb43d41fe85771ac113462b98abe880f2a1c2be8c2887fb1c0470742d38a5a5262013c6d30daa324a000c0010c7e009c3318b6905a507861f1955c83b70b0c4f041b98d7a1adc9d68a8e804f0004331863f2aca009c00081db03c2094208ec77d037204720edc02705a60ff4000836b25c61a14a93866326ba06dc15c411d8d721aec359811d03ba076c39043fd800218fc01388e9095e0ff40f0873c85a70b4c5a143fd93be0002169c52f00010a7e36a86d1194906362918c90804f000431f8027018a032425a8250804f009c00086632aca18fa098c3670cc6371c3d14027800218fc4748069004e224c00e916105a607a431f800111d2224c0188471031a04c4000866311d21d845ad8023146e5354377887f103e549cab084070d161a441fe821f09a24fd435987a9053e1c82268c6e906b60f3c8648ad32b7219c2203c0230002198c4748761146e2d6c37788890fde0ba415495e30d66101c1b78d06880f23a449642d38d9601a41b3895d0261009e000806903d2000433188e90ec2009a098c8e911264b8c0188471031a162a034c66311d21cf445f868a804f009c034863b0c6629c469f8b0e80d3009c16986e91462190453b8b1113ce2d82000c069000218fc20381311685101e31f800100d2139c268840689cf23a42598e410a7616842ee85a301ea059c45f80dd2cca1a3c35a82d91259101e0008027080e149c4eb8d3a89a319845b44407800201a469a863f0a86101c27386d50d421be4268860f1869139e69a94b5263a101a268c6fb0df256243198dd680d318fc03486050cc21344ab284b300022b9c2a385dc89a307ec034c0010c0a2d74011806916b628dc2738c46831b13442d3818d0add139e31d8b3109cd01a630280691b32160cab885710046000451b8b5b0a8218ec273c6ef2a121d6443f92a51022207c69984e68a8355c42a04069a95a008c0008a3716b601a431d8b312a1252b49528dab14d652c494c4069a95a008c51b80688a831504a844759962e2bb45908b190df219746d646058c0a07c43ac4a6da9b635923acc00105a6008c0008a370eb252d45ae9508918f349c6b247598dfa1be48c58cb88c575204a304605918e18ac00081fb0c0a52d43608cf114da1d62573c8e90d2246ac8ab8e4494db1bf41b891868b4312cc2d086791aaa1c8a463c001296a009c46382d3080e1b545a395090df22e0c3198b7e918f231c3208a6c946f1b4464a41318cc223a42c4963f07c62c1435c813111fd15062a0865d1b211d663ac8b2d0c662cba3acc6410c76337a34cd5971b0518ae3748a368c0b2cdc31986411671101ea5a8ba0867b32842968c8885a734643748d37004d01a65b68d90804f2de43ac40018c7e008c19e800115ce4e443e781df0ce61b8c47482d3071a18ac16c80270d1d000631f80230ce61f3c9c881df000212cc34c93170d1d000647488eb00d2008c47493910f9e08fc0ef867311d6181431f841715ce0e3416982d90c5a1a3c20390c7089600026d7d569185d369663c857918e50006374835b046e575481a8f4120aa57240004ae791d21b8c3b086730f9e0e1c383838517861a3c17d840915ce243ca9a4d9b952a15ec63c4d5b99ea15f45514d55a4c61a3a51bca370c8235526accb510af629aa6aad0f71a4f15f45604c4f881216a219ec8e911d60cf2585cc730afa2a5251bcb4b0afa29aa2fbcc290a4630aa26fc65d16ad0cf619e84df15e219045e744df89be19042fb8c3129ee54c43e187e7233a07ec67e491f918e28dc6d245f78046)) (q (ReplayFast.packedGroup 6 0x34846be84a50ba20fdc12e8616859b1be45568abf15862af42e8852482e31b5400a80012cb6087c00b94e303c2012c376887f0f863ffc08f8581048e57e41e7873102fa1b54376887f0fa621a443e87cb061204fc37c947f0cba596c3e18fff008e37bc442885910121e0c54e8cb1198e261c661819f094a174412195871e1a1102025c001002a005c2f084d50332042402581712be90426b2d86d50dda21fc3e18fff008e0c2443e87cb0fa6202c1b88869222e1cec1968109040a08bc2ce812882e30004b2d821f0daa1bb443f87c31ffe047c9b482470ee60f9c47f95e28097353431880150002596c10f94e30daa1bb443e87cb110a216437c947f188e19745978af0802f00040b8804b002e2c3432d86f9059a101c1ce42cd83e208961698c390a4e30ea00bc6d50dda21fc3e180170c5607c46b2850f15ad012e0b8801500020ecc0258c31080e129a025c4e70002012c36a86f9118e51fa025c6d50dda21fc3e18fff2cb6011c43e87cb061237bc44487ef10be1f4c37c865b0b9e3444969804b0ee2089426c947f136e0c3c2bb82cd09861aa49cd872d06e61e9c407919f2956138432a43b383e205c400083b3098a216c2538c30898b0ecc0b880150002131437c86d5123e51fc273d4ed13ce5242262c6d50dda21fc025936d0cd10ece2628c31098a1b5400a80010dda22243f7887f0fa6596c10f84e7076619641b594a51989139e26281710daa1be434c947e898b06640b886d5002a000437c865b0096093e6d7837a80971b549b98d1100961bb443f885f25a6173c32d887d0f961f4c3e186f906123ffc112947f136e13646f785510986131490c413f86ea04fc19641718daa005400086ed10fe1f0c37c86c1049e05c427389f50c9607c44c98b4489cf1b5400086ed11121fbc2f484e7233a292a2f4c51d0df21b5432d85cf264242fc00b839d079e2e4c2b992eb2aa905c6374835b000218cc1278015000205c41d986f90daa196c9b98a63073905c6000817107670ecc5ca880b18090ece36a86ed10fa1f2c43f87c32cb60ecc40583710e762bea1d9cb8b2a622cb20b8c6f90cb605c41ce424f8dd20d6c36a801500021bb444487ef10fe1f0c12783b30bd217c4325c11f163117c607194631c2917a62c2851d0daa27ca1d9c001049e18c42f8424f802a1be4000824f0a7e16140f8864b073a0ecc036853a87671be41ce86d50dda21fc429887d0d8234441d9899d079e0c449758a830aee3002127c0150c6217a461894f70daa00043768887109621fc3e186f91ffe51fc08f8651050e1b5400086ed10fa1f2c43f87c3049e1cec1b88cc48ca3150c96a94931ae227346bd45e9800218c436a86ed10fe1f0c37c865b1a2217a432849f58b0a14fc36a800113e74c8400b83cf0a0609dc4d4cc190a5230aa4c9d04b0a75192e29f86d500021bb443f87c30df2196c3258c311ffe26a44db464b8cb6192c88b8cc48d3f4a5c252424f8cb61b5437c824f292652444f989f5094917c62f880170ca353cc25345f19b06149c6b844a78df2196c1ce41718b1204d436a86ed10fe1b042e78d11133a0f3c9d8824709760d0460185731801048625386be81c7161471985f0802b038c000801502e21b54376887f0f861ba41ad865119ea048434f8c1082431b54376865119ea21fc37c86c1097a148c47081210afa2a145ec8a9a91c3151c84146518cc24bb467386330a5233da319c53f210505c60b880e300021b54376887f0f8618cc60a8aa90a1e3422319c65b0df2356c1ce45f18a7e42940bd84cd03d2054a0b8c01501c605c21d9c6f90b9e17c4962873884ef059c4c9417180021b54376887f0b0a14fc3608277023e412c28183cf264218cc0b842778daa1bb443f87c30df21b041d98fff0cb64c845428867079e15dc9758c12802b0054071865082431b54375887d104e221442c887f103e04846088c0b181e09dc88041218bc21b54375887d104e221442c887f0f861be43608fff297a219c10f80470cba538c550850f024233a468289b31a1617441fb88e1151d2a865508aa7154a0c9c55546518ca230342f080010daa33ac375888510b221fc3e1887d0df252f410f94e3168653d41bd4b439ffe011c37c865d19ce26b467b8cff154617441fb8a8f0242238630b84c304824cfc104878d8f1a08ba328c0010daa33ac375887f0d8253d40b8c6f9293a219a00ac0e3000219440b886d5002a1bac43f8661181a53d43e180150df21b54360830919ea154c34fc50f154d05c6330854307c638bcb1881e12c7e04dcb098171025e484c84188ff2072343c12088e08cd31be436094788ca3038c00094f50df21b5467e865b06f5154e40f84bd27c2369c43a4277879e0c9c77a8c1681c707c467d865100021b5407180150df233d42bc82770cb233dc4d784bd0cd21d842a946698df21b54184869f28ba33fa2a9c4bd182e154ca2e465199f6038c36a800119fa1be432d827719e9038e36a80010ca233ac071944c8ca319a409a86f90daa1944a848b432a0d1946061865096871624afc80010e6205f436a86eb10fe1f4c6068caf01860d945d84731899257342da4669800233f42c4866881c754fc1e7885301c6353467e44c78df20dea1d9cfff1829005e36a86ed10fe1f0c7ff965b008e21f43e583091bde217c37c86c10cb6173c9699321044a) (ReplayFast.packedGroup 6 0x25ac1d342778dda1b4c58b8bf684b7196c63d40bd84ee0d0200ac015186a000436a80bd0dda21fc3e18bd32a6200545ab42099ad215e46c3413f8dda21fc44088530505038e37e839c817b005405e80e30daa0004376887f0f860c4461a40e3827e1b5416b80010dda21fc3e18015186a3ffc08f965b061202f4374853f0b0a412cb11850309760f3c07186d500021bb443f87d310a622043608ac50c0a082437f88750bce33845208dd28413000418985a2827f0b5c0008015186a596c10f86d50dda21fc3e186e90576082409f850f2332580ca7182e906b62d8c12b9004827f096c00a80bd0daa0004376887f186a082438186ff05761994b2d821f103e2b8c567852d027e2b62104c2bb0cca1b5416b80010dda21fc3e18015186a3ffc08f965b043e0c9c10494411991096e05e8015186a1b5400086ed10fe1f0c1888001002a30d4b2d821f0daa1bb443f87c31ffe047c15d8665064e02f45628d87041215ec12d8cc8864f150c1f183158c021ae427f43138506562215dc0bd002a30d416b828705761c0c36a80010dda21f43e583091bde22243f78887109621fc3e18783158a361c6c68d750726466459c85270b6216dc1b9869f0b221efa15dc6d500021bb443f87c3186a0aec188cac50a1e35a215dc6d500021bb443f87c3186a3ffc08f88871096214c4408ac51b0e36346ba857b0506149c4e683cf048e35fa05ec1f1002a0b5c18880bd1b0e15e418986650daa0004376887f11121fbc40f87d306d614b461a965b043e5294669813f897a0aec9f040bd86221b5400086ed10fe207c0cc80150d82280c6c38d8d1aea526c4ff8579097a4f841ea83d1062a1bfc2f2852f027e02f443a4315986a361c2bc952f06271bf46644311802a18c46b442d7802a340215dc9b7079e09de2e586008487025404882ba826f198c9bf40a1a4921cf405080dc825f1c0c1fe40bd862a0c4c90b404b8e221c3c77b4017a6d259a200ac0150096005c05e85f713520f8c13b966c817b1474112817112f202f4b1f812f026e24d447f41718a6253ea083ccb30a52333200ac2d70002005400b804b020e090c1888170859b14a46af41718002596c10f94e30daa1bb443f87c3110a21640b8850f05990c4633086d50dda22243f7946323a90b5e00080170096041c12186d50dda21fc3e18fff023e1ba407142438daa1bb443f87c31ffe047cb2d821f04862574287825da94e358a121c51d04120f8c32384ff0e1a575a104c93f1a3e149c69141078daa005400086ed10fe1f0c7ff965b043e0c24025801710fa1be408381f10002596c10f94e30daa1bb443f87c31ffe047c3e9820917ae50d4422420986121474000873f017a12eca2e8741021314c42948dbe820f0dac061960303e2538c33086d50dd21b04af185cb06b62c0c16b8739147a135ca73404b820e012c00b800104860974374810906b62382084cc29080e1b54376887f103e30ac084820884bb000412181070096005cb2d821f29c61ba41ad88e104ba279c166c6d50dda21f4413888510b22ab456183271575097636a86ed110a21640b8cd671a3a357c0b885d1166d090e0f88106827f207c36a86c1097a4e0443a8315024d0426aad93e0820f042402586f9295a041c1218001027d090e00b81072a4e2284374835b04ae2c1c51e8c32820f042402594ad002e198436a80010dda21fc40f87c30df21ba4b2d8fff28fe087c32e94e32c06041c2a686e906b6095c81a817113ce090c5df8aba82e3359c1208b4a820f0004b2d821f2c06538c36a86ed10fe1f0c7ff80470cc2178437495e32aba172c1e189b7020e05c4ab284708487180483485cb09ba26da117c793045d082636a86ed10fa209c4428859185230ac60c83271865042600b8109009636bc33086d500021bb443f86f90d8230a4615855306222ffa09fd2990739042600b866100961b5400086ed10fe1f0c37c86e92cb63ffc10f81090ae2160ca3f84750cba08242a6813e8413087cb0194e3008e178436a86ed10fe1f0c37495e32aba172c4db810702e3087c1ad8257210641ec81c8455011e0eec104933f2ce61e32084c01700960004b2d821f2c061b5437c81092bc6172c4db817129aa51fc32e834929d62f2a0b8c77302e1042600a80012cb6087ca7186d50dda21fc3e18fff0332178443e86f925c60dac1218c4728fe174454784db021232f2121c6d500021bb443e8827110a216432e92a5176a311c1938bc882e3578caae86b92c320f7a09fc6e906b6420a025c04b002a51045ff404b802e1b5400086ed10fe1f0c3748fff023e012c071d66d06b6038a025c04b0daa005400086ed002e596c10f86f903c2538c0b885711392259c2e88b05079e04fc55d857b1add04fe36a86ed110a216412185d12cb621fc3e18fff008e0c2443e87cb10121e0c09f83f707f6185c221824110e21a4c452929711f105c600a80012cb6087c00b94e303c2012c36a86ed10fe1f0c43e87cb061237bc44487ef110e212c44288590df251fc32e8171157635cc6b789e31a3e0c3c121961b23320e4c25283750b6e0bbc12e847f22d20cba0b8c6f90daa0054a3f80012cb6087c00b94e303c2012c376830910fa1b040b882cd065a36146bc85d109822a3a196c65d0daa1bb443e87cb061237bcb2d88871096221442c887f0f06586c8cc92970b1e))) (q (q (ReplayFast.packedGroup 6 0x1baa169cbf303fb538cb01825700160e041db81fd05a64a6417f875d01da080c58343b78702000402381fd05a6101c0b84381a9c6580c12b800b00021b54376887f0f860c24a17812514d654c453d82ff0eba0c560768dbc861f14b43d5404783c2011a0b8c7351869011e0b8866500161d74023851d045f1d541a78314808f002c0b887a31e0a1d743d6804705fe080e79781770701011e58a94e3163e0004376887d0f962c1c1848def10fe1f0c0b8800b001e164c14385e11ffe52f40238a6b16aa2d3c18782032542128c4c28b4c8407239c376888510b2199c5ab85d128ba185430983b7040608ba2c9c1fd16a1137e36a948f2a6105c60fe800109be538c2c9864902e2216c40586950da21b546cd884490171bb443f87c32a6254ec6cd86a106f505c60fe86490b26538c000880b0da253cc1bd817100c5192600586610b26192400086c10de221fc4288a7b0af6252c3d590fb0df650ac5e5485183fa2f32324c59309be07f400086490de244cc428464983fa164c00086f110fe53cc360894b17fd164ea7184df03fa164c324898103fa14c46d546498fbe1924438c53116cd192663c8d852a6244cc4ab459396ce137c00086f110fe1f0c94c8871110a2164a718bd117361b441208bc90b260fdc30b864917a521c6a9895cb18b1216e5e6853100c627241ce8b9890a3089ca988d9b0ef1137e00081fd29c62c7c6ac84df16620dea26fc4df15e107f60fd800a83d707ac0fe4845873a32842988c6e901730942988c50901309dc2948a2c888755c422188668fbf1f7c29895568fc3018c7038ed3084a3b723efcc430a5230823dfc1d901b91eee0bd81cf02a51e9e07a965e8f271a5448845418a824a9482c8bca8f1b19842ec8d0d2c011e0e32f8b9a8ee3197c578474fabee2e9a3a0c267204d054637281508e770d2422e82ac8e6f020c2ee469f812a1a7a36dc8ff12751a7e47480910d3d1aa60b384608d3f001c6de88d68c5319cc31445db8716176a0a8c38b02a20d42349d0f30b520c1406781808cff125424987228cd72f0c2ee465590a2509a328ccdd199e147c66a464b8af22f1a323c275268e4e3456040a18cc602822d1c5a316a118a6371938f0e3e18a40ef8c4e867b0cf48c8421b84361462319c3852c550cf619e837a8c0b2b1c2bb8d808bef2dcc5388b2d16d6276c5bb45f18be2325c36b8caa8be31b6436d8dc88bd317cc0fb89448bcb515c6d445b79b96378c28f8db28b4715cc5a7459d8a3e32322c8cb0316f62dc428f8b648adf03fc25c441187ee10422a9cae515a2147c56d4551917e0bec50c4541a54a197482c8d7e8a5f36ec97a8dce84770f4c11d44f98d86472a273c70f106a180404988fe89c315044ac44db8e2a1e5a26cc371175d131637e86f919c908fe860823f0e3d064e0c981d703b21c82177c2ef19810ff634b83fc867b1b4436a833c894f131484584a72126108484744c5898a389226bcd650cbe2f1a262ce272122108c84644a7885a106c84e40f181e20ad21e9c4a707a636c2261d36f12250f4e1e98d8e894f0f4c6b544a5924209d44d340258ad215bc386948c802b009400a44438aee11062bd8d7887fb1b0ca3843fba41221b21efc3d31ac50f56436922507670f541d9843f086610e47a44341ab9e3cec7dc83408257040c09595da87ab0ecc1ea8435085a3d6a1eacf4d0876424a1d9c3b307aa10bc2188f5e87ab3d6421b90ac87a319842ec8600865b0cb484143bb87763c921e1c3c30c16183483b43c3a05e182481d43bba05e109481943b3a12a424421e8f4a87030e049ee8f1b04c6401a1c0d0271bca3fea03bc2c300ed0dd62c7912e86e70e140c0407781ce098c17a917100ed0d9601d803900050d265b787e086833ceca08432da8423d12193cb091e8a41fc21290748627160c246413987ce04e4123427784ee35b2188cd7d0ae63612177ccbf0b1e330a16bccc10aee2a7215dc6d3028209de2bb8aba839326ac372857f0b3e01c4202849b08e213e4018818e83471b9403841498cfe367c2bb8acc82471b4c6b7407389921cc41df856c80db15dc55f401582924a8a005c01518fe002c0f8806d002a2a545f98c75149e31ca036c00b00e60054000853f00da2fcc63a8c7718b21304450830b28ba31f2039c073002a31ea039c27700160054000807303e22c2a039c53f03e2048c36786d300e62a2454b4123a6420f3c975866a817f462462d400b802a000416b800b0ae236946cd82bb1a9a04d4afc873102fa31b463a86d30dd621fc3e98d9b1b4a2fcc62c83650c622e6a005c00b017e00540c640bf8002005416b800b18e62fcc63a86f110fe207c43e86d3097a4f841e78ef518fa174431d8c588017000400a82d70df2002ca6480bf023e46447178c6c817f262c5f9400b802a002c63c852718e9002e1438001002a0b5c18886f1152a21fc443888918c631e44af895b17e61e0c42587ef2c360e4c1cb85b70b1a11fc58a81c9058a0bbc05f800b0fbe1d3c0d181230e6e1eec0be85b518ee05fc1c041a38de221fc3c18fbb0086068a188c6f91a9a31b48c8865d01862e6a16bc015000209dc6d28d9b026a31d436982bb25aa091c28e83cf1a2231ea15dd54718f10a0e64f8c8684ef0a0c00a86f904b61b043c58881000209da141c01504b6000436086f90f16220437686d3146e) (ReplayFast.packedGroup 6 0x53cc0c381071602038c57f418783f653cc00682d30266061c114814a830f2e2436a8186862754cc57780e315d9061e1bd814b0dfa08a45c541338266061c3c142d3801a07ec189862116a653dca5a82d314861b041bd87050d361b443e4953b17d90b4e16986d118a90c4e00681fb29ee0c4c0838b2d01c62c72189c00d004e00346188cc50dda0c2c43f87c32a762f3a17ec2ff0f461d747828314854b14744d0428190fe21f4127c3cf1591052e0a583fd06f508be1a99012831b572c61841878daa3fba0b8c0f92b7d04e634c8ad51b5d04ce32f878316722e3a08ec3df1b05041e3b88b5281470c6c1e540819af6197c5e5406186d24f22025c1070a4656ca023c36b06250036a71804b001a018402396032bc64924449836b0cca371497195650142061c08e400d80c20784aae80470dca01841f283cf045e012c00680012bc6580c35c86bb0146020428e95e30cc20f9468681332bda1a7c22992e482671984ab286bb1b8a23fc0a880dd0c4603dc33540a38d961dcc2c196190db5018602580610c62580c1b586610efa028cade406180c208bc02580470dca2c840999571001a19840008139059a05c400b81fc82730184025822f008e1b945908133001a1984000813902e3371437286150d26499445b41398986093a099c77326d204e447f84e70cde0f844534061845e198400086e900c20a0430085cb0a561bc40c686e90a5655c436081710eb236ac5b3874f0cba0c2c5e48bd10a4a2f2a040c6f111461d62030c0471b8a1984372804b0d961dcc2f993c90502139c41a801b026606240d580dd01020182140c6e9045e012c023854d0a563714140866103320004af195bd2032414c02c80531f4e1e345328f5e82e336bc94c8170831b21fc3e195710d822f4c0c6887f2bfa219a117c1f10095027e072809e81e31bec37c946d1b85012e078851d0096101c00081e105ba55c4404837b0da613720fec37b03271b4c3688a3281e303c4023800d080e198402586e50002093c22182dd28560db40c9940903f903c6023804b00020724075937b0e01012e02386e5080e000432c804b0a3a07846e2822f0b261f7c16682a506160bf4368945d285e12ec08f84ff09fa1c4407842fd9ae6149c6c242a5898e149c661422f8096101c0f0822f01d6011a117c9c70a522792025c397008e371420380010de222243f78887109621fc3e886590dca0034309865d09be0a94117819307a2180414282550d76175cae985410fc60dbc02582b505d20e4467d8cf7154633e438b8cae8327371437283e707c203c427784f7032508be00680470dca00043788887109622243f78397054a1964203822f0bfd0a964f888bd07f226ba0c9cdc50dca1b2c45386bf0bb223fc12a815123de064c2f9873d25ca23d41f6422f801a0e5c1478047080e07841cb82dd0dca19646e2800d00021bc4443884b11121fbc309865d09be03c438883e107ce21f441388a709e212ec1178abb157a2afc5618375155908be023800d0dca00043788887109622243f786130cba137c16e86591b8a03c438883e107ce229c27884f30c2a064c23a82fd045e41e47d7864d054a4132117c04700021bc443f87d30cb2003484f822f1a9e4354159941d04e60dbc919939b195d0bf66158c2f05fa30b230ac0d907164354a0e44f18d961afc6a984fc81e30f9c36592e301e213c4ac644df89be185453d439780021bc444487ef001a011c07580950122130c15982e9072e26ba221d5710d821bc48c8844310fd18561fc8daa8c2722243f788871096361c68083f9158917fe30083d10d72175c49845939b8234c22a0c7e3048d137eaf88bb08887110c26844c799a214c465a4407880e011c00084df197a357c2638527098235840e48d6289bf101c02386e5001a000440a86f1110e222442587ef09be072455c83f91ac5137e20380011abe32f46b084c1098f35a46b395bb1851101e02386e9080e52a4097c1c9025d101e00084070a4632fc26387c911121bb426ec6d11ae5131e61596271575101e00086f110fe207c2038c2b07022aea12ed49b04b9101eaaf93e0869712f431d433da9721cda16ecbbd25aa4bac1df8810859b21c46d5400da9c6011c1a9960307064e84ae0800d2bc5093e9b489710ddd080e0e9872483fb1b2c2ff804b0d721aec0ac834a831b4a643a7865d2b962d5a05ec3830dca0b72023c047017a367400540bd831a011c00583690d961984b0193c9017a07f43d140bd817a1b2c023800b06d219849e48c9b29c606346d280012ab20cf205ec047001602f433286cb21de06dc3ae40bd808e002c6ce94e30cc2080c127818d29aa55c436a80010d821bb419e906b10fe4a943a78e11103e15041e784dd0179080e0c686d500024a64101424f808e160c6cc800a8407301c12741fd8ebe0a120c6c047031a0da4005418d8cc21b2cad54047808e06346398047031a002c203875d03fa0b341014407808e06341018407059b0b3468e44078cc2002caf186252aca1acc4da8a350e3e1c841dbc1d3117d0b4e2638c348407002c169875d01da538c023818d2c06095c17f820316950b4e1db8001008e063416943b7808e063461442d39696137c5e341fd8c4a4a1caae418d85a6011c0fe800b03f606321c0c12507010b4e169804703fa2c2c0008381024a2a521c0d365283e)) (q (ReplayFast.packedGroup 6 0x94439b85c90b0e1cd43aa81f903d207ec04f81070e221c3492a82430eb21cf41fa867508c239840b992f916b2421481b8261202109462e485870e6a1d540fc81e903f6027c08387110e1a09441fa91d524aa1184121873d02e619d497c8e6116b2420c8078261206909462e4870d03f207ec12847378b9215fc39a82790b0e07e40fd809f020e1c3439b825184a21d662e485870e6a1d540f4809f020e1c443868243057a1cf424f867508c239840b992f916b241d4817826120191cde20b85ab07ea141c29b882d0ffa1504456846102e63f7239ac1e90b92161c04f87110e1a11640fc849f0e6a090c39e80dd05c2525a39ac1f903f6094692a91d4813f17242bf875b04f207a40fd875b0eb203ec2e485871c7a16ac05282db082e4454143809f08c205cc0b3875f11d222fa04fc287082e127c224894901ba09440149175013e000c7d08fa51f4e3bc423d8734813f1dc404f8fc11fe621ec7ad409f813e42a48558f570e6e0df23b8c03900823c023afd07f264641ec04f8f9c8eb71d6407d85c90b0e029416d857f08b2118c24f90f902e6059c4a481fb03d244541288fb1210a3fc483f907b1f3a3bcc83647598b921c348ea473788fe1214853473580760df2398c0d303051c062498ab28d87198c42344418d861102377c58d28391ba652287a512a11b9e11b8e7f0db749cc36d8c572a1a2e5a36dcb8118ae2fba34bc21f00191a4e95387d68ce31c14a6b837a86eb15f41ba466f8cba4e5a335c21f01c5194e17586528cab21fc10f93768ca7089c14c91fd2b95193628385151fc9192e119823100690d961b280788aa725742a946499e7240ac13390628937198432486892732126caa193f48c931984309463fa92a35aa30ac6150c7e3d541328f268c7f09bc13190408c2b416c79882672049184ea4290d32a511806330945b08e2559c24d87228bff01ac047848322f1168e00081f383e204d431885e1296a07cc28e92d50b4655c415241f38bc252d40f985fe854b04fc152919083e707cca7f8b8e8bff28044b445f785e6002a2d1d54f15aa168a2fac023029517be6ec8c9d04822dd222ecdf508b917ae9da92670d111796b3982a92b71178e23d88908b671fc454045418ed61ff428a84892cea292229fd56b04250f1e1e382f08a4b0ecc570834089e743ccae144f1a4764c9438e44ef9fde0c8a275d02f091240da273c0cf005a1054474809514ba28e44ec8999094b1294530440d9286285c20688cc89bf0cac00343a186ce0e84a4b427d861609f2096c12d03fd10062c2853f1aae10041f084fa89bb1b2c93444d1912a4802263c6612c7e38bcb098d52890f1974363830b04ea4d1c9888652852f1b9c77a94e3052e017c4d844758da63112221c6d30da236fa13dc27b227a17ea220c6c50d8e30f21cbc20d072d102e28f8272880f08aca3940bd86ce02f21feca5b0b524ab21fcc4bd0dae16ca1f3cc53283630fa1efc64b179901b6268806d08810426084896087971e9c0bd4397ab824d243464139827216821c1d47318690c8604a88f28637547c2f2430f936a1c7a179c1ef025d0b5e11b80e285770f3c2fa4281845629d20e4c1c90ae615dc53f41c997c615ec53e412f800204bc083821f1402196cb2d8c7e825f07245f986d5020e087c09786ec83931904583412f90fe214ca138c34820f038c006810719fa04bc6c194f70642008c6b885270f8a4e6c2c68486825f0c84006810713ee03aa090c6c10fce1fa43c98866820f041c0978321004604840e48a2b05021bf416b806d0bc60c6c15d42d780460dec3698b4c8577110426842819106332466186f926c632fa0e4cbff29e630bc37e936318550486083832101c6196c3728d751b0e0bcc2938612820f04bc2c2832100460e0c0e486e5024255c418782d705760a04376857710fe041c43e43838cb62814075430fa32204fc4e883188393008c5ff86fd0dca048461589d71299041e5628a87020e2a72097c321004604bca56830f03921be432d8a23232228ac18c84e3169507260e48ac4861f2a1c6148c35185e1be432d830e839335a43ad8d86825f0c84374812f0642008c3748383072e2b140e486f90cb6383a1cbc39714560c640928b4a872f196c6b48a4f1ae90e0e6148c350df2196c3bf8c2a86eb049419185ef09d50c6e16e851d0de24e1443f811f10a60c6a140c0230392050430786ed2642173c14041218d9a048216bc6cd05ae220c090c4c908160482190c0e3001504fe360813f0d2e1a549af431b8c7e091a09ec3091ffe0cbc08f813c802b049400a431993161a54350942e80e7160403943178b021cc20a8c31902a101b62b9806c862b19c43e743138cca23d203ac0750a550bf60dd88b685a715dc4ea42c18cf2225a098c2ff02610ac61c182b084e715f4190424f8d8e17aa117c3171085085621b82c0840719e40f1889683e728aca998af081c700040f780e2830f07cc46f4133a8721c72083c5cf049e4c82071c0e30eba041c9568a5b1b8a080a083c0e30f46041c0998d59030e09ccb198667042a2d5a0c3c00d01c6041c0998b77161e29c43ad8b5f001e17da099c2fd01c5041e81081eb2c65038e07193a10cce0b4c083822f045a08ac5784107986a2e3ca7f865504ea2ffa071c1fb05a600340718133020e35641894133826628aa071c00d03f6) (q (ReplayFast.packedGroup 6 0x1142d584a9090211ec81d9031012e010c1ea902282df06cc0d8816f236a40b20b7c045032e06c40d9816f1e4a06bc23d84f683ab03bc0b5924c836705bc792902f036640cc1dd847d035e40b4074816b008a16ac07792871f1a12b43d741b38b8e01120d8c547008906be02285ab0ebd06a670b8f248137407404d902280ab3c948199039007210f402a41978b8e40ca0b5c1f1008904b625990de80ab1ebc0709234808b04b402a8045036606c40b5816721a240d474386872b72164202dc22507cd0156096804500aa2254a42405582aa40c40cb902d07ba105c81c816b206a06a402a804f00b63e347928ff92ce617b49c441a9a07223a47e68197025a0f74022851d035e14242869037205e11340d4861d249e18cc26841a983523c920d7c1671f9a065c81683dd082e0114792803f035202943a1876b0e520752052cf2500fa1ebcadc9673014a3e320d4c197205a066444f81af1f19065e09683dd082e11442298445206a3c9481781551f9a143486990310c8222b47c688030f22439c0d4864c825b04b44749038825b05ac09686a907b904b634c902d032e40dc0e9805d01de127406e92150dc619f4319812d09a5065e819847f02d640d42d683dd02aa3f340cb8733082e1dc20cbc509038e1dac41e8b7d0b2e3f9c2a781968ee303a423f85ad10251d7eb21874d1032224234cd0330d3240dc23f816b206a16b40aa8fcd0a121d7c0e38fe7032e153c2cb816710823c943a396428ebf1a6481b816b206a40cc0aa8fcd16fa439c3a496430e67059c792469982ce03bc02283dd02d60f3c81a90331e4a116c399849d21a236e444a8699247d1d669268f8c8e6706640d7925d1f1910267168f2487bb05ac022903504c3434429541d59a823f9a022c11f09aa01148198261206a0f74204902f03aa3f3423187331e4a03a43ac83bd0ebe04d46108ab10eb614cc416882f0ed61d2439487af2386443c0ce475b8a121d6a3afc409205e1d641de80452066098481a83dd0b5a1d6e91b90368eb31ccc79280452066098481a83dd081240bc81692eb0cee590c3a688190bc613da399c3dd01de38b2231c0ef085a10ec8168f2500ba02120eac261206a011481981d50876055c79241d584c240d4022903307ba10248178463206e16b409a90df03a9118e91c92eb21e1075681890370f2e350c0ea89748813098481a8045206610841ee8d1f0a1a161a1eec261008a1aa4130804507ba059c23143dd826a40e420b8261008a40cc07783dd250e11247c68f2501ca1ebc3a6881908123b5c44e903a88133c9401c88e9206a03bc204869912a640da34cc1d301ba18cc0ff46778b5a43f481b44f7a1be40c2130c54309ee40b4022903309aa0984817816f21be3c948188431007e11ceb2183b1155d098627b902d008a40cc26a8419075e05bc792803f155e590a022c0ef0cee40b402292292b8640bc81b847302de3e1c68f851504c111ce81b902f206a106c2838d1e808b19dc816847320620ec426a80ef082e150c81a8135249a3e3402283d70fe61fec3fe874d0f5e3c942268157205e2cac7e6447381de123c25c96410cee147497584728cef03bc399869908a613dc33b4737ac6a14d233bd0390002434433b86850e6b56e45ac469981de1ccc27b84b9092a19de81c90d10c5a0f0c33ac0011b2519ae21486408c9b1ca47f34641a3c21eba2bcc517046d0276072929f013910be0af8fcc87ab120423f903b117240da077c0ef018203242bc80c7104a408c07a8f25085e0f54a0045a18de640c22bcc0fd2066032406280c7206e11fc07a872501f63c947c69023085e03f481980df262615e22c3c1551f9915e63dc879c81df03bc7c643d5850e0a4c14583d51ff110be07e90330192105c2179035085a10848169227205d10be07e9033019215e481c842f251240b22bcc0fd084740cc81784232071119e7928461a05e0f7e215903887ab4a7480e43719f6a3f9a021d40100860a1c1458ff90cee4072130c1591f9908265ee9562814f029c1b883d50b42082413086531b5d0dc61b880a7295a15c46cc869905e6008ca998dae86e336bc2b894ad1b321a64a56837111d236249f481e31b4a0c2413083df06de0b0488d43df8412029c116827524610a6614c8f2d0f610dc6053822d041221341304139804654ca053c0a707be15c4a5692e11b1204e4011846110fe1f0c1308daf0cd6462209cd4ad0ae20bcc6cc8698814f0984053837108c204e443f44619b12097437841398f8636246d79189043e003409c43719b120f540118da508c21a640068daf043e0984a5e922d0b420dc43e082651439118632085a087ab57bc67d4261998615e465e40a787be52b42b892e0813f14849f6406f8016346c656837119c900a62c2940680070f5403785c90b0e0984083870d013e38f48d58b25000607a401480dd093e000423090af214205543268d1e805300a447491751f85000e2e4857f238a09840008e3d0b92161c2bf809f04c2041c4bb80a707aa01bc59285ab000645d40f48029117d000e0018fbf1f823c043b88d211a52119c1be446180023f0a1eac5c9013e161c130810712ee38f4230805f07a9118604f85c90b0e09840838977076501be71e85c90b0e027c0374261a7a209821fdc3fb0765098650581e903f222fa128c86d1a55027e2e4870d23aa) (ReplayFast.packedGroup 6 0x40bc24b8e5102be3f34002902d1e4a590c3a380d720663c94074806501de027481581c52c2e0f544358e43203902761738c1c80cf0064217847d00320174002902d00aa3c94b2187430ed61d1c074806501de292481b85bf0c3e04647f382bf011606fc8bc405d80863ea4081842e80ab05d400c404d803200140268175012e04ea026c0890032010c7d4815f1f9a040c08a9037038e013446882bf00aa40bc275851522d2038402e40559daa0062026c01902be3f3408a9037038e010c7d4810300ce0224002902d009203bc819805301ca0664026847f205e125c86f8949082e113c15f91430149013620c847d14921454018c775100e490a002c01900863ea40028f8d02ce40bc018903300a603940cd8fe702ea3c941dd83650e86057c7e68541022a40da018c019091e11441d64005877e006402c8031000a150c1f8400581de49c4a9380052a86016407791610932062ca91403180b203bc8b09271077e0fac061869c8033010c00c8f8d013a013405d8031205a112402a4031821a066405d83c5092e00c47f3811b206e070c0218fa9020a40d490d87630eee1cc2086c0191f1a027402680ef22c102ee00c8f8d013a01340779161023640dc81a902f0a0e13ac04e80431f5200c47f38105033204348168111206616b441f854f207209e41e1862d03e236fa04ec11b206e00647c6903508ca3a1c792809d0176039c819902328fa49148178429025606dc0da86868257141c0218fa90f22041c81684e30e6e1e6a08dc11b0042559a08dce4b205a12640218fa900623f9c08280191f1a40d407791610332486c3b1877722fa153c0c180ad037e1d947e6810f82b63c9205dcf2501d2027204dc66d22c100c60e680ef00323e340189161003a063a018c019034e3e3200cd035012e010c7d480191e4a038405d902f08521ebc0188fe703360adc04d8053021e40b2018c01908ca04b481b85650f52119400c812d206e15947929035017640bc214849901c240cc02981990f3243540188fcc8177119400c812d206e3c941e2811b032d006600c83c5218e006424b903500863ea4819805303363f9c0ad8fcd01764e8c81b40bb81ca11fc2848156808303bc70b4019a06a010c8178019205a0444819842102dd0066817903502b63f3420d9039205e0ebc0218fa909c601ac020808901de040c28681a9206e074c0d793b9238202ec1e195db025648ac00c876d0eea0c3480e87f5106208141ed82ed0a6906be271804127aa1ffa0d4c92721d21e6a0b7d02f206a010c7d4903300a603940cc819b1fce056c7e680310c3e40dc2d6816e806316ac0b790370aca3ed401890dc82df11f42a08812825b3c94070809da06a40c40218fa91e4a00ec04e8953206502760218fa91e4a00ec077848f013a12e420b80790e861ff48699035205a1e6ca3e902e813b123c7929543206a010c7d4803b205a10d403c87430ffa1e6c096902e80ff478403c4055877e3d4c87c4013a8321d4c3b380e509c6486c009833e80a740cc07280431f52010402a903500a640b421684e328320cfc3a9801300fd014e02a90352066010c7d4804100a640c423d809d087240e2029c16f077a015481a903300863ea402081a9206e16b423f837d1e4a43e402984491ea506a60b7811b077a03bc0d48197812e1ebc87c861b0a9e026c7f3416f80aa40d481980431f520104817842108fa02720b5c15b1f9901560ba805482cf111c86f41578112010c7d480ef0206071c8b482bf1291026e0218fa9033604143a187450eee1d4404d81828277010c7d48fe703363c940708105205a497415b9033206a3b548178f87075e1ebc81c87430e8a1ff43bb87510496026c81d81830d021a142a794468137010c7d4819b01de070c0e0903720561264447876f013504461df805308a63f12087c54f08dd04363cd95752435042e97290cf2bc501760ba8f24808b590c8dd85e28087161c02e902d02de40d40b58045008604347f3813b02ce3c9401f810f206602943a1876b16fa042a087c1671e4a010c088902f00ba40b474381af0902043c81d413b80ba40b40b79035086640e2021c05d205a05bc81a80ef0086105c21a8408808705ac02280ef027640dc2e0903302ce3c940218758827706947f3816f206a01142d5850916fa1dd487388310e9214cc26a873302d61ebc55b8f8c82230174816816f206a05ac02285ab083604ec26a858509f604440aa8fcd0a1a45b441687fd0ed615044568729206e0dc4818413b81de05ac9268f8d027640cc1fa804502aa3f340ab85c109d5055e0b5816f206a0174816841b008a16ac28692431006439c41787290a6e3f9c083810d22e904ee0b7903500ba40b420d80450b5611f407281af09523c9440b815722ee24547e6410b8b8240da02ec1b12066065c817816f206a4324792842902de06c481990c91e4a05ac3c88f8d032e40bc02e90350f5e1d0c3a4876b105e06cc26a813b021604347e68fe70a1a1ca20d9c16f206a01142d5916d0b0d06c60cb902f02de40d40b580ef084206c440b8747249a3e343d787328363065c817816f206a108423e81671e4a01142d580e90951065e0b79035077a065c792844902ae3f343ad81b12066118c68f41b1832e3c941de90c6832f065c8959032832f07547c6804382de40d421d87af0e9a20643a2875101c2))))) (q (q (q (ReplayFast.packedGroup 6 0x83c13f40e58db639b206ac24d1a19034e2be838081870d0c20140bb8d8a1b1c5fa40b181b2032406d80cf184502b6325800c814b087c2fa409d80024c8203fd39b0de20dbc4bd888680eb0904002406781f21a4202cc6b90bf2140202bc31b0b6d015617f8367091a07dc0f388bf1431014e000894c809b2f0c39e92e480930f3c09f404586720e0a021cb7b1a2e378c5f58cdd0ca6314a020cafd170e2ccc36d8219162500c66de8217006201047b0826920350106137826b1e3d00c682f8f3704da402a00cc007124100160208f250062105c0218fa90076014c00c902d088a40cc07480790e9a206400285a08033006481a8031082e010c7d480411e4a00ec00290311d0e0ec42718473206640e410a8ff9008a1d143d7807d014a3e34adc805700cd01160218fa9003240d427180411e4a001481883b1006200ec20b93d4803300c420b80411e4a014c00290310896111c8198019205900c602280312066014c024902d00823c9421a875720690116018903300a60114875802100863ea40208f2500763a1c02687af1f1a4c248b980a4809b00148188049205a0ec40218fa900823c9401d804d0e8900c60029031009240b41d880411e4a03a4218803127e50116024902d00823c9402980052062124424e9033206e10c4b2180451a3e1d0c2c785b28093014c1de90eb227a014c24e93908083014c0208175206a01548198053000a40c40218fa9205a01241d8842d09c60f5c94287f90a9e20bc81c80010a7216ac33b405582ea43240b580431f5240d481684e3000a40c41d8804900a61134077903908660f5c3f9876b124e026c81b405380aa056c792846100863ea401d807500b206640298005206240bc1da806b011e3a1c32088ad01623e34403914d034e1d347f3807d278e0414073872b024e408c11091731ff2015c1574075884640cc02a807501d2043a03ac0052062014c81788ad100e1d3402a80431f524f1c087405980a6015481780052062010c7d480592066056c79283bb007603a403f405980a601540029031205e0ed40218fa902b63c940af803b206a19ac2148f8d01621e443fa86192059014e02a81cf205e001402180ef00a6016481a8507206e02740ff80752066124c3d492d521a236e42a988df015a053442e93cf19b102b60e780431f5203bc0a992fd003a3f9c0cd91611f1901d68178059206a0154029815b1e4a10a40218fa9007602ec074902d00f21d143a880ad25fa3f9c5738074815b40bc02c903500aa014c0ad8f250852010c7d4803b01d201e43a187450ea21fc405d902d029a01d402a81cf205e001481880431f522b9c7f391a10f6d02768178059206a141c81b8055000a40c424185ab0b8240cc210810f00863ea401d925880eb1d547c6405982be0152029c05502be02747928199205e010c81a84290a0e40dc03a801d0f7607bc02993cf0159014e00d805301863e348198059017640b203ad02f206a141c81b809d1e4a034c0f8902f206a10a402a81cf00ea4e7c02a811700863ea401d8199000a40c481783b500d6023c9e780531f1a02440d380c31fce40cc08280e9017601e4816874307821c9c100803480eb40d4868807481a707bc04e902f03e2066402a81cf000a010c069939f02a64bf4acc810101aa160c2b640d5a06a141c81b85050a163c9421480431f5200ec0029031076a01ac0478e851d121ea4868903300b603a403c87430e8a1ff4393914d2242174c18681290e7221d428f85230f821f3409e8ca281a7015404e902f206a141c81b8f250852010c7d4803b0332001481883b500d6023c0a680ad279e014c7c68091034e3f9c08280c32066116c07483c100f2035401a40c387121872029c005206240bc1da848301de014c3d784930f521d0c447854f0e361fc4790846c815b40bc81a8507206e06640568f8d00a61ea42c196191b8a1872056c043205e40d42839037013a3c942148fa90076066400290310906069c9838fe70ada04143d4903301d201e43a2874d229a2064094851f095102760ad8055a05e3f3404e80550a1a05d481a4055813a3f340029031205e02b4456817500aa40d2056c0431f52040c0029031076a120c0778e870ffe200c40690e708d629243949647206e3f9c81580930b323c842b18719043502767e6902f000a40c40218fa91e4a00ec0568467013a22b2056cf251f9a40bc28a903707be010c7d4803b000a40c48178483015a40cc0748e92817700148188019ac8603a400c40ad83a640bc002903101de1ea42a790390f6e23a440788bf22ee0f0c890409d9006201c873874d0a22576a04dc5c12b85019e157917280bb1d1c2ff4055884e40e2026c7f507b200c62f082ac80331d3440c86f2800b010c7d48005205a012400c80ef1d0e01347c68055091e1d5c1d6902f082e115c0358f25207200c415f8067207650dc1e18113091627ec93d80ad00b9019e247868122e6026a02ecf2522ee201c8bc874d01ce01f481192451e2d00c600c8055091e0eb420b8757205e0014816809700863ea4077811911a247cc81b84eb1fce3f3428a81050062292202ac005205a006404b80ef20660154792806501d2590c3a1877700ba019c8178497078a40e40af8fcd013a037408c8949037a074481b8fe7269a40ac23f8bf106ee034c0c2409d812e0064819805500ce) (ReplayFast.packedGroup 6 0x52c41b8829131a26444c1809f8b1e027c36f89fa8297022c04792910aae283a084c0bd0116023c5268a3b2a3228a42608c2f0a8a029c2ae883b0fb6503466140bd93de282449980bd029606d42bd81b50dba022c04491350212503418587d50fb244343c387d72a7623b2084c6dd226a022c044898d024a1f5c88e8108836b22c4a06830b0faa4434a9d88a482971b241b4829d279102f614e86dd0d92021c03080bd029622a205ed1370af6022c04481b5034202f43c241b58dba021c092891702970d641b385e8817b208488695190a3a021c7ff831f0d4e13a44b280bd122d0426a8c854b1306263408489908273160c97040a5937201c44de404980920004a9940498002029402485a3014d012632f80490de221fc529814b04522c02052c65f025e53cc0524049827207e42938a8b0272178429882ad0cbe0894a9f81b5009104e661781fd02720bca0fec00b027230ba0fcc1f9043e066408341f9833204bc01195330cbe052c2bd8c2e83ef0e1c17f866306e507a68d682bc83ab0d6c6c98b5900ea32020e1c31d185d06c60d88c2e838309549a183d0837f226c02140d581aa364a0dbc5d50c51065e00b966b11d207f20a4d0a1207e099c7a8412b8d921b741e3412390da44f41d941098a424e92078c76f125901ee03d81fb015b002c03d81f1020e006404ed35901d501ee12e8001015a047c09a807b1aea04a4084407b815a04d403d8001013a04a4a39409d813a1be4056811f00f6000407881971ae103c61bd831908e9027604e80ad023e0004006821f01e2042629386d309de30ba078c9e5098d0276056811f00f600042c987df0632196c04e800d1142087c0958108815b01ec00080ad01e214c42938d1f020e087c7178d7528e635c2078c0ad0a3a4b54078807b000230bc6618107043e05bc8c481490f92222437688a1088502b6056851d1c720f3c96a80f100f600040918053054a35c2091c07b0002048c0cbc5270293524c6c341239aea288c6b840ad8a3a1cfc2c492d501e201ec000800d1a9a087c3ef816f059a0dac0dd84cd099602b204ecd250a6206fa03dc09d03e201ea04ec123013a00040a486d30dda21fc42981970c1d052604e814902462a2c56a8a6e824702740918276829315dc6b64123813a01ec2948123029215dc4e5890d13d6131a091c123029300640a44123945a14ec45e84c6813b01c403dc07b00da01ec28e82dd014d01ee053851d2bf6029c0da86cd0ae2147400081b70b261cfc09a84bb0d6a1ae435e84cb099a140c61783cf002e048c04e81bf001a01eca9b8cc32b760c420dfd4fd1a4906de05381b5014e3534a9f88c302460f3c04e8d82836b15cc29885271a3e146c6b641b385f219ec34541b1a312330a0d7cc350002509a0d3c77306d9068e2e68b39045618dc9ba41978252509a0abc01902ad02960528106831f2f74686409b81fa026a0c5ca370be106160eb9304802f005c05340a186d602820c1c0191a4905be360867082d717441fc41679bc2328a098c2ff0c4604c20abd633029e125444c413183de04c20a8c21f0f4904c60a79633092a408409882e1029b079c06e413f95d6330a09ed5611e5502f61aa80bc827737144498151009904ce37c9478825b274c9c695e682571b442774129843e041a093c36705fe31040a74121974613645d9407180e2049c0d14071824201c4093c12126e219e4528407183a207ec2cf857f00e21ad42b38a3f071a036c0f884e082434dc42cf857f0e421c8c35a86790cf6159c51f81f509c1046e2b58133099e33b208ccbc30d1d045e6ea822b16e9045606583fd1469044e33c88bf0b4e23ba088c10d0469043e2e08962821b577c2fe4105a9721a2206accbb1aba2f146138b4900971744337401980321984365804b0b8e170c34891ab01aa4454154871281ab198402585c70d22170c26e404b80321984365804b0b8216ec1f786910d1249a493782a92bd9012e08786610d96035425984b10b8a0434088804b06de07441cd81130cce11e417388e9022a0dac1c684c315a61b9408289fd0da2045c95989c0822f23a436885d12566242c4bf892b06161bda082cd9314c2174408241158d9619841cd836f0032043c10f937b022a2b4c08b811914ce1ba44d3411991d2064c959411792fe22d44dd87a51255045647484c3141626bc09083928227198406a85c50d960444025839b00322c9434582a92629044633086cb2199035600186888097044c08881fb03d207c433087110b9212cc08684b109362c94087801923d60db411982a92a4e0a8c34592750096045447480dd11c603542f28b58822b051c665404b8046051c83d9083210a3fc40258555132e1002089c1fb03e2198400c81130d160aa41b64113821e1c442e484b303f6044459280190d0a002c33091eb04121cd2088c72102d207a41d280190e2217242598b250cc21ad435990a50bf6044402f868b07d600b445f410f821e171c9e84111855207c41b6410fa7a219842e1869101f653bc00c86cb244649a415492548033198400c854925bd006600c81e903f2198434488bf001a282a00cc1e903f207c433085c70b82171496e800d09621c8438e89370f6a1a14189809111d20062086c4ab0c260a52082c66703ea1c844a88a61134e12941b7827c82030f0c4b640ef9b262dc41fb8b4881d3)) (q (ReplayFast.packedGroup 6 0x38e4130401380c2597c83683af00d602140278fb123d6404c01b87ad1f3a506420c8753167a004c3fb908307b2058c439822302061cb205acc2f18ba070a059c5a50b4e0bea057c13f185d02ae6c98ca916462fec5348c60814b364c2f781670b1e023204fc6e51901023e000965a811b325c03a8b70811742143069072810f124c3df40619406018404f800125a6218444080a280c3022c04680a510fe1f4c030836f015d018604389fb014a21fc42f87d3013e01841c7800b0156352c047808d0169021e052887f0fa6021c47580b680c3018404f89ad02960bcc4b986d501660672030c0b3013e021c05e801900c2027c04588f711f24a54478406182960184059809f027200640c2819f0daa04220cfc0b3013e067600086ec830b027c59e88dd11f21b549674139813e26b41798061016634944b986d50272191447e414b813e008c05989ad0c4201ec9c589fa80c3018447341398dda027a030c9ad013e04e419286d505e6038c0a5800100c1052e04f89ad01c602cc11b800f000201c450d86eb0a5a291a09cc9ad013e038c084802300c20226503823680c3023c04486cb0c4a1984030920f09363e82084c0b3135a027c04382f312e602f6475895713f502de4a3940d133502ce0598986816b174432b40b390fe1f4ca068932815f0d8c4c340ab986a50344cf40a5813e0004051c07b0de1027e05e809f0146241404f80a311aa04e404f80a3014a246c94b87851042282405589090dc2245ca2289188157027c0518139014a246c94b8785221a2824a5e850f1672087c48b8e3112390296051809f141202ac05b80b3016a006448e82910a9224248ff830911aa27ec59c822b0c6e090436c85cd0f8e1f0442b87a110b21f2ca43882b04e2185c19786ff083e2004289824e8147028c09c8a09011602240529297033e067447c85770afa047c47b92e911d9029605181a111ba1e1488680a5043e52f446d40a58f0a443405181a111ba04e450488db0a1e52fc4768e3111f9028e09c808b0112023417580a305361c0c0cf87870fda4672051c7b30fd6467204fca09296e0294051808b011e022404f8941115624e425f82d2813f02bc04f80a50296049408481b51329052e5098d63029620cc94b41098116023c04481f8815f0294051808b011e2324460929110761f6ca0688b0813f029405180af0212027c0c288c90aea23020c2c5770afa284a084c9410aee22aa04fc08714121b7405785710a7a24dc2c680a50146027c45885771329027e504809f0116023ca0681b50fb2047c41c85950976157c4dc8a15021102be50486dd014a028c043808b011e022405785850a7a24dc2c681851076156c4648941132a50343ec8787033d061650480a3013e022c3c487db03fa0614a0688690522248a0c2c08b0112067c45840af8116023c05787850f02443488c81851412029405188c91282284c0928fff02130a444b740af814a028c0458089015e23244a087d7142502be50480a30116023c14881091156230445788a5252220dc8868b39015d0426045808f02120616948855d0982283a084ca09052220dc8868185127223b44b28b390211061604580890fae24ca057c019119d029605780a5124902be052809f12fa04e40c28a09015e029494b87850f121e1c886884f0fda3ffc2878393023e0dbca14858d2c36147496a898c830b01c44f740af814a01c46618a09014a02bc3708954815f04e4052898d252e04943c2882125ea2642052c0a30dfa029403888ab11961b1ca0687d50fb644340c288c1014e1c140d088af297a231410f8821097a147c3b493e10b96179c1e780af119d06869788a08830b028c05288ab036a047c9b08a08814b2824052818500e230bca8b81b4830b0294045808900e230bc0c28d62814b0294504808b0112023494b898f0f0245fca06836306de068449c92970f12213ca14858d127a147cb0d41a194121b8449140a58a9e2824051809f0116022405288b30af624a4a0687d90f0e1f5c0d0951713650616349940c8273028c45d40bd813e26b2051ca09013e07c405e86c90dba04e4aa88185035650a4b16823f035a028c23841ad87161c943ca41ab830a04e405e86dd0d92022c04681ab035a0d5c7f541ad8146559a0d5c6dd047d061636e80bd047e04e40c2861f285258b40eb8205071904e605e86dd0116023c0468139047e3fb209cc0bd0272061636481ab035a0a7438941398dba023c044808d047e3e5205ec08f0112023405e8139040206147ca8acb285258b476d95e0830b55441008139017a1b2410487950dba50a40c295808413080409c94592989080609c80bd01160224046820103b2077c5658f8528b2446a100c139017a561436e86c9159644949828563005e1afc2d48089011e02347ca80db094212741ff820113f50816044808d06ae3e4a100cf9f04aa3e3a05ec139017a022c047808d04020f2415395531fd908064ee89e90116023c948893310761f6ca06898683fb25f4a068928817b06b4970409f813e02f42a495188213006450d40bd813e042452f92d310ca1f6c05e41f9a52220cc3eb40bd817a2692084c01914a902f6a06894e813f02f4084809f141106d6963940c813f27a4a8c85450a960d6404f83592a32152c2a2814b10761f6ca0681b4813f052c41b8829127a24bc04f8938836b) (q (ReplayFast.packedGroup 6 0x578c22a81158d760ac409c410ba87e206c433886310fe028c5ed8d931b6630fc66785d1090d040e3308691094631a4377889a8203540c47540a5aaf61984ab080a481bf016406840c791d600d433080190d96178427892c90a9a14ac08080c7001a0004005928b1fee084c92990a121523d7c6e28901076a3cec06e909501be4fca063c0190cc2040401a854d11d613c4063871f0cf6040c9728e4504a1040e25187210b1a5504295943f014e13140df40c7aa820404295854d014e0dbc08180c702162264348410b85d252e472287e110da33cc1038c2682074c54adf4101818a455cadf40d58cce0d0406a40d182b61bfc3bc8c0680b31a6c18e8332806b00d40f09367098e00d633080590d22006401a808b1131029600581d480b300d433080192c26022c02c90e107c60bc4052854308b1029634280ff0e3e1c740ef82d90e024da42d440598cc2006401a808b0ade1a24339805901e24da4261819709cd022e33c8d1524c9016606880358dc60164372800b0d6658fc00c86612c2617f42f580350dc61b746c986e506b6484c08080050e2a01b6052808a806b1accb1f86e30cc2584c2f585fd021a1b7402c86e50016364c9b4942b034e00d4106835b2966136c08040598cc227b402c83e307c205bc35a86b30bfa042c036858128560c5c081928b0329042e33085fd0032433c0b8810a80db19840b786b30bfa1b8c372801901ae289c4f6805900da087c1f1913d0dba1b3c35a86cb251605d408a86890cce03540918177064d04564f6806d02ea364c06b8115227a55e40a9818502d223640804175800205d20c2c18502ee13f4b38839f0cfd06161e584f511320e6c33f416f8cc2016400c83e302dd04569b4811482df058c06080cf26d226d44d14163938a1a2c348867b19c5040e330948b0732180202cc66113da01642c084c9048e20147ae881080b301640b78103003219e44da862501ae04546714103803205bc33c811500b20e1c17d92e480b3061400c87210cc227b40b184f30206180c2fd80590bb221ba0b1c019022a131c00c80d71dea070433089ed030a1c84879806d02de19e42d481dd022a199c36593250322557410f928b22763fdc2fd834906a21ae439784ff0a3a151406a818b0002058a0c8c66123d6180a0c2c6610d6617ea0bac07b02c505be9fa86b30e3a1c7c1c393a10132006406b866121e61c0422f4163aae2056e2098aeb0e9e464206bc0d701b60e1433d837882af32f40698a9c8147008c051414b846e041a0a0c14f11b258ca09fcb33165a0124577413b82de1a54350917a80c301848984139abda1a7a046c08d1b2504c6113821882231b7436487cf0dbe0b6405f9521066a52dcab582528213405480b8179084a3c7205fc6dd272219cc5a0409bab1a55ac142406b80d6026c156957b1b0102d612493908137026c69080bf016a006408486b30dba4fd4b1f8dbb29be373caa495412a1e0f3c3518da28213449c6c040e98cba0c2c32340bfaaf6291205ac019036e198405a95612af6364c5ba835b00ea327205bd5270cc208749ae82f90d1502d6a9386612aca343409d409b813604c400c81150cc2559431280b51b32078c2a840b5898e02d400c81b7016e172c89380bd989a364c56f8dbb19b6368ca6f86d7024a18ec40e852e816f198436581112bc502d600c86b30dca1b74af1963f189a373c56f8c9d1b76087c6d183090815026e4e78d49183e23ac4728d45167a199c0ab8d471776012c65b406b816e026c05f800d183e02fc4e788eb1a8a1b4410f806a813702dc05f80bd000206dc05a8d991b3a15c4006821f026255c4074807b191e026c37840e98cc21b2c37293a10a7e57047fb82b0816b02dc05f86610262041c10f80bd00da06dc000807b016a0e5c7fb82b10de2323cab8809b90fe104c3e1809a816b02dc05f862500f61984ab28131136a041c10f80bd00da000425180e927421c8c647858d0de252ec43f87c3016903a605b80bf0c4a01ec3309565026226d408380e9241e02f40db800113461a1435986e527ea26fc2288453208a414c82e8fa71ebe0a2c01c81da82071984ab28625026226d42c5963f0d66268a05fc0bd000207bc6bd82f3140e01240e48b9115ee101c5f340bd83e2041c00c80bd01120bca05ec21f0032335c6258add1b6a0c2c05e8d9f0a4609ca05ec0190d9a16142bc40b7985a330405b80bd043e00346bd40bda3121f244448141033902de66080b700021bf46169533048a280410f8107179618c4053814106f502de0008c2d2a660504376887f0f86462410f810700162f2c3728dc5249258840fa409ba97a02fa035c0010dda21fc3e191891981013e092832302823fba01bc037051a0a4c74c40379cd20a2c73540218042098c137904480431d0482e401d84ce09bc3428fca802703d4042965f009e41b47d88013210a007483a802102ea420a010c1a902b63f7a00ec013210a0214027801d2cbe1eb40ba803720da3ec484184e31f3a056c7ef89270eda20348a68efd1fe207340c890df0a9e41ec1d8848508d1004e3d6965f010a0074010804f00263ec48368f9d0332066c0ba815b03a63fc48418fdf03223ed42a7907b246e41d420d850d1569004e042802100d6004c87590748027004c04d907e80d712742499075002641fa01bc085009e597c0ba81f12106) (ReplayFast.packedGroup 6 0x2a652186c10e0a1f6c000839d0772317a03cc07900da4ab41798099010a06249c8829f058201b49568079010a05f417980010e4601ec1b786eb198a21fc3e983b906c22fe2042c583023615a203cc14b00db015400e40598dae0d2a02bc057180d013600c8055001a087c00580a310fe1f0c0d880010162549c33281b327221b94a0e92650a3201b405680590716522402680d10e7a01e40798bab080a021400580ad015102de01280b10cca1b94a0e806d0716034407e807986024b92036c05500320a3a012c05501624e4403c805506b6002c05895270032538ca7c8d9304ae1ae435985d7000a1c8416382f103ae009403640b1914202dc065866503a602c4a7c8243056a1acc045873c8163074c06592e30cca06cc058809105561a445e185b88163074c05b80cb00aa006433282b901aa031c2d484930161031e06592e3018e015436585610d7e1b9436e807881ab199405b80cb05720c040e9805500321acc04585a9008e07fa065c0190cca1c441b580b701aa53e430186b90d66037c3c882b306021a1406b80cb0175037e33280d529f21acc00c87110d72488418081d301af022c6cb80d081ab1994154805506d6493c3484079801601e2063c665036627e402a86bb0d6e19940458fd7079e17f410f810d060e006401680cb0b524da402383eb003223a4450957b1b72262420680c7032602165758084818f254451082cb11a502ee345871f05a21c72054c0a310fa209c6588cc105de331c2cd8cbe814b18c4042cc0d00fe2a1a03ccd93043e484c1ad800500f20214640408da312055a042c24106122cecb048b3280f32fec1208b1280ef169ca0e401f97824d7400f916103d101be810814f2af2050202ad02100a90176372802300fd016e318803480af008c09d40218d2e462200ec067003a002c09c8101006a006402b807700ba016c1b78019003a02941e78661042204e40808067006a029c01080790f86207c9f08085017631945ce806f19150216120800506b604acabd8411183654c45db40798042017403b86d700b60dbc033801d00161984108813902021f343f380790482447c002835b025655ec2088b8d1a5a302a03cd3d3174634b4633402180ce007400580a5079e040400c8035014e008203bc067003a002c08093d31b25017600e8067020204e400593d300b901be175865d0fb901761ad808c80b7006401a8067020204e400e800b00ae02941e78085014e016c010d3d30041016e9e9800b06b6364c324800500de04841208bfb18ce194c63040578a3a4f441ad859100f2001200ec477018e1984ab2862500ce28d4052801d08a246ac0a6401d818e18943309565014a0f9405495e902024854033818b00ee0f3c0428139003200d405385dd003a16440108001001a3b9410f815a8043364c5b88b2316ca2e1c58983090df205aa00ec9b500ba00046c9801d0292182430690471e521a14010401d8002364c4da8079000a015c97e801d075218542868d7680af001402d805700020574328801d01aa185481e8fe92bd60d7480f40d58c1214340258be0803b3f3c7818609003a3f4a02ec05d00f601e409e90431f22001482086410a1a05747e840799b26059c120859d192d017651a81491ebe411484490a91f4e0084167803901c20bec03c81bd00b9031e01a943f00ee021409c810100ce198400c827b1a3e2cf4295854d0292035403180011b26309c5e28c710c1a181c3048227018d035603b8b3d014a021409c803501ad01de1c780a5010a04e408080350cc2006420b827b08ee14ac2a6886d237203f40f381ef01aa105c2a6886d0a5603a47af90451f4e037c01c80770d0a4172074c41711d2000445f8d9316f62dc407790a30c1640fa06fd0a1208a42c4077861116c22c440698a7281ab105c06a80d7a272580206ac0010c7a364a068c08b01ba22fc34582d90e3d029605286610bf61acc0458067003203444d181d114190346330860326ce17ec359801902c6006405280d70cc2180c2fd86b301164d9c89d80850202117425a8bc303a623ba052c6610c0617ec35993670116006406880a5113212d4089830e814b034433085fb0d66022c08080670032029444c40d18cc217ec359860326ce4b9404580f0818f1b5c18494bd0f8e1f0442c87cb0415021633080c70bf61acc04240c78cc243248d592e501ee0c14344867900ce28d40f38e44810b1b2c30185fb0d72494a033d2f102461b9433081390422019c1c58e0c80cf037c04286610dca022c6e280dd018e391403340c78cc2037c0748035018e44ec6ee80df01d2031c10f86611b8a041410886e500320a5c27880350a56029c36585f90a4a035468f80010da60342063c6611b8a041406f80850dca022caf19399018d03a647d80858272006c0609367010a0454af140df827200643728035047e037c0a980e90cc208bcab28db681d3037c00c9541006a1b9411f815311d6364c262943f1b8a029c3308043020a040c328805700b6042c2e880e906bd0416082868a8207037c00c80432a8200d4372823f02a623ac26286612aca50fc6e280a702060cf492a40df803200d4053800100f6028c450887f0f86003410f80de82a723a46dc84a520a504e63308bdd02023432091c1010cc2063c00c80350a9a048c3728661045e0d32091c1010cc200ac9b38d0d0c06)))) (q (q (ReplayFast.packedGroup 6 0x1c1c25981ff02aa06ec06840df80a21c2c38383ab01fa037c25780c703de0e844da40df83f6057cb148eb681b73aec72780cb01a6037c28485151d6e3ac4225912b01b5037e06580d30d921b3406f80e10a3a14ac0bd8417069e387c3d787430ed62df40d28e5e81c3034c06580df00a21b243668eb71d3e153422584511d7a3ac4757826f164d037e36586cd09660fa406dc00d1c023aba06cc3e9001a10d475740cb9c1203646f680db1c0a14240a280cb1bd5036e70480d91bda071c0698063082e112c2288dff1bfa145424492431006439caed967b1bd5018e36686c90d960fa40318dfc81b305746fc40d59d8e3b242128dfc81a701441d140cb82d237e2064c0c9019637c41318e66819709a444540c980a237dc735825f1d0502ae02886cb0e161c1c10680aa806f014401b8e1d1c320a2470d40c781fa223a059c491001a489c05440af80a2099c1328df681572cfc11b405f80be1b2c366964e815310fc21a8ecc81433b2c21b8ee2813302647848dfe813310742158dfc80f31b2c36486cd00c7012411d405180a2024400d809500564cc4af6809906a6006c04a802b01224cc4af686cb26b2038c04f405181f6028403c80ab0142018c36586c90e0e014411b86db1cea02bc06c80a90ec21b243838d932ac23b9a057c6ab0e0e0342055c0a100c61b245dc807900a255f492a91d729a237a46c9407980a201e2054c353013e079c17b406380c6028603d80011d7a05dc77140638d961aac38586c90e0e018c028830303f608dc53c86db011621744da80bb0ec21c84b258e710172391c73383290155018e03180f701fe1b2c36480511c5608dc36d80790172399c6f8826716b1018e0318bb90d56037416c82db0e3d018e5dc80db00c5027e36586c9046e0392046c0fb03fd01e636586c90dcd018e43b849f1c5500369e98d2b011a00340c186c100c617842fb80a310fe2234433400d9a5602340068d250bee028c43f885300f206bc10f81f1020d01e6695800d00f23492046c08d1a4a0036695800d00de34aa006c0a310fe1f0c0068cb114b23062046cd2b0bee028c43f85e100021b04031888d10ce029c0f989c880f32b5459e4059826a0bf2024c079014e01bc00080a310fe1f0c40f8059011a012404f8c35024a0dd418c409f80f2016403780a310fe029c334404980f2005402c806f014e027c37c8049050230d204fc079002a016403780a310fe029c36088670cb62b12046c05900de028c43f801500f2029c360809f02662b3a02cc01500b20136037804d00cd016603780a310fe005403c80a70d82023400a8079003a027c0508c2f0a5a0162050c09f000201ec069409f801e000403c801d1ac633d403d807e811b2ba437c949110cd01660078001185e2a4403f8c1480af2a7c094918880931bfc02b401580de0054024800d0462087c051887f0f8600746e280b10a325074932838b00b226248c4893480b31cf4044401580f2029c00a838b016a50742d3957100b230c4662830b004635946c58d8d28ee517202cc0a310fa21fc36088670cb634f46b48c351aea33242e68058802b01241b58137001e198c6e2801d013e0284064801503020dbc17480a311121fbc05480ad004602347f18b3504563032054c39119f9023605680a310fe1f0c4298023015246247f1808c8153028c44487ef072232ba04fc00f00920dac09b8079015a37140518887109621fc3e180a7003a087c8ad81b101121cf4932858d0b610226331836b2b520602024c6c100f2029c051887f00ce2d1425b8049148501e6044806f014621fc03c8dc5003a588400c836b026e07d203cc09f0046214c00c8071296a01e4360957110cd01e6a6c95a129b601e4a13409f8046006403886c109ae027c6a88866813f5364536833b178d004e0bc8012811301bc00c800f015a0222046c1af18290226083821f014621fc4298089035e30c2044c107043e028c43f87c30046023203cca6d0aea541200ec01d0dca01be007800a804b17342e88de6803b007436e8c36803b01bc36e86e5004a0072037c06f0dba363a037c06f0dba2d6436e86e31b2601e404484bd1ad5022636e8d7680f3093c37f81a280df1b7404f406d84ba18fa007c00f00aa01e2007c1ef001d009e88286f0802b1c84250871e801f07ec00a800f00da105c035806f05e60a7c0948026810b2e4c0d84027800201ec37580af10fe1f0c3e880851522009c602406f8112041a036c2d72c66198c0d98367026e07ac03740278e2e311200ac6210f9e28d433986330dc6041c16b915b06ce198c17f92a1175a07da007c06d002a07bc054800f004e1c542078106804f01ec054800100da4e841798027001e01c40598b93015d02ce03693a105e607bc03894f7002a01b49d082f3004e1bac443884b01524da4059858d0b5e128c3468a430cb24a8a054c1ef002a16340368071014e041c000821f00f2281c17980270c5621240574085a312500c62f407980da0b5a00ad2ad05e601b403880c700f205f42da8085014e0004083821f2cb6329c54c8283190e096c00a4079818e01e403692ad05e6290c000807101521aac367807b01aa041ca7b821f01964a8a06ac5830a2d02a606392ad05e601b403887210e3a0dbc0548679120e061a054c001020e53dc054821f0197596c12d8ca6818f4ab4179806d1861) (ReplayFast.packedGroup 6 0x2860008950813f000451c409d8002270a04dc001190102660008bd4811f000461b4087800235da042c0011a0502060008ac680ff00045bd407d8002240a03dc001124101e60008cca80df0004667406d8002269a035c0011665016e0008b5880a7000457e404d80022c4a024c001167500860008d94801f00040338a788017000404988e9028e269a000c04900de028c43f87c30002002c0078631010a07c4007c00b00de003c04e8106801f000403780a310fe1f0c09481b080030004005c04900b60132000c049004201ec037800f0002002c318805319f9015e2ed807701b9014e00580a310fe1f0c372807f00ae2a42010c053004201bc051887f0f86002c662818d179d014e01a80488043002c5a98b0700de028c43f87c300422ca2005c00b009201ac0078c0d0c62014c657400b80160e3c000804900d632fc31886d3020e02b410f93731991002e005806d00a704bc08386550145002e1c78001009201ac03d8053001630bc37280a480a7012403586fd186a30ac32d80710c62275c029406b80d601b62d1804880d717840a5404facaa2a4a01cc00d276a1a1425340298dba1b7c05f87cf272219cc17183350052013c487849d00710196039824680c71bec26085590dae4442002c005013500c6002803080c30014061405f800a149202ec00508050146002821a809f00140dc403f800a0fca01ec0050bbd00e600282d4806f00149374029800a5482013c00522e5008e00286be802b30bc5498c090e2e3122008c32d15ea109c21f8f3c80134f4c0088d810d82005402d86310012008c64c80a311020204ac4878b03e22152011cc2d004601ac6c086390022005431895331795008e0088d81002a168c00480111b020054318805b0046312c6898c9917ca374405187cf10fe22241b787c30fa61fbc1c895f319ad00266c08009004707bc008d3d31b022af40088023185a009c083821f009e3582013c027006e04bc051802310fe041c10f8c2d0f86214c7d5831d023e1a9415d8028806f009c01e8027003200e4051887f0f86009c083821f231200da01ec0191895009e9e9803d004e33e201ecd79198200f45468c4d004e002c035853100b900f601e821f1b0246243e48889004e028c005403d820e00fca85803d1462375432d8dda807f041c08b803da9c6364c6ed85d1017a00ee05b80348073009c004812f193100de00c8cd6804f009c0078d80804f4fa400893d31b0100466168107043e023c63b4009864a002a002c00902e60012004c00500a2002400880db08ae0e8a008cebd00121b2400686cd00223ac4213802680230024364800d0d9a00447578433004f153475b4011800a1b2c36691a680131b2c36486cd01a612cc0068ebd07d23abc00083d2800b009c35580090e0e034c259879f000a1c7c33d89f8800b002401380d309661e7c25a8493000a014438486cb0d561c2c36486cd0e0e1abc0ef8c6906e61ed42d480490ada5214019835b167e027a002c0050126009c00480510e0e1a4434584b505c2021a002c0110d5a1aac031862f0d9200146ff8df300f2382a002c00501a6024c0048027096a021c15f8e9708a212cc0ec8063082e0144365870b0d921b34383805f167e032401c91b9006e278457c8af315fa14b47544039807600e401e8e19273a38d2002c065004e0044031800900da1c6c0ec817d082e014401f807d2cc2116c04c80a11d1e3a44745847d058a018400281c502ca3922050c063004e105c36586ab0d621b2413182c303b60dfc143874b0f7a0bd41c780412ba6002a04cc0270022116c031800900da1c6c20b80511d4e3a947508e991d0611f416480611d3e07140b28e4c80fb00240ec802700da024c25a88be80f3183433a403f807600fc01c8e3f273a3882031c0510e0e1a2c1728a2f00120b94028870b0e0e02ac15a806311d227e2031ce7f0d961b2436680490db5004602880110012009c35586b10d921b3438386910d16382c8ea844b00c61c6c7028ded1bf602846f98351015e0ca458d40118012009c028870700f2034c222868b0e3600447608ea31ca6592407380a911d23c6474682e513f1004602887070d160264755801104da099c73581cb1d05004603c802700a2026472680090e0e1a2c38d8ea1007e105c03e87430ed645740508e8324f2004406640a984de037a04cc0d301320286028870701721a2a04cc0510e0e1a2c01384b50012026474a88e9076d026601f8027082e014436581db050e0264015801b047a1a7a04cc0510e0e1a2c01384b5076e002203cc0510746018e00481dd004e1c2435587070d5e12d425980d6804f01e4013800d00c610d40504079804e018c05980d2804f009c04c8e04804f00240138079013248e476540998012014478885bd0745009e00680090b1a1b2c36486cd07d202647a180a10862107c1e98ecf0b7a029c013811c8143003436586cd07d23d0c00486c901aa16f42a640098d961b340658009001a036405083e91e85028606c8009001a032c07080a90141038689580d281b305dc06c40df84c609a474a81cb1cfd002606c8177001101b602887070d15002606980df09661b24366806d00a21c1c34584af096a23a4004406d80da3b8a06fc6ab0e41036e3668eb70d9201b206cc0d30196036c06f86cb0d9a057c75b80d9039e03f438486ab0e16)) (q (ReplayFast.packedGroup 6 0x196c0008637001e29da000c65b0df651cc0008879107200541a2800f809201fca80806a801b4f4c061800b0012005c372800700060084013800d2742080c05e80a528e6030c05f863714ee04fc0bf8040801b005c9e9800f0186001c05f800b00121bec00180bd008615cc06480450c6e0132005c0171b8a1b9400380030be6002c264858126d200b4062801d0046004c17486851c8a0bec180803700ba0db400d83570dca103c26480bd0a361cfc00684f106560422011c01727a6019c023803a8027005c0059369005a004c33191e48027004c00b86e50016103c9b4802d003a199c2648051000e12d407980f90062008a009c0170dca371400584c9000e01740128581002601cc032856d09f60564728834702da1cea009c0170dca371400584c9000e01749b4802d018a103c0be803d00520d5c0be8581017e010428d82a11b7a18d400940298dea40140204025802e1b94005801d0b0217cc38d85b50f2e0694a09401d8016132400b86e526d201440168dc5000e1c7c05d86630cc2103c00e868f096a03cc07c80611b7a008eab68028803b005c372800b26d202ec33086630e1e1c7c01680c50b0213242f98dc5000e000c1748e4500c2006c1988023079a016401e400b802e1b942f98003014e002c32c8661088200ac01680c527a602bc00e82e90d060bec034871e803b002c3308017005600b49e98025003a1a3a012c007000612d407c800d20ae0fa42a68340803b002c330800727a602fc01280af002e00ac01686630e1a196437280030cce1a040198e51264a3b5c11c84cf0ada05f40178083003900be0178031008100ce0618003014e00cc1e780bd09f100ce39d802f08b2129c006402f81061532016c6e50be6371402b402b8cc2198c00b86e52ada009e01080c300f601b400c80a08017005c00593d300ce011c05b400b802e1b94005956d11d201b401080c3004e0282014c4df00a5002e00580170dca17cc6e28007000600aca0e85a7178600a4068402b802e1b9400380030bb631a4014c0f9001a415c1f483412ada1532005c0170dca17cc348800b01e1006e11b86f52ce604fc01080bd009a0a64029400b802e1b94015823f00ce1a4434485f3000e006c016841507e21cec014800b255a57b2005c71b25e205e4005402b8d221a2400b86e50be63714003802f012600ac00d802d012e095420a80330ad615b4058871b279e3ef41f88165005100ce3888583026e4f4c05b402f86021b942f985db00ee1cf200ec0070cf20072014c459007100762ee83fb0019005e00b86dd22264f1400b4019845a46243e387c110c645fc185812c802f001c05f808f00b601e404d801700ea0d6c02780992a621f1c3e088570f964a0431380c306de00d4010801d2706012a00bc09b00f2016c0478007017e000c508825904ae193c01780330e3e1c8c0108161003a0c5c0be90970262289431881ef1761001e00b87cf000e079418a40078ce6005c78989df002e19cc34780190056006c11e88e9019e03040488095002e1b8c00184b9000e449c03d4019802e1f3c05a8673046e006436f80bd0052046417182df200a4004010805304ea01aa014c019001a1b7c05e80c3046e404c321805a8033005c3e786e3272219cc347801900520d6c19a8b40803331a4abd835a802f1b8c00b912701460e9c01088eb05d202f401f401785d202d49c8801711d600642d2873d005202f4010803f811e026414c80788033006432c87cf002e23ac174836f000600fc08880090df602a4a35805e807f1b8c4e240198f9e4e4400b84e50ce61a2200bc6730006030406784b90d120064001801711d2198c33081110042030c05594728033033c00180c1097200b433990eb0d12243c3869618800701c4004959b010e13040018099011e028c00c80c30042173c37d959101d6026a001c0710012566c00180870982163401f80810032030c010865b28d613b403c4003ab36000cacd9391017e00fc03880b3011e006406180210cb60024a35941d010e026c260882280d30dbc02fd0c5010900468c380848007000c18081d1009e4c5c37280110032588406180210e7a01a4050806d004f1dec03e4011809e074400193170dca0ba41b78663011a0dac318802700221634047804f010a198c1ca87e70fda212c02f8cc300de02e49fb405f8fa61f0c8c48a1f2465004693280a30e79000e00881d1009e198c06680030196043c2e381690d6a429400e400380220cc419b80cd018e05cc0698663000603f425984b10b8e223c0068bc107da017c6d0847880071a3438d81770005031e1b5937d03da074433180c681a70064066c1d1009e198c34880fd03fe0dac9be84790d15004633180110d21032e1c6867b0d19031e3188027003a0ae416f818080230744027801101fa07fc1b5937d08f2277a008c143002203d425984b1018e47ac15986c301d900463318143096612c42e3868b001a11e4b2b8010809f07ec17f86630d22013c17f8663024e56fc3c780f30eb9032619c8a310c6e01aa027d6330cc60bfc348836705fe198c25a81ef003d0006000804e818700046c7401580020052012c0010049010e00080428083000402040bf8002364a05ec0010db502e600086508167000430240af80021312056c00114cd02ae0008a5681530004a8740a58002542a051c0011415) (q (ReplayFast.packedGroup 3 0x1b9431880051462087c36140118016000c0548017140e008400780c30cb651ac00486fb0021004e33180170dca022c00580030b51003e000800b0012005c03380b1283a0dbc009800f0141004e00b8067016250741c58dc50cc2087400086e5011202da007d37d064201b40a880ac8003002c00480170dca001c17480010cc24f4c03380b100aa022c05f8021060250742e8836f0bb6027403680a1013e0e4426086d70c761f92006c09900f20064047400180060004053800b00121bec00393d3017e0084061865b00b6023c11580c88003003400b86e50006281c31882e90016001cab68009017e030ca358021014a) (ReplayFast.packedGroup 2 0x5c372956d0002005c372800f004200340614001811e0004331868b001e51ac0108007017e17440058009002e000c008836f283a16340548013018a01e41858005003e02b40bf8063010d0016001800b0042000400b80790152003c061865b1b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33152 : (runProg 6 (evenMask 217) (s33152,get4 s33152 0) p33152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7502 u28 28),(R u1 Z3 1)⟩,⟨Z811,(R (R (R Z4538 u38 38) u102 102) u117 117),Z811,Z811⟩,⟨Z1789,(R (R Z5332 u90 90) u93 93),Z1789,Z1789⟩,⟨Z2611,Z6006,Z2611,Z2611⟩⟩,⟨⟨(R u76 Z178 76),Z3860,(R Z7763 u28 28),(R u76 Z178 76)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4931,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5462 u38 38) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2907 120),Z6398,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z387,(R Z4182 u84 84),Z387,Z387⟩,⟨(R u120 Z1224 120),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2187,(R (R (R Z5604 u38 38) u102 102) u117 117),Z2187,Z2187⟩,⟨(R u62 Z3182 62),(R Z6746 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z620,(R Z4374 u93 93),Z620,Z620⟩,⟨(R Z1579 u63 63),(R Z5181 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2380 126),(R (R Z5730 u38 38) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,Z6900,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7576 u116 116),(R u65 Z23 65)⟩,⟨Z866,Z4584,Z866,Z866⟩,⟨Z1823,(R Z5356 u90 90),Z1823,Z1823⟩,⟨Z2656,Z6070,Z2656,Z2656⟩⟩,⟨⟨Z287,Z3927,(R Z7828 u116 116),Z287⟩,⟨Z1105,Z4979,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5489,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2944 57),Z6498,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z446,Z4248,Z446,Z446⟩,⟨(R Z1312 u28 28),(R (R Z5098 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2244,(R (R Z5655 u38 38) u102 102),Z2244,Z2244⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6806,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4408 u93 93) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u80 Z1640 80),Z5216,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 Z2435 127),(R Z5764 u117 117),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3512,(R Z7025 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R Z7616 u116 116),(R u1 Z40 1)⟩,⟨Z926,Z4630,Z926,Z926⟩,⟨Z1839,(R (R Z5382 u90 90) u107 107),Z1839,Z1839⟩,⟨Z2681,Z6150,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),Z4083,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5006 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6570,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4283 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R (R Z5129 u84 84) u107 107),Z1384,Z1384⟩,⟨Z2282,(R Z5678 u107 107),Z2282,Z2282⟩,⟨Z3341,(R Z6844 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R Z4456 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5253,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2489 80),(R (R Z5798 u107 107) u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R Z7165 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3805,(R Z7734 u28 28),Z87⟩,⟨Z974,(R Z4716 u117 117),Z974,Z974⟩,⟨(R Z1869 u116 116),(R Z5429 u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6262,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4140 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5036,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,(R (R Z5573 u93 93) u117 117),Z2149,Z2149⟩,⟨(R u121 Z3048 121),(R Z6682 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4328 u38 38) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1470 u30 30),(R Z5152 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2322,(R (R Z5709 u38 38) u102 102),Z2322,Z2322⟩,⟨Z3390,(R Z6883 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1746,(R Z5283 u107 107),Z1746,Z1746⟩,⟨Z2560,Z5845,Z2560,Z2560⟩,⟨Z3611,Z7274,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3656,(R Z7520 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R (R Z4547 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,(R (R Z5338 u90 90) u93 93),Z1797,Z1797⟩,⟨Z2619,Z6018,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7792 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4942 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5468,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z6411 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4195,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5078 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z5611,Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6757,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z629,(R (R (R Z4380 u38 38) u93 93) u102 102),Z629,Z629⟩,⟨(R u127 Z1597 127),(R Z5193 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),(R (R Z5736 u38 38) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,Z6926,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7586 u116 116),(R u65 Z28 65)⟩,⟨Z877,(R Z4595 u107 107),Z877,Z877⟩,⟨Z1827,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1827,Z1827⟩,⟨(R Z2660 u116 116),Z6086,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),Z4055,(R Z7838 u116 116),(R Z296 u102 102)⟩,⟨Z1113,Z4985,Z1113,Z1113⟩,⟨(R Z2052 u38 38),Z5497,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2948 57),Z6518,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4263 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1358,Z1358⟩,⟨Z2250,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2250,Z2250⟩,⟨Z3318,Z6814,Z3318,Z3318⟩⟩,⟨⟨Z683,Z4422,Z683,Z683⟩,⟨(R u80 Z1649 80),(R (R Z5226 u93 93) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2449 u107 107),(R Z5770 u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z7097 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7641 u116 116),(R u1 Z44 1)⟩,⟨Z942,Z4654,Z942,Z942⟩,⟨Z1848,(R (R Z5388 u90 90) u107 107),Z1848,Z1848⟩,⟨Z2720,Z6182,Z2720,Z2720⟩⟩,⟨⟨(R u71 Z322 71),Z4091,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5012 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6610,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,(R Z4294 u90 90),Z519,Z519⟩,⟨Z1389,(R Z5136 u84 84),Z1389,Z1389⟩,⟨(R u76 Z2287 76),Z5685,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4474,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u128 128),(R Z5809 u107 107),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3570,(R Z7205 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R Z7744 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z4909 u84 84),Z982,Z982⟩,⟨(R Z1893 u38 38),(R (R Z5443 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2837,Z6354,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4148 u38 38) u84 84) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5043 u117 117),Z1182,Z1182⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨Z3071,(R Z6710 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4334 u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u126 Z1542 126),(R (R Z5158 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),(R (R (R Z5713 u38 38) u102 102) u117 117),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3417,Z6888,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z4523 u38 38) u102 102),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1759 u102 102),Z5292,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2570,Z5954,Z2570,Z2570⟩,⟨Z3616,Z7325,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z7528 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4558,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R (R Z5343 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,Z6030,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3874,Z7808,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,(R Z4946 u90 90),Z1086,Z1086⟩,⟨(R u71 Z2010 71),(R Z5474 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6430,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4211 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z5623 u107 107),Z2202,Z2202⟩,⟨(R u126 Z3209 126),Z6775,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z647,(R (R Z4387 u93 93) u107 107),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5200 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2406,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2406,Z2406⟩,⟨Z3493,(R Z6969 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨Z897,(R Z4602 u107 107),Z897,Z897⟩,⟨Z1831,(R (R (R Z5367 u38 38) u90 90) u102 102),Z1831,Z1831⟩,⟨(R Z2664 u116 116),Z6102,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4067 u93 93),(R Z7851 u116 116),(R u7 Z306 7)⟩,⟨Z1121,Z4995,Z1121,Z1121⟩,⟨(R u120 Z2064 120),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2953 121),(R Z6542 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R (R (R Z4270 u38 38) u90 90) u102 102),Z473,Z473⟩,⟨Z1368,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1368,Z1368⟩,⟨Z2259,Z5666,Z2259,Z2259⟩,⟨Z3323,Z6832,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z690 80),Z4430,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u1 Z1666 1),(R (R Z5236 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5777,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3530,(R (R Z7135 u28 28) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R Z7671 u116 116),(R u65 Z64 65)⟩,⟨Z961,(R Z4678 u117 117),Z961,Z961⟩,⟨Z1855,(R Z5398 u90 90),Z1855,Z1855⟩,⟨Z2740,Z6199,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R Z5552 u93 93) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6638,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,(R Z4308 u90 90),Z531,Z531⟩,⟨Z1393,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1393,Z1393⟩,⟨Z2300,Z5691,Z2300,Z2300⟩,⟨Z3373,Z6865,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4490,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1720,(R (R Z5263 u38 38) u102 102),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z5823,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7225 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R Z7750 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R Z4915 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5452,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6366,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4155 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1203,Z1203⟩,⟨Z2167,Z5593,Z2167,Z2167⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6729 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4340,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1554,(R (R Z5163 u84 84) u107 107),Z1554,Z1554⟩,⟨Z2348,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2348,Z2348⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z4528 u38 38) u102 102),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1763 u102 102),(R Z5308 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2581,Z5974,Z2581,Z2581⟩,⟨Z3620,(R (R Z7360 u28 28) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z7562 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4566,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R (R Z5352 u38 38) u90 90) u102 102),Z1819,Z1819⟩,⟨Z2638,Z6046,Z2638,Z2638⟩⟩,⟨⟨Z261,Z3878,(R Z7821 u116 116),Z261⟩,⟨(R Z1098 u30 30),Z4960,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2018 71),Z5482,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6450,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4219 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5093 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨(R u127 Z3256 127),Z6799,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z652,(R Z4398 u93 93),Z652,Z652⟩,⟨Z1634,Z5210,Z1634,Z1634⟩,⟨(R Z2426 u63 63),(R Z5755 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3501,(R Z6990 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7595 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z4616 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R (R Z5373 u90 90) u107 107),Z1835,Z1835⟩,⟨Z2674,Z6122,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4078 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,(R (R Z5002 u38 38) u102 102),Z1126,Z1126⟩,⟨(R Z2078 u102 102),(R Z5527 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2961 121),(R Z6555 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,(R Z4275 u90 90),Z484,Z484⟩,⟨Z1375,(R Z5122 u84 84),Z1375,Z1375⟩,⟨(R Z2268 u12 12),(R Z5673 u107 107),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3327,(R Z6839 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z696,Z4439,Z696,Z696⟩,⟨(R u1 Z1675 1),(R Z5249 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2482,(R (R Z5792 u107 107) u117 117),Z2482,Z2482⟩,⟨Z3546,Z7154,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,Z7714,(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z4694 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1865 u116 116),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2772,(R Z6226 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4126 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5025 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,(R (R Z5562 u93 93) u117 117),Z2141,Z2141⟩,⟨(R u57 Z3033 57),Z6658,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4322,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,(R Z5698 u117 117),Z2318,Z2318⟩,⟨Z3384,Z6874,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4508,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u38 38),Z5270,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2542 121),Z5830,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z7249 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3840,(R Z7755 u28 28),(R Z163 u12 12)⟩,⟨Z1046,(R Z4921 u90 90),Z1046,Z1046⟩,⟨Z1977,(R (R Z5457 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2859 120) 127),Z6382,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4163 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1212 120),(R Z5066 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2180,(R (R Z5600 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6741,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4362,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1565,(R Z5173 u84 84),Z1565,Z1565⟩,⟨(R u62 Z2360 62),(R (R Z5725 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z4534 u38 38) u102 102),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1779,(R Z5321 u90 90),Z1779,Z1779⟩,⟨Z2596,(R Z5990 u28 28),Z2596,Z2596⟩,⟨Z3637,(R Z7491 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7510 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5333 u90 90) u93 93),Z1790,Z1790⟩,⟨(R Z2612 u116 116),Z6010,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u76 Z185 76),Z3861,(R (R Z7764 u28 28) u116 116),(R u76 Z185 76)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4938 u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5464 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2908 120),Z6406,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4184 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R (R Z5075 u84 84) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2188,(R (R Z5606 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u62 Z3191 62),Z6751,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z621,(R Z4375 u93 93),Z621,Z621⟩,⟨(R u127 Z1586 127),(R (R Z5183 u84 84) u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2384 126),(R (R Z5732 u38 38) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R Z6907 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7578 u28 28),(R u65 Z25 65)⟩,⟨Z868,(R Z4590 u107 107),Z868,Z868⟩,⟨Z1824,(R Z5357 u90 90),Z1824,Z1824⟩,⟨Z2657,Z6074,Z2657,Z2657⟩⟩,⟨⟨Z290,(R Z4050 u84 84),Z7829,Z290⟩,⟨Z1107,(R (R Z4980 u38 38) u102 102),Z1107,Z1107⟩,⟨Z2030,Z5492,Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z6502,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z457,(R Z4255 u90 90),Z457,Z457⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5100 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2245,(R (R Z5656 u38 38) u102 102),Z2245,Z2245⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6807,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4414 u93 93),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1643,Z5220,Z1643,Z1643⟩,⟨(R u127 Z2437 127),Z5766,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7621 u116 116),(R u1 Z41 1)⟩,⟨Z935,Z4642,Z935,Z935⟩,⟨Z1842,(R (R Z5383 u90 90) u107 107),Z1842,Z1842⟩,⟨Z2682,Z6154,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z5007 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6586,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4288 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z5132 u84 84),Z1385,Z1385⟩,⟨(R u76 Z2283 76),Z5680,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4464,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5254 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2493 80),(R Z5800 u107 107),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3564,(R Z7168 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3806,(R (R Z7739 u28 28) u116 116),Z88⟩,⟨Z976,(R Z4904 u84 84),Z976,Z976⟩,⟨(R Z1870 u116 116),(R (R Z5432 u38 38) u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6274,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5038 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5577 u93 93) u117 117),Z2151,Z2151⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6694 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4330,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1471 u30 30),(R (R Z5153 u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2334,(R (R Z5710 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3412,Z6884,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1752,Z5285,Z1752,Z1752⟩,⟨Z2563,(R Z5848 u117 117),Z2563,Z2563⟩,⟨Z3613,(R Z7276 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7521,(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4548 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R Z5340 u90 90),Z1803,Z1803⟩,⟨Z2620,(R Z6022 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7798,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z4943 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5469 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6414,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4204,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,Z5612,Z2197,Z2197⟩,⟨(R u126 Z3206 126),Z6760,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,(R Z4382 u93 93),Z632,Z632⟩,⟨(R u127 Z1598 127),(R (R Z5194 u90 90) u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2396 u102 102),(R (R Z5738 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3465,(R Z6957 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7588 u28 28),(R u65 Z29 65)⟩,⟨Z879,(R Z4596 u107 107),Z879,Z879⟩,⟨Z1828,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z1828,Z1828⟩,⟨(R Z2661 u116 116),Z6090,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4059 u90 90),(R Z7840 u116 116),(R u7 Z302 7)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R (R Z2053 u38 38) u56 56),Z5501,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2949 121),(R Z6526 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4264 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5108 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,(R (R Z5661 u38 38) u102 102),Z2253,Z2253⟩,⟨Z3319,(R Z6816 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z686,(R (R Z4426 u38 38) u102 102),Z686,Z686⟩,⟨(R Z1654 u128 128),(R Z5229 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2454,Z5772,Z2454,Z2454⟩,⟨Z3524,Z7100,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7646 u28 28),(R u1 Z45 1)⟩,⟨Z943,Z4666,Z943,Z943⟩,⟨Z1849,(R Z5391 u90 90),Z1849,Z1849⟩,⟨Z2726,Z6183,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z324 71),Z4095,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5014,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6614,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4300 u90 90) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1390,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1390,Z1390⟩,⟨(R u76 Z2288 76),Z5687,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3357,Z6859,Z3357,Z3357⟩⟩,⟨⟨(R Z728 u16 16),(R Z4478 u107 107),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u65 Z1703 65),(R (R Z5260 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z5812 u107 107) u117 117),Z2507,Z2507⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R Z7745 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R (R Z4910 u38 38) u84 84) u102 102),Z983,Z983⟩,⟨(R Z1894 u38 38),(R Z5445 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2838,Z6358,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4150 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z2161,(R Z5589 u107 107),Z2161,Z2161⟩,⟨(R Z3092 u64 64),Z6713,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4336 u107 107),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5159 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),(R (R Z5715 u38 38) u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4524 u38 38) u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1760 u102 102),Z5296,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2572,Z5958,Z2572,Z2572⟩,⟨Z3617,(R Z7333 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R (R Z7529 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z5344 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2634,Z6031,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R Z7810 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z4950 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5475 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2933 57),Z6434,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4212 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z5626,Z2204,Z2204⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6793,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4390 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5201 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2408,(R (R Z5745 u38 38) u102 102),Z2408,Z2408⟩,⟨Z3495,(R Z6972 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R Z7592 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R Z4604 u107 107),Z909,Z909⟩,⟨Z1832,(R (R (R Z5368 u38 38) u90 90) u102 102),Z1832,Z1832⟩,⟨Z2668,Z6106,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),Z4071,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1123,Z4996,Z1123,Z1123⟩,⟨(R u120 Z2073 120),(R Z5522 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2955 121),(R Z6546 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4271 u38 38) u90 90) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,(R (R Z5113 u84 84) u93 93),Z1369,Z1369⟩,⟨(R Z2264 u12 12),Z5667,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z691 80),Z4431,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1668 1),Z5245,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5784 u117 117),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z7683 u116 116),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),Z4686,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,(R Z5401 u90 90),Z1857,Z1857⟩,⟨Z2741,Z6202,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),Z6639,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4314 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1426 76),(R (R (R Z5142 u38 38) u84 84) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2302,Z5693,Z2302,Z2302⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4494,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1726,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1726,Z1726⟩,⟨(R u57 Z2522 57),(R Z5824 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3591,Z7226,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7751 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5454 u38 38) u102 102),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6370,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4156 u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R Z5063 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,Z5596,Z2171,Z2171⟩,⟨(R (R Z3118 u116 116) u128 128),Z6731,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4347,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1558,(R Z5166 u84 84),Z1558,Z1558⟩,⟨(R u62 Z2351 62),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4529 u38 38) u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1764 u102 102),(R (R (R Z5316 u38 38) u90 90) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2582,Z5978,Z2582,Z2582⟩,⟨Z3632,(R Z7390 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7566 u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4567,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5353 u90 90),Z1820,Z1820⟩,⟨Z2639,Z6054,Z2639,Z2639⟩⟩,⟨⟨Z268,Z3879,Z7823,Z268⟩,⟨(R Z1100 u30 30),(R Z4966 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5484 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z6454 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5095 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2213,(R Z5648 u117 117),Z2213,Z2213⟩,⟨(R u127 Z3257 127),Z6802,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z657,(R Z4399 u93 93),Z657,Z657⟩,⟨(R u80 Z1635 80),(R (R Z5211 u38 38) u102 102),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2427 u63 63),(R Z5756 u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3503,(R Z6997 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4623,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,(R Z5375 u90 90),Z1836,Z1836⟩,⟨Z2675,(R Z6130 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4079 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1127,Z1127⟩,⟨Z2083,(R Z5530 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6558 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4278 u90 90) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5125 u84 84),Z1376,Z1376⟩,⟨Z2279,(R Z5674 u107 107),Z2279,Z2279⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z703,Z4440,Z703,Z703⟩,⟨(R u1 Z1677 1),Z5250,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2484 80),(R Z5794 u107 107),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3547,Z7155,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z7716 u116 116),(R u65 Z69 65)⟩,⟨Z969,Z4702,Z969,Z969⟩,⟨Z1866,(R Z5423 u93 93),Z1866,Z1866⟩,⟨(R u62 Z2777 62),Z6231,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5027 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2143,(R Z5564 u93 93),Z2143,Z2143⟩,⟨(R u57 Z3034 57),Z6674,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4325 u38 38) u102 102),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5148 u84 84) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2319,Z5700,Z2319,Z2319⟩,⟨Z3385,(R Z6876 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4514 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,Z5275,Z1736,Z1736⟩,⟨(R u121 Z2547 121),(R Z5833 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R (R Z7757 u28 28) u116 116),Z164⟩,⟨Z1049,(R (R Z4926 u38 38) u102 102),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5458 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6386,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4166 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u120 Z1217 120),(R Z5067 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2183,(R (R Z5601 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6743,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4370 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,(R Z5176 u84 84),Z1574,Z1574⟩,⟨(R u62 Z2364 62),(R (R Z5726 u38 38) u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4535 u38 38) u102 102),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1782,(R Z5325 u90 90),Z1782,Z1782⟩,⟨(R Z2607 u116 116),Z5994,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7512 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4540 u38 38) u102 102) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R (R Z5334 u90 90) u93 93),Z1791,Z1791⟩,⟨Z2613,Z6014,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),Z3862,(R (R Z7766 u28 28) u116 116),(R Z190 u84 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4939 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2914 120),(R Z6409 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4191 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R Z5076 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2191,(R Z5608 u107 107),Z2191,Z2191⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6753,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4378 u38 38) u93 93) u102 102),Z625,Z625⟩,⟨(R u127 Z1588 127),(R Z5185 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2386 126),(R (R Z5733 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z7581,(R u65 Z26 65)⟩,⟨Z873,(R Z4592 u107 107),Z873,Z873⟩,⟨Z1825,(R Z5358 u90 90),Z1825,Z1825⟩,⟨Z2658,Z6078,Z2658,Z2658⟩⟩,⟨⟨Z294,(R Z4051 u84 84),(R Z7830 u116 116),Z294⟩,⟨Z1110,Z4981,Z1110,Z1110⟩,⟨Z2035,Z5494,Z2035,Z2035⟩,⟨(R u57 Z2946 57),Z6506,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R (R Z4259 u90 90) u93 93),Z459,Z459⟩,⟨Z1341,(R (R Z5102 u84 84) u93 93),Z1341,Z1341⟩,⟨Z2247,(R (R Z5657 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6808 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4415 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1644 80),(R Z5223 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u127 Z2441 127),Z5768,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,(R Z7029 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R Z7628 u116 116),(R u1 Z42 1)⟩,⟨Z938,Z4644,Z938,Z938⟩,⟨Z1845,(R (R Z5384 u90 90) u107 107),Z1845,Z1845⟩,⟨Z2686,(R Z6162 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),(R Z4087 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5008 u38 38) u102 102) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6594 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4290 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,(R Z5133 u84 84),Z1387,Z1387⟩,⟨(R u76 Z2284 76),Z5682,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,(R (R Z6846 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4470 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5256,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2495 80),(R Z5802 u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3566,(R Z7170 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R Z7741 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,(R (R Z4905 u84 84) u90 90),Z977,Z977⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6278,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R (R Z5582 u93 93) u117 117),Z2154,Z2154⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6695 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4331,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),(R Z5155 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,(R (R Z5711 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3413,Z6885,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨Z2566,Z5855,Z2566,Z2566⟩,⟨Z3614,(R Z7288 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7524 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4554 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5341 u38 38) u90 90) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2623,Z6026,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7799,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4944 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5471,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6418,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R Z5618 u107 107),Z2198,Z2198⟩,⟨(R u126 Z3207 126),(R Z6762 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z638,(R Z4383 u93 93),Z638,Z638⟩,⟨(R Z1600 u93 93),(R Z5196 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2401,Z2401⟩,⟨Z3488,(R Z6961 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7589 u28 28),(R u65 Z30 65)⟩,⟨Z882,(R Z4598 u107 107),Z882,Z882⟩,⟨Z1829,(R (R (R Z5365 u38 38) u90 90) u102 102),Z1829,Z1829⟩,⟨(R Z2662 u116 116),(R Z6094 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4062,(R Z7844 u116 116),(R u7 Z304 7)⟩,⟨Z1115,(R (R Z4991 u38 38) u102 102),Z1115,Z1115⟩,⟨(R Z2055 u56 56),(R Z5504 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2951 121),(R Z6534 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4266 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),(R (R Z5109 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z5663 u107 107),Z2254,Z2254⟩,⟨Z3321,Z6818,Z3321,Z3321⟩⟩,⟨⟨Z687,(R (R Z4427 u38 38) u102 102),Z687,Z687⟩,⟨Z1659,(R (R Z5231 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2459,Z5774,Z2459,Z2459⟩,⟨Z3525,(R Z7132 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7648 u28 28),(R u65 Z62 65)⟩,⟨Z954,Z4667,Z954,Z954⟩,⟨Z1851,(R Z5395 u90 90),Z1851,Z1851⟩,⟨Z2729,Z6190,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z325 71),Z4096,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5015,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R (R Z5542 u93 93) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6622 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4306 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1391,Z1391⟩,⟨(R Z2289 u107 107),Z5688,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3359,(R Z6861 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4482,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5261 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z5819 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R Z4911 u84 84),Z986,Z986⟩,⟨Z1897,Z5447,Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R Z6362 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4151 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1194,(R Z5058 u84 84),Z1194,Z1194⟩,⟨Z2162,Z5591,Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),Z6724,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4338,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5160 u84 84) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2346 u125 125),(R (R (R Z5717 u38 38) u102 102) u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z6890,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z4526 u38 38) u102 102),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1761 u102 102),Z5298,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2576,Z5962,Z2576,Z2576⟩,⟨Z3618,Z7337,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R Z7550 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5346 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2635,Z6034,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3876,(R Z7813 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R (R Z4955 u38 38) u102 102),Z1092,Z1092⟩,⟨(R u71 Z2013 71),(R Z5476 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),(R Z6442 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4214,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z5633,Z2207,Z2207⟩,⟨(R u127 Z3254 127),Z6795,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4391 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5202 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2412,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2412,Z2412⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R Z7593 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4608 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z1833,Z1833⟩,⟨Z2669,Z6114,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),Z4072,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,Z4997,Z1124,Z1124⟩,⟨(R u120 Z2075 120),(R (R Z5523 u93 93) u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2956 121),(R Z6550 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4272 u38 38) u90 90) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1372,Z1372⟩,⟨(R Z2266 u12 12),(R Z5668 u117 117),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3325,(R Z6837 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z692 80),(R Z4434 u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1672 1),(R (R Z5247 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5790 u107 107),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3534,(R Z7150 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4687,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1859,(R Z5403 u90 90),Z1859,Z1859⟩,⟨Z2744,Z6214,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z329 71),(R Z4123 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5022 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R (R Z5557 u93 93) u107 107),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z6646 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4315 u93 93),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1427,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1427,Z1427⟩,⟨Z2310,(R Z5694 u117 117),Z2310,Z2310⟩,⟨Z3380,(R Z6867 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z4498 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R (R Z5266 u38 38) u102 102),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z5826,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z7228 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R (R Z7752 u28 28) u116 116),Z141⟩,⟨Z1032,(R (R Z4917 u84 84) u117 117),Z1032,Z1032⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 Z2857 120),Z6374,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4158 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1207 u56 56),(R (R Z5064 u84 84) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2173,(R (R Z5598 u38 38) u102 102),Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6738 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4350,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1559,(R Z5170 u84 84),Z1559,Z1559⟩,⟨(R u62 Z2354 62),(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4531 u38 38) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1765,(R Z5317 u90 90),Z1765,Z1765⟩,⟨Z2584,Z5982,Z2584,Z2584⟩,⟨Z3633,Z7489,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R Z7568 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4570,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z5354 u90 90) u107 107),Z1821,Z1821⟩,⟨Z2651,Z6058,Z2651,Z2651⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z7825 u116 116),(R Z269 u38 38)⟩,⟨(R Z1101 u30 30),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),Z5486,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2942 57),Z6478,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z436,Z4231,Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5096 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5653 u38 38) u102 102),Z2242,Z2242⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z6804 u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4402 u93 93),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1637,Z5212,Z1637,Z1637⟩,⟨Z2429,(R Z5759 u107 107),Z2429,Z2429⟩,⟨Z3505,(R (R Z6999 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z7598,(R u1 Z38 1)⟩,⟨(R Z915 u90 90),Z4624,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,(R Z5376 u90 90),Z1837,Z1837⟩,⟨Z2676,Z6134,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4080 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R (R Z5004 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R Z4279 u90 90) u107 107),Z493,Z493⟩,⟨Z1378,(R (R (R Z5127 u38 38) u84 84) u102 102),Z1378,Z1378⟩,⟨Z2280,(R Z5675 u107 107),Z2280,Z2280⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4443,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5251,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R Z5796 u107 107),Z2485,Z2485⟩,⟨Z3550,(R Z7156 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R Z7728 u116 116),(R u65 Z70 65)⟩,⟨Z971,Z4704,Z971,Z971⟩,⟨(R Z1867 u116 116),(R Z5424 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2781 62),Z6238,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4131 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R Z5570 u93 93),Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6675,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4326 u38 38) u102 102),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1461,(R Z5150 u84 84),Z1461,Z1461⟩,⟨Z2320,(R Z5703 u117 117),Z2320,Z2320⟩,⟨Z3386,Z6878,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4515 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5278 u107 107),Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z5838,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7251 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3858,(R Z7759 u28 28),(R Z165 u12 12)⟩,⟨(R Z1070 u93 93),Z4929,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1984 7),(R (R Z5459 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),Z6390,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4167 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨Z2185,(R (R Z5602 u38 38) u102 102),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6744,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,(R Z4371 u93 93),Z599,Z599⟩,⟨(R Z1576 u63 63),(R Z5178 u84 84),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u62 Z2367 62),(R (R Z5727 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4536 u38 38) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1787,(R (R Z5327 u90 90) u93 93),Z1787,Z1787⟩,⟨(R Z2608 u116 116),Z5998,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3642,(R Z7499 u116 116),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7518,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z4546 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1794,Z1794⟩,⟨Z2616,Z6015,Z2616,Z2616⟩⟩,⟨⟨Z194,Z3863,(R (R Z7768 u28 28) u116 116),Z194⟩,⟨Z1076,(R (R (R Z4941 u38 38) u90 90) u102 102),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2920 120),(R Z6410 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4192 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),Z1235,Z1235⟩,⟨Z2194,Z5610,Z2194,Z2194⟩,⟨(R u126 Z3204 126),(R Z6754 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z626,(R (R (R Z4379 u38 38) u93 93) u102 102),Z626,Z626⟩,⟨(R u127 Z1589 127),(R (R Z5188 u84 84) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2390 126),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z6922 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,Z7584,(R u65 Z27 65)⟩,⟨Z875,(R Z4594 u107 107),Z875,Z875⟩,⟨Z1826,(R Z5361 u90 90),Z1826,Z1826⟩,⟨Z2659,Z6082,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u102 102),Z4054,(R Z7835 u116 116),(R Z295 u102 102)⟩,⟨Z1112,(R Z4982 u107 107),Z1112,Z1112⟩,⟨Z2048,(R Z5495 u117 117),Z2048,Z2048⟩,⟨(R u57 Z2947 57),Z6514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4262 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1355,(R (R Z5103 u84 84) u93 93),Z1355,Z1355⟩,⟨Z2248,(R (R Z5658 u38 38) u102 102),Z2248,Z2248⟩,⟨Z3317,Z6811,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z680 80),(R Z4416 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1646 80),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u127 Z2443 127),Z5769,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3521,(R Z7032 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z7629,(R u1 Z43 1)⟩,⟨Z940,Z4651,Z940,Z940⟩,⟨Z1846,(R (R Z5385 u90 90) u107 107),Z1846,Z1846⟩,⟨(R Z2689 u56 56),Z6178,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4088 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5010 u38 38) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2105,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2105,Z2105⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6602,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4291 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,(R (R Z5134 u84 84) u117 117),Z1388,Z1388⟩,⟨(R u76 Z2286 76),(R Z5683 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4472 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R (R Z5258 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2498 80),(R Z5805 u107 107),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3568,(R Z7178 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R Z7743 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R Z4907 u84 84) u93 93),Z980,Z980⟩,⟨Z1885,Z5441,Z1885,Z1885⟩,⟨Z2825,Z6350,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R (R Z5587 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u121 Z3059 121),(R Z6702 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4332,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u126 Z1541 126),(R (R Z5157 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),(R (R Z5712 u38 38) u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,Z6887,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z4522 u38 38) u102 102),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1758,(R Z5288 u117 117),Z1758,Z1758⟩,⟨Z2567,(R Z5858 u117 117),Z2567,Z2567⟩,⟨Z3615,(R Z7322 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3665,(R Z7527 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4555 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5342 u90 90),Z1814,Z1814⟩,⟨Z2629,Z6029,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3873,(R Z7801 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R Z4945 u90 90),Z1083,Z1083⟩,⟨(R u71 Z2007 71),(R Z5473 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6422,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4210 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,(R Z5620 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3208 126),Z6772,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4386 u93 93) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1606,Z1606⟩,⟨Z2402,(R (R Z5741 u38 38) u102 102),Z2402,Z2402⟩,⟨Z3489,Z6965,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨Z887,(R Z4600 u107 107),Z887,Z887⟩,⟨Z1830,(R (R (R Z5366 u38 38) u90 90) u102 102),Z1830,Z1830⟩,⟨(R Z2663 u116 116),Z6098,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4063,(R Z7849 u116 116),(R u7 Z305 7)⟩,⟨Z1118,(R Z4993 u107 107),Z1118,Z1118⟩,⟨(R u120 Z2062 120),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2952 121),(R Z6538 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4267 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,Z5665,Z2256,Z2256⟩,⟨Z3322,(R Z6829 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4428 u38 38) u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R Z5233 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),(R Z5775 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3527,(R Z7133 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R (R Z7650 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z958,Z4674,Z958,Z958⟩,⟨Z1853,(R Z5397 u90 90),Z1853,Z1853⟩,⟨Z2735,(R Z6194 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z4099,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5017 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5549 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6634,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z525 76),(R Z4307 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1392,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1392,Z1392⟩,⟨Z2295,(R Z5689 u117 117),Z2295,Z2295⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4484,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1712,(R (R Z5262 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z5821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7220,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R Z7749 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R Z4912 u84 84) u107 107),Z989,Z989⟩,⟨(R Z1919 u102 102),Z5449,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6363 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4154 u84 84) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1199,(R (R Z5059 u84 84) u93 93),Z1199,Z1199⟩,⟨Z2164,Z5592,Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z6727,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4339,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R (R (R Z5718 u38 38) u102 102) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R Z6891 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z4527 u38 38) u102 102),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1762,Z5301,Z1762,Z1762⟩,⟨Z2579,Z5963,Z2579,Z2579⟩,⟨Z3619,(R Z7358 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7559 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4564,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5347 u90 90),Z1818,Z1818⟩,⟨Z2637,Z6038,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3877,Z7819,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R Z4957 u107 107),Z1095,Z1095⟩,⟨(R u71 Z2016 71),(R Z5479 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6446,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5092 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z5636,Z2210,Z2210⟩,⟨(R u127 Z3255 127),(R Z6796 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4392 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5206 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z5754 u107 107),Z2423,Z2423⟩,⟨Z3500,(R Z6980 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7594 u28 28),Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4614 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1834,(R (R (R Z5371 u38 38) u90 90) u102 102),Z1834,Z1834⟩,⟨Z2670,Z6118,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z310 7),Z4074,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨(R u120 Z2076 120),(R Z5524 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2957 121),(R Z6554 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4274 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1374,(R Z5121 u84 84),Z1374,Z1374⟩,⟨(R Z2267 u12 12),Z5670,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3326,Z6838,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z693 80),Z4438,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1674 1),Z5248,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5791 u107 107),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3545,Z7153,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R (R Z7695 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),Z4688,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1862,(R Z5406 u90 90),Z1862,Z1862⟩,⟨Z2745,Z6218,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z330 71),(R Z4124 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5023 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,(R Z5560 u93 93),Z2140,Z2140⟩,⟨(R u57 Z3032 57),Z6650,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4318,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨Z3382,(R Z6872 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4506,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u38 38),(R Z5268 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2541 121),(R Z5828 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R Z7248 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,(R Z7753 u28 28),(R Z162 u12 12)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨(R Z1923 u117 117),(R (R Z5456 u38 38) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2858 120),Z6378,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4159 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R Z5065 u84 84),Z1210,Z1210⟩,⟨Z2177,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2177,Z2177⟩,⟨(R Z3120 u128 128),Z6740,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4356 u117 117),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1564,(R Z5172 u84 84),Z1564,Z1564⟩,⟨(R u62 Z2358 62),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z4532 u38 38) u102 102),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1773,(R (R Z5318 u90 90) u107 107),Z1773,Z1773⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3635,Z7490,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7571,(R u65 Z22 65)⟩,⟨Z864,Z4582,Z864,Z864⟩,⟨Z1822,(R Z5355 u90 90),Z1822,Z1822⟩,⟨Z2655,(R Z6062 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z270 u38 38),(R Z3919 u93 93),Z7827,(R Z270 u38 38)⟩,⟨Z1103,(R Z4973 u93 93),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2943 57),(R Z6494 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2243,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2243,Z2243⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6805,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4407 u93 93) u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1638 80),(R Z5213 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 Z2430 127),Z5762,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3506,Z7016,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,Z7614,(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4626,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1838,(R Z5380 u90 90),Z1838,Z1838⟩,⟨Z2680,Z6138,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5005 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6566 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z512,(R (R Z4280 u90 90) u107 107),Z512,Z512⟩,⟨Z1381,(R Z5128 u84 84),Z1381,Z1381⟩,⟨(R u76 Z2281 76),(R (R Z5676 u107 107) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,(R Z6843 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),Z4446,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5252,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2487 80),(R Z5797 u107 107),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3551,(R Z7161 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R Z7732 u116 116),(R u65 Z71 65)⟩,⟨Z973,(R Z4715 u117 117),Z973,Z973⟩,⟨(R Z1868 u116 116),(R Z5425 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2790 62),(R Z6254 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R (R Z4134 u84 84) u93 93),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5034,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R Z5572 u93 93),Z2147,Z2147⟩,⟨(R u121 Z3046 121),Z6678,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4327 u38 38) u102 102),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1469 u30 30),(R Z5151 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2321,Z2321⟩,⟨Z3388,(R Z6879 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4516 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R Z5279 u107 107),Z1741,Z1741⟩,⟨(R Z2556 u117 117),Z5841,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3610,(R (R Z7255 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3859,(R (R Z7761 u28 28) u116 116),(R Z166 u12 12)⟩,⟨(R Z1072 u117 117),Z4930,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R (R (R Z5460 u38 38) u102 102) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),(R Z6394 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4170 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1223 120),(R (R Z5073 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,(R (R Z5603 u38 38) u102 102),Z2186,Z2186⟩,⟨(R u62 Z3181 62),Z6745,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,(R Z4372 u93 93),Z609,Z609⟩,⟨(R Z1577 u63 63),(R (R Z5179 u84 84) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2377 126),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z6899 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4537 u38 38) u102 102) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1788,(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),Z1788,Z1788⟩,⟨(R Z2610 u116 116),Z6002,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3644,Z7501,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33152 ok33152)
