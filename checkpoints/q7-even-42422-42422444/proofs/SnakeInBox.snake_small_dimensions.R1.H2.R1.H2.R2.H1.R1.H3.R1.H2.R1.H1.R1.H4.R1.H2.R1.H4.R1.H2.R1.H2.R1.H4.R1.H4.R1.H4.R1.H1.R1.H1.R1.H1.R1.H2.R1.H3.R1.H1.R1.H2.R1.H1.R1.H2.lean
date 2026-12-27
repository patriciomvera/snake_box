import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116560715481146) (lf 90117) (lf 90117)) (node (lf 11363716796102272647188) (lf 8486529204579442917448) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6241820749) (lf 3309867)) (node (node (lf 253969) (lf 4295393320) (lf 253969) (lf 253969)) (node (lf 4765294659) (lf 1117019159479009382) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 3342685)) (node (node (lf 1269787) (lf 9150539918246993887276) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 828753600833699860) (lf 1663051) (lf 1663051)) (lf 2007219) (lf 12482723851)) (node (node (lf 26940786663461) (lf 9371927874227233570870) (lf 26940786663461) (lf 26940786663461)) (lf 12544308438262509879316) (lf 14093884496544365527102) (lf 9150503878454858579992))) (node (node (node (lf 1597603) (lf 16643981376) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925142) (lf 9371954907919625748556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321435) (lf 3408183)) (node (node (lf 5570207763) (lf 126450682822696) (lf 5570207763) (lf 5570207763)) (node (lf 55530505150531) (lf 101166076616740) (lf 55530505150531) (lf 55530505150531)) (lf 57731139051561) (lf 3309929)) (node (node (lf 4228112407) (lf 900822184887795764) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 909828290536620064) (lf 42336231399437) (lf 42336231399437)) (lf 2040053) (lf 1026915279751708683)) (node (node (lf 12550774955) (lf 9371927876426256826426) (lf 12550774955) (lf 12550774955)) (lf 14967005383) (lf 3318163) (lf 15033172008))) (node (node (node (lf 10000375941) (lf 13691076684) (lf 10000375941) (lf 10000375941)) (node (lf 11585104749883086422042) (lf 8486529211176512684116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6778806339) (lf 3547567)) (node (node (lf 46732801122309) (lf 1144034160575987752) (lf 46732801122309) (lf 46732801122309)) (node (lf 125907571875973) (lf 855785093397463048) (lf 125907571875973) (lf 125907571875973)) (lf 7315693645) (lf 3391859)) (node (node (lf 11208532131) (lf 1035940071326974004) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 101166210482214) (lf 5302214727) (lf 5302214727)) (lf 17114783927) (lf 10200973336)) (node (node (lf 846773498580123788) (lf 1117009263874179136) (lf 846773498580123788) (lf 846773498580123788)) (lf 2039961) (lf 3244301) (lf 126455380754476))) (node (node (node (lf 79791760605869320014209030) (lf 125359358771296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 69823350956091) (lf 9371972930014716657754) (lf 69823350956091) (lf 69823350956091)) (lf 107598678076773038304034852) (lf 3178833)) (node (node (lf 18143619768341) (lf 7527109346167288709164) (lf 18143619768341) (lf 18143619768341)) (node (lf 1646665) (lf 828743704692031500) (lf 1646665) (lf 1646665)) (lf 17181819056) (lf 3473789)) (node (node (lf 88255274378863047984037892) (lf 1117018059967332404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107586579) (lf 12348883024) (lf 6107586579) (lf 6107586579)) (lf 2056411) (lf 1116976278524985368)) (node (node (lf 1369129474381381648) (lf 8043735289215570313288) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 104576584825608357357895706) (lf 3195163) (lf 17046683700)))) (node (node (node (node (lf 155659) (lf 126456320278586) (lf 155659) (lf 155659)) (node (lf 11437512784544503578662) (lf 9150620998433449492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832853197) (lf 3457325)) (node (node (lf 1140957193) (lf 837769590141796392) (lf 1140957193) (lf 1140957193)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (lf 1071983720075411622) (lf 3375457)) (node (node (lf 120409073868947) (lf 9371927868729675431980) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291179273090748661770) (lf 828753600967917590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603) (lf 14227767303)) (node (node (lf 57727649128487) (lf 9372062982216054931510) (lf 57727649128487) (lf 57727649128487)) (lf 117112149942421) (lf 9408965512754617893054) (lf 9150611964845915668504))) (node (node (node (lf 1409359877) (lf 119860189937736) (lf 1409359877) (lf 1409359877)) (node (lf 136901614297241) (lf 9371981929517390020684) (lf 136901614297241) (lf 136901614297241)) (lf 139653010940122) (lf 3391803)) (node (node (lf 10403094675) (lf 981894675969933352) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 5460866824533992112136) (lf 55531042086981) (lf 55531042086981)) (lf 13282196222757233557544) (lf 3441003)) (node (node (lf 53330676293663) (lf 116553870213172) (lf 53330676293663) (lf 53330676293663)) (node (lf 100344827939109294114947140) (lf 1071957877122252832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523817079) (lf 1026922976333217803)) (node (node (lf 26941055131685) (lf 1144016568390074426) (lf 26941055131685) (lf 26941055131685)) (lf 14966907031) (lf 3449251) (lf 16643981352))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (node (lf 105015911276715) (lf 1035944469642133588) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3162439)) (node (node (lf 83572884127876) (lf 1144039658134208552) (lf 83572884127876) (lf 83572884127876)) (node (lf 125908377182341) (lf 882780299124572168) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 3408249)) (node (node (lf 15235080355) (lf 1035944469373550644) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 101166479114282) (lf 7449862223) (lf 7449862223)) (lf 2039929) (lf 109961363914776)) (node (node (lf 1450151) (lf 1035953265466703936) (lf 1450151) (lf 1450151)) (lf 16711852185) (lf 3244303) (lf 12214255668))) (node (node (node (lf 109961364447364) (lf 139653010145376) (lf 109961364447364) (lf 109961364447364)) (node (lf 11732417495893935570974) (lf 1144034160576118874) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1099004218327990436) (lf 3277139)) (node (node (lf 1261025489527685140) (lf 7527172396562072010796) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 57729796874311) (lf 7453151215494289850380) (lf 57729796874311) (lf 57729796874311)) (lf 1007735) (lf 3383707)) (node (node (lf 125355869642914) (lf 136347495776308) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 891820485338775620) (lf 14295916739) (lf 14295916739)) (lf 1711434936395595868) (lf 819738699360550936)) (node (node (lf 3959857203) (lf 954873079279550536) (lf 3959857203) (lf 3959857203)) (lf 120410684874907) (lf 3195173) (lf 112162400469046)))) (node (node (node (node (lf 548883) (lf 13422362688) (lf 548883) (lf 548883)) (node (lf 105015777091751) (lf 9372062992111659581512) (lf 105015777091751) (lf 105015777091751)) (lf 1008927827197329612) (lf 3244337)) (node (node (lf 3288473609) (lf 1116992771199516712) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 1130494776270176282) (lf 13624729795) (lf 13624729795)) (lf 66527500755045) (lf 3514795)) (node (node (lf 119859250946194) (lf 1026915280154820652) (lf 119859250946194) (lf 119859250946194)) (node (lf 13691871426) (lf 855785094605422618) (lf 13691871426) (lf 13691871426)) (lf 1859795) (lf 15033171975)) (node (node (lf 57727112224777) (lf 8043681238323460374586) (lf 57727112224777) (lf 57727112224777)) (lf 9003002017000365523092) (lf 2105593) (lf 426024))) (node (node (node (lf 4630618117) (lf 13422641224) (lf 4630618117) (lf 4630618117)) (node (lf 136351858475160) (lf 8486484175180238897236) (lf 136351858475160) (lf 136351858475160)) (lf 1585320401457348688) (lf 3244351)) (node (node (lf 12013723795) (lf 1117004865827602472) (lf 12013723795) (lf 12013723795)) (node (lf 125907571876035) (lf 828750301493461000) (lf 125907571876035) (lf 125907571876035)) (lf 61030076604459) (lf 3342701)) (node (node (lf 15033704600) (lf 136347495432244) (lf 15033704600) (lf 15033704600)) (node (lf 120960038027460) (lf 828753601907441700) (lf 120960038027460) (lf 120960038027460)) (lf 8523800631) (lf 116555346771979)) (node (node (lf 11068532857727317475340) (lf 1026932871938015296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1745097) (lf 3178761) (lf 102266124582956))) (node (node (node (lf 319495) (lf 136353669906516) (lf 319495) (lf 319495)) (node (lf 9224227824150620029082) (lf 9372062998708729348180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876069) (lf 3293511)) (node (node (lf 116558434312324) (lf 1144050653250650152) (lf 116558434312324) (lf 116558434312324)) (node (lf 1630279) (lf 74773770665992) (lf 1630279) (lf 1630279)) (lf 1648378493627318350) (lf 3506553)) (node (node (lf 29139809902627) (lf 1008926169741606964) (lf 29139809902627) (lf 29139809902627)) (node (lf 101553310987325458780586000) (lf 909831590682116158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 206716307144808) (lf 126454038577176)) (node (node (lf 1564843) (lf 1144040757645852736) (lf 1564843) (lf 1564843)) (lf 1794139) (lf 3195157) (lf 13690830900))) (node (node (node (lf 352267) (lf 139653278580836) (lf 352267) (lf 352267)) (node (lf 17114325179) (lf 9150621011627589025888) (lf 17114325179) (lf 17114325179)) (lf 61029942616103) (lf 3490133)) (node (node (lf 10268893321) (lf 8265060173910305767468) (lf 10268893321) (lf 10268893321)) (node (lf 44535120437257) (lf 8781316788803793485836) (lf 44535120437257) (lf 44535120437257)) (lf 1007715) (lf 327687)) (node (node (lf 1368103) (lf 7822320307239519846454) (lf 1368103) (lf 1368103)) (lf 1728659) (lf 2105565) (lf 9371783742546483036184)) (node (node (lf 12550856883) (lf 8486484168583169130568) (lf 12550856883) (lf 12550856883)) (lf 9224362949183415074970) (lf 3211559) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 15033172032) (lf 1335429) (lf 1335429)) (node (lf 100617327796375) (lf 981896876067078220) (lf 100617327796375) (lf 100617327796375)) (lf 69825498701903) (lf 3424565)) (node (node (lf 5436219409) (lf 1026922976333217832) (lf 5436219409) (lf 5436219409)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (lf 66527500754985) (lf 3457381)) (node (node (lf 6375612447) (lf 1026920777309929524) (lf 6375612447) (lf 6375612447)) (node (lf 1679437) (lf 828753601639006240) (lf 1679437) (lf 1679437)) (lf 991349) (lf 868359)) (node (node (lf 10994520700901422022666) (lf 8412670162993851039802) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 1826967) (lf 3227907) (lf 13422362664))) (node (node (node (lf 9463472261) (lf 119860458373196) (lf 9463472261) (lf 9463472261)) (node (lf 32439015923739) (lf 8486511196778003169364) (lf 32439015923739) (lf 32439015923739)) (lf 1153045214564941984) (lf 3375425)) (node (node (lf 7748434236364146507923) (lf 1117009263874179112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111747322053) (lf 828752500516749320) (lf 117111747322053) (lf 117111747322053)) (lf 109412288176132714901618730) (lf 3309935)) (node (node (lf 1335331) (lf 1144024264971190324) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 855785095410728998) (lf 5436465227) (lf 5436465227)) (lf 2040055) (lf 1026943867054456843)) (node (node (lf 95119232770189) (lf 1008922871206674496) (lf 95119232770189) (lf 95119232770189)) (lf 2040033) (lf 3293449) (lf 116559775957036))) (node (node (node (lf 40134926082057) (lf 126458467762266) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107373) (lf 9150593986731289870426) (lf 12685107373) (lf 12685107373)) (lf 57731139018789) (lf 3244363)) (node (node (lf 12282175639) (lf 94565113954348) (lf 12282175639) (lf 12282175639)) (node (lf 12027736546106338197510) (lf 6051198665889813790732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2089199) (lf 3375485)) (node (node (lf 29139809902597) (lf 1035951066443415604) (lf 29139809902597) (lf 29139809902597)) (node (lf 1728595) (lf 107764488405060) (lf 1728595) (lf 1728595)) (lf 1007723) (lf 900803493189976088)) (node (node (lf 1958079) (lf 8412634141893413404744) (lf 1958079) (lf 1958079)) (lf 52232909905947) (lf 3277079) (lf 15301640244))) (node (node (node (lf 81000834017446539126980612) (lf 16643981418) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926223028272) (lf 9150621013826612281444) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526599) (lf 3440987)) (node (node (lf 101715631349897) (lf 9371864818334892130348) (lf 101715631349897) (lf 101715631349897)) (node (lf 110514274869385) (lf 891813890684928012) (lf 110514274869385) (lf 110514274869385)) (lf 811059) (lf 425995)) (node (node (lf 10847144912192639614982) (lf 954863183674900534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 51132995625029) (lf 69826438225983) (lf 8265042148516679974936)) (node (node (lf 12550824083) (lf 8412724213885960978504) (lf 12550824083) (lf 12550824083)) (lf 6241869909) (lf 3326247) (lf 139650191573046))))) (node (node (node (node (node (lf 155653) (lf 119859250413626) (lf 155653) (lf 155653)) (node (lf 1387172460461588500) (lf 1026930673317609544) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 12839366271999406669900) (lf 3326251)) (node (node (lf 647185) (lf 116553870114856) (lf 647185) (lf 647185)) (node (lf 5033730115) (lf 1144040757645885542) (lf 5033730115) (lf 5033730115)) (lf 135805189808295) (lf 3277151)) (node (node (lf 10404224882845061103626) (lf 8265123224305089069100) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 58829979623499) (lf 855785094202769428) (lf 58829979623499) (lf 58829979623499)) (lf 2056439) (lf 524299)) (node (node (lf 22542605918217) (lf 9150593966940080570422) (lf 22542605918217) (lf 22542605918217)) (lf 12544308434414017740820) (lf 9445881521099734106334) (lf 9371900836136794882072))) (node (node (node (lf 106663500726404) (lf 17046683712) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076626847213796245654) (lf 1026932872340865100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 140202833862875) (lf 3424567)) (node (node (lf 1812127763) (lf 136347495432232) (lf 1812127763) (lf 1812127763)) (node (lf 46734412161093) (lf 134702523793446) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 3342697)) (node (node (lf 6375596055) (lf 981886979388424244) (lf 6375596055) (lf 6375596055)) (node (lf 51132727140421) (lf 101165807829024) (lf 51132727140421) (lf 51132727140421)) (lf 2007269) (lf 94565113888779)) (node (node (lf 102815948431523) (lf 8412724206189379584058) (lf 102815948431523) (lf 102815948431523)) (lf 14967005335) (lf 3326211) (lf 15301640232))) (node (node (node (lf 11074117765) (lf 136353133035596) (lf 11074117765) (lf 11074117765)) (node (lf 105016045559987) (lf 1026937270387376212) (lf 105016045559987) (lf 105016045559987)) (lf 7181492323) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 1117015860944044072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377247941) (lf 891813890416492552) (lf 125908377247941) (lf 125908377247941)) (lf 7315693613) (lf 3424627)) (node (node (lf 11476967587) (lf 112157300195380) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 999900283486847014) (lf 6375989323) (lf 6375989323)) (lf 2023655) (lf 100065759117336)) (node (node (lf 846771849111306380) (lf 1144030862041055296) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101239497) (lf 3326221) (lf 11543593004))) (node (node (node (lf 10201669764) (lf 126458870415456) (lf 10201669764) (lf 10201669764)) (node (lf 69823350956087) (lf 9150621008329054142554) (lf 69823350956087) (lf 69823350956087)) (lf 125909316706469) (lf 3211601)) (node (node (lf 13745439023113) (lf 837764095804915756) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 7010429357724455305228) (lf 44535120453701) (lf 44535120453701)) (lf 2097328) (lf 3506557)) (node (node (lf 125905692565667) (lf 1144039658134208564) (lf 125905692565667) (lf 125905692565667)) (node (lf 12470404363979179180050) (lf 122058139566174) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2056379) (lf 774702705905336344)) (node (node (lf 1450157) (lf 8265096218100487585864) (lf 1450157) (lf 1450157)) (lf 104576584816600607743361050) (lf 3244315) (lf 102266795671606)))) (node (node (node (node (lf 286731) (lf 12483117114) (lf 286731) (lf 286731)) (node (lf 11437512784544503578646) (lf 9371981927318366765128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305045) (lf 3522861)) (node (node (lf 2214731789) (lf 100059853537320) (lf 2214731789) (lf 2214731789)) (node (lf 13624713411) (lf 666609718919331852) (lf 13624713411) (lf 13624713411)) (lf 1108012517094375590) (lf 3408225)) (node (node (lf 12483518610) (lf 8412724198492798189612) (lf 12483518610) (lf 12483518610)) (node (lf 99740291233317385788735498) (lf 855785094336987158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056419) (lf 14227767307)) (node (node (lf 57727112241161) (lf 1116994970222854202) (lf 57727112241161) (lf 57727112241161)) (lf 14832804037) (lf 17249067257) (lf 9371981900930087698456))) (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (node (lf 12416630936) (lf 1117004865827848268) (lf 12416630936) (lf 12416630936)) (lf 1843297) (lf 3440955)) (node (node (lf 12013707411) (lf 1026930672914726952) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 828739306377019400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61030211084363) (lf 3457387)) (node (node (lf 53330676293657) (lf 119852807749684) (lf 53330676293657) (lf 53330676293657)) (node (lf 100344827939109294114947084) (lf 891800692518862880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8121147495) (lf 102261695397899)) (node (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (lf 16577716375) (lf 3514795) (lf 17046683688))) (node (node (node (lf 13221798021) (lf 125358553464916) (lf 13221798021) (lf 13221798021)) (node (lf 105015911276699) (lf 9150621005030519259220) (lf 105015911276699) (lf 105015911276699)) (lf 15504007363) (lf 3211591)) (node (node (lf 116558434312338) (lf 1117019159478976552) (lf 116558434312338) (lf 116558434312338)) (node (lf 7822338331541218279556) (lf 882780300735184904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826438324327) (lf 3424633)) (node (node (lf 12013887651) (lf 116555346772020) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 855785096081817648) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583272) (lf 112160387203096)) (node (node (lf 1564849) (lf 125351439925312) (lf 1564849) (lf 1564849)) (lf 16711950537) (lf 3260687) (lf 12482723892))) (node (node (node (lf 13423018121) (lf 126459138850916) (lf 13423018121) (lf 13423018121)) (node (lf 11732696719070832541726) (lf 9372063002007264231514) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 134155788124324) (lf 3391829)) (node (node (lf 88520954929289) (lf 900814490588217388) (lf 88520954929289) (lf 88520954929289)) (node (lf 44535120453641) (lf 666609716033650700) (lf 44535120453641) (lf 44535120453641)) (lf 974947) (lf 3408255)) (node (node (lf 125355399856260) (lf 139646433312820) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916691) (lf 107759119499332) (lf 14295916691) (lf 14295916691)) (lf 2105595) (lf 9371765728147973521432)) (node (node (lf 3557187619) (lf 9150539933640156676168) (lf 3557187619) (lf 3557187619)) (lf 9224371956933029675210) (lf 3227941) (lf 116560447045686)))) (node (node (node (node (lf 548899) (lf 13690830912) (lf 548899) (lf 548899)) (node (lf 101717107859607) (lf 8412670172889455689804) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3309873)) (node (node (lf 5435957257) (lf 1144014369366392872) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 1130496975293464602) (lf 14161600707) (lf 14161600707)) (lf 57731273498697) (lf 3375461)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 14631403723) (lf 101165405372442) (lf 14631403723) (lf 14631403723)) (lf 1859763) (lf 15033171979)) (node (node (lf 57727649128457) (lf 8412616119798322495546) (lf 57727649128457) (lf 57727649128457)) (lf 1728711) (lf 2105569) (lf 12214255656))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 16644513944) (lf 9150566961834990714964) (lf 16644513944) (lf 16644513944)) (lf 1585320401457348640) (lf 3277119)) (node (node (lf 14161207443) (lf 1008922871206674472) (lf 14161207443) (lf 14161207443)) (node (lf 117111747289283) (lf 7305631303900850290696) (lf 117111747289283) (lf 117111747289283)) (lf 109412288176133265261609034) (lf 3211631)) (node (node (lf 1835169) (lf 918844280247222324) (lf 1835169) (lf 1835169)) (node (lf 112713499443340) (lf 101166076461092) (lf 112713499443340) (lf 112713499443340)) (lf 7986798647) (lf 1026940568519524363)) (node (node (lf 11068532859376786243596) (lf 112157300195392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 2040021) (lf 3211529) (lf 11543248940))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (node (lf 9224227824150619963546) (lf 8412724223781565628506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 55531981545509) (lf 3342663)) (node (node (lf 1237015) (lf 918828887084269612) (lf 1237015) (lf 1237015)) (node (lf 12027628456416746422278) (lf 5534689831825006821388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1648386740300070990) (lf 3539321)) (node (node (lf 55528894275619) (lf 119853881704500) (lf 55528894275619) (lf 55528894275619)) (node (lf 12396576851988690042896) (lf 999903583229689918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249018041) (lf 10201415704)) (node (node (lf 1958059) (lf 1144050653250650176) (lf 1958059) (lf 1958059)) (lf 52233044189211) (lf 3162391) (lf 14227767348))) (node (node (node (lf 614411) (lf 15435907174) (lf 614411) (lf 614411)) (node (lf 17114325175) (lf 9371981940512506298464) (lf 17114325175) (lf 17114325175)) (lf 57731273252903) (lf 3539285)) (node (node (lf 12416393367) (lf 8412634126500250615852) (lf 12416393367) (lf 12416393367)) (node (lf 57729259970569) (lf 828750301761896460) (lf 57729259970569) (lf 57729259970569)) (lf 1007699) (lf 327691)) (node (node (lf 56628540153895) (lf 9150485880549023481910) (lf 56628540153895) (lf 56628540153895)) (lf 14698569923) (lf 2105533) (lf 954846689523925016)) (node (node (lf 12282388643) (lf 981894677043822664) (lf 12282388643) (lf 12282388643)) (lf 9224371956382669815962) (lf 3227943) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 15301640256) (lf 1597573) (lf 1597573)) (node (lf 105015642742935) (lf 9371927886321861476428) (lf 105015642742935) (lf 105015642742935)) (lf 69825498701855) (lf 3473717)) (node (node (lf 1204243) (lf 102261695397928) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 101165808132128) (lf 1613893) (lf 1613893)) (lf 57731273269289) (lf 3506533)) (node (node (lf 2080595991) (lf 1035927976698888244) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 855785095008075808) (lf 44535388921925) (lf 44535388921925)) (lf 958565) (lf 868363)) (node (node (lf 10994736873683535806474) (lf 954865382698156090) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 2023623) (lf 3252619) (lf 13690830888))) (node (node (node (lf 10000343173) (lf 123158993305676) (lf 10000343173) (lf 10000343173)) (node (lf 11585104751532957909034) (lf 1008922871877861460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1859683) (lf 3408193)) (node (node (lf 1220629) (lf 1144030862041055272) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 828753600028393480) (lf 125907840344261) (lf 125907840344261)) (lf 7315742821) (lf 3342703)) (node (node (lf 2617548835) (lf 954875276826345524) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 882806693175001126) (lf 5436465223) (lf 5436465223)) (lf 16712130743) (lf 1144039658134208523)) (node (node (lf 97318390243469) (lf 1026937269984591936) (lf 97318390243469) (lf 97318390243469)) (lf 1843353) (lf 3326217) (lf 119858310889516))) (node (node (node (lf 79791760533807327459983364) (lf 14630600794) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12685099180) (lf 9371954915616207143002) (lf 12685099180) (lf 12685099180)) (lf 107598678076773038304280644) (lf 3391821)) (node (node (lf 12282159251) (lf 1116987273641361452) (lf 12282159251) (lf 12282159251)) (node (lf 15503794375) (lf 6124985642184786214924) (lf 15503794375) (lf 15503794375)) (lf 2097390) (lf 3391869)) (node (node (lf 55528894308389) (lf 1117015860944044084) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 108864000032838) (lf 6107603027) (lf 6107603027)) (lf 1007707) (lf 981868287690604568)) (node (node (lf 1450033) (lf 8486421118188385828936) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3293463) (lf 15435874356))) (node (node (node (lf 112711552835717) (lf 17046683754) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028256) (lf 9371981942711529554020) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526567) (lf 3473755)) (node (node (lf 10805780617) (lf 8412670155297269645356) (lf 10805780617) (lf 10805780617)) (node (lf 13490512009) (lf 101164465848332) (lf 13490512009) (lf 13490512009)) (lf 679987) (lf 12214255623)) (node (node (lf 127005875298467) (lf 9150539923744552026166) (lf 127005875298467) (lf 127005875298467)) (lf 51132995624981) (lf 14093884496544902529118) (lf 8412616101106624823320)) (node (node (lf 837769598262853778) (lf 8486511190180933402696) (lf 837769598262853778) (lf 837769598262853778)) (lf 6241869901) (lf 3195179) (lf 12482773050))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (lf 15101305051) (lf 3375405)) (node (node (lf 647199) (lf 136347495333928) (lf 647199) (lf 647199)) (node (lf 5570601027) (lf 1144050653250650218) (lf 5570601027) (lf 5570601027)) (lf 1108016365720846534) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 8412697176895033917484) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 58829979639883) (lf 101165002719252) (lf 58829979639883) (lf 58829979639883)) (lf 2023651) (lf 13422362635)) (node (node (lf 57727112241189) (lf 1026920777712959542) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726246480931749908) (lf 9445881521099734106302) (lf 9150566928849641881624))) (node (node (node (lf 1089541) (lf 112163608428616) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651826838) (lf 9150611993433217990732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114603743) (lf 3522871)) (node (node (lf 5570256915) (lf 918844280247222312) (lf 5570256915) (lf 5570256915)) (node (lf 55530505183301) (lf 138001058676774) (lf 55530505183301) (lf 55530505183301)) (lf 13282128667113555558440) (lf 3359083)) (node (node (lf 6375858207) (lf 1026922976333217844) (lf 6375858207) (lf 6375858207)) (node (lf 59928820162629) (lf 999900283084193824) (lf 59928820162629) (lf 59928820162629)) (lf 2007253) (lf 102258474123275)) (node (node (lf 102266125508770) (lf 9371981919621785370682) (lf 102266125508770) (lf 102266125508770)) (lf 14161600663) (lf 3350935) (lf 15435874344))) (node (node (node (lf 13221601413) (lf 139651667968076) (lf 13221601413) (lf 13221601413)) (node (lf 105016045559963) (lf 9150611997831264501844) (lf 105016045559963) (lf 105016045559963)) (lf 15504023779) (lf 3195205)) (node (node (lf 117108257235091) (lf 1035953265466703912) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111747289221) (lf 101164197412872) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005) (lf 3252619)) (node (node (lf 12013838499) (lf 1008922871206674484) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 101166210678822) (lf 7449731147) (lf 7449731147)) (lf 16577781943) (lf 102264782405656)) (node (node (lf 846773498580074636) (lf 1144034160575987776) (lf 846773498580074636) (lf 846773498580074636)) (lf 15101239449) (lf 3162383) (lf 136350985551916))) (node (node (node (lf 109961364447364) (lf 15033253984) (lf 109961364447364) (lf 109961364447364)) (node (lf 69823350956063) (lf 9371981937213971415130) (lf 69823350956063) (lf 69823350956063)) (lf 134155788370116) (lf 3244369)) (node (node (lf 18143619768329) (lf 9371783753541599313964) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259987013) (lf 7231790286609372577804) (lf 57729259987013) (lf 57729259987013)) (lf 958563) (lf 3539325)) (node (node (lf 125905692565637) (lf 126450951569460) (lf 125905692565637) (lf 125905692565637)) (node (lf 1745107) (lf 130854232637544) (lf 1745107) (lf 1745107)) (lf 1007725) (lf 900803493190074392)) (node (node (lf 1466419) (lf 8412670170690432434248) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 3277083) (lf 12214337590)))) (node (node (node (node (lf 548875) (lf 136351925076026) (lf 548875) (lf 548875)) (node (lf 11437512780695877238806) (lf 1117002666804592712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101305037) (lf 3178801)) (node (node (lf 5435957261) (lf 954863182198259752) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (lf 1108016365720617126) (lf 3440993)) (node (node (lf 14631002258) (lf 1008900881645305900) (lf 14631002258) (lf 14631002258)) (node (lf 120410282221763) (lf 828750302701420570) (lf 120410282221763) (lf 120410282221763)) (lf 2056403) (lf 14630469639)) (node (node (lf 26940786647049) (lf 7527172404258653405242) (lf 26940786647049) (lf 26940786647049)) (lf 14832803989) (lf 2105599) (lf 1116976278525526040))) (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (node (lf 16644513974) (lf 1144026463994724428) (lf 16644513974) (lf 16644513974)) (lf 53332690051105) (lf 3473723)) (node (node (lf 14161191059) (lf 1035937872303685672) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 828743704423596040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030211084331) (lf 3506539)) (node (node (lf 53330676293649) (lf 123151745286196) (lf 53330676293649) (lf 53330676293649)) (node (lf 100344827939107644646129676) (lf 891800694129475616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121147447) (lf 1026932871938015243)) (node (node (lf 59926672416805) (lf 954873077803057216) (lf 59926672416805) (lf 59926672416805)) (lf 1108007568218308758) (lf 3547567) (lf 11543150636))) (node (node (node (lf 73735) (lf 126458065109076) (lf 73735) (lf 73735)) (node (lf 105015911211163) (lf 9371981933915436531796) (lf 105015911211163) (lf 105015911211163)) (lf 15504007331) (lf 3227975)) (node (node (lf 954846693886673028) (lf 1144040757645852712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412634141899923931268) (lf 891787498379329544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324303) (lf 3449251)) (node (node (lf 15235113123) (lf 1117009263874179124) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 101166881767472) (lf 53331750395977) (lf 53331750395977)) (lf 1693419988264583272) (lf 123155503644696)) (node (node (lf 1958065) (lf 1117018059967332416) (lf 1958065) (lf 1958065)) (lf 16711950489) (lf 3293455) (lf 524340))) (node (node (node (lf 106507) (lf 15301689444) (lf 106507) (lf 106507)) (node (lf 12819325111) (lf 9150612004428334268512) (lf 12819325111) (lf 12819325111)) (lf 1892455) (lf 3424597)) (node (node (lf 101715631349911) (lf 7822338316140471222316) (lf 101715631349911) (lf 101715631349911)) (node (lf 57729259986953) (lf 8191020978444014092300) (lf 57729259986953) (lf 57729259986953)) (lf 974931) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 9150422830154240180278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1794259) (lf 108858631127110) (lf 1794259) (lf 1794259)) (lf 2056413) (lf 837753097870065688)) (node (node (lf 3557187603) (lf 9371900862525073948744) (lf 3557187603) (lf 3557187603)) (lf 9224371956933029675162) (lf 3309861) (lf 119858981978166)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642841255) (lf 954875278302806092) (lf 105015642841255) (lf 105015642841255)) (lf 53332690034767) (lf 3375413)) (node (node (lf 3288604689) (lf 102258876825640) (lf 3288604689) (lf 3288604689)) (node (lf 15235342531) (lf 1130512368456482842) (lf 15235342531) (lf 15235342531)) (lf 57731273498665) (lf 3391845)) (node (node (lf 2214846487) (lf 1116987273641803820) (lf 2214846487) (lf 2214846487)) (node (lf 119860459299010) (lf 828752502127362080) (lf 119860459299010) (lf 119860459299010)) (lf 1728691) (lf 15301640203)) (node (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (lf 1728663) (lf 3187075) (lf 12482723880))) (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 9371927890719907987540) (lf 1531963) (lf 1531963)) (lf 1585320401323032608) (lf 3309887)) (node (node (lf 12013756563) (lf 1026937269984591912) (lf 12013756563) (lf 12013756563)) (node (lf 125907840311491) (lf 720650712538939400) (lf 125907840311491) (lf 125907840311491)) (lf 109412288176133265261609002) (lf 3260783)) (node (node (lf 15033704600) (lf 954873077803057204) (lf 15033704600) (lf 15033704600)) (node (lf 120960038027404) (lf 828755801064947750) (lf 120960038027404) (lf 120960038027404)) (lf 17114800375) (lf 119853881704459)) (node (node (lf 103915728511147) (lf 1117004865827602496) (lf 103915728511147) (lf 103915728511147)) (lf 1745049) (lf 3227913) (lf 109962706092076))) (node (node (node (lf 1122313) (lf 123159932829786) (lf 1122313) (lf 1122313)) (node (lf 9224218816401005428890) (lf 8486511200076538052698) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 59930430971973) (lf 3162443)) (node (node (lf 10256524826167014998022) (lf 954857684640104492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 98531217785703672605851654) (lf 5682263784414951669772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114718439) (lf 3187075)) (node (node (lf 29140078370853) (lf 1117012562409111604) (lf 29140078370853) (lf 29140078370853)) (node (lf 12396644407632502292496) (lf 104465953521726) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1153058410315284664) (lf 136349643374616)) (node (node (lf 1564839) (lf 7822338331533634011208) (lf 1564839) (lf 1564839)) (lf 51133398278219) (lf 3211543) (lf 14630469684))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (node (lf 139650796044470) (lf 1144037459111002208) (lf 139650796044470) (lf 139650796044470)) (lf 61029808136231) (lf 3359067)) (node (node (lf 10805780629) (lf 918828889097732140) (lf 10805780629) (lf 10805780629)) (node (lf 57729796874249) (lf 828753600296828940) (lf 57729796874249) (lf 57729796874249)) (lf 1007667) (lf 11543085063)) (node (node (lf 10846928731713944436742) (lf 9371846809433940754486) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 14698569875) (lf 1810621) (lf 1143997876692058136)) (node (node (lf 12282388627) (lf 9150566955237920948296) (lf 12282388627) (lf 12282388627)) (lf 1810525) (lf 3260711) (lf 12214681654)))) (node (node (node (node (lf 1335443) (lf 15435874368) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 8486511192379956658252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12913153249393756454942) (lf 3522869)) (node (node (lf 1543675923) (lf 116553870213160) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 101165808181280) (lf 46734143692867) (lf 46734143692867)) (lf 66527500738633) (lf 3539301)) (node (node (lf 4228112411) (lf 100062672109620) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 882806692772347936) (lf 44535388921869) (lf 44535388921869)) (lf 958549) (lf 16643981323)) (node (node (lf 10994736881380184383498) (lf 9371900854828492554298) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1630359) (lf 3260675) (lf 14227767336))) (node (node (node (lf 11074084997) (lf 125358016593996) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532957909018) (lf 9150593983432754987092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6913040483) (lf 3440961)) (node (node (lf 46732801122323) (lf 1008926169741606952) (lf 46732801122323) (lf 46732801122323)) (node (lf 112713432342661) (lf 828755799051681800) (lf 112713432342661) (lf 112713432342661)) (lf 7315742797) (lf 3482023)) (node (node (lf 2885984291) (lf 1008918473160097844) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 891813892429758502) (lf 6376005711) (lf 6376005711)) (lf 17114783975) (lf 10200875032)) (node (node (lf 103915728511117) (lf 1035944469373550656) (lf 103915728511117) (lf 103915728511117)) (lf 2040009) (lf 3178765) (lf 123156845821996))) (node (node (node (lf 79791760605864921497911300) (lf 136354072559706) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564735) (lf 1026940568922259546) (lf 1564735) (lf 1564735)) (lf 107598678076773038304280612) (lf 3457357)) (node (node (lf 100065759912082) (lf 8412535047308448284716) (lf 100065759912082) (lf 100065759912082)) (node (lf 15503777987) (lf 6272559594774731063308) (lf 15503777987) (lf 15503777987)) (lf 17181819056) (lf 3416479)) (node (node (lf 55528894341157) (lf 1144037459110920244) (lf 55528894341157) (lf 55528894341157)) (node (lf 5704933443) (lf 1071965575314260038) (lf 5704933443) (lf 5704933443)) (lf 1007675) (lf 1008889885857480728)) (node (node (lf 35737416605737) (lf 918844282260521032) (lf 35737416605737) (lf 35737416605737)) (lf 104576584825608357357961290) (lf 3326231) (lf 868404))) (node (node (node (lf 11543879812) (lf 139654620758136) (lf 11543879812) (lf 11543879812)) (node (lf 175926222913568) (lf 1117018059967381604) (lf 175926222913568) (lf 175926222913568)) (lf 127008828350631) (lf 3490139)) (node (node (lf 12416458905) (lf 8486457131592242069548) (lf 12416458905) (lf 12416458905)) (node (lf 13490495625) (lf 828744804740546580) (lf 13490495625) (lf 13490495625)) (lf 111830139851395718072385586) (lf 12214255627)) (node (node (lf 15503646887) (lf 9371900852629469298742) (lf 15503646887) (lf 15503646887)) (lf 51132995510293) (lf 14093884496544902529086) (lf 9150485864056349065240)) (node (node (lf 1387172460461703204) (lf 9150593976835685220424) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 6510321749) (lf 3244331) (lf 109963645616186))))) (node (node (node (node (node (lf 548869) (lf 125356808634426) (lf 548869) (lf 548869)) (node (lf 34638307581975) (lf 9371972920119112007752) (lf 34638307581975) (lf 34638307581975)) (lf 14832853205) (lf 3440941)) (node (node (lf 9961593097067841011718) (lf 139646432870440) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 5033746499) (lf 666609718516678668) (lf 5033746499) (lf 5033746499)) (lf 1108016365720846502) (lf 3342687)) (node (node (lf 85232590957989897410068490) (lf 981879283881033772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99739700883462732043010058) (lf 828750302432985110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635) (lf 13690830859)) (node (node (lf 26940786663433) (lf 9371981917422762115126) (lf 26940786663433) (lf 26940786663433)) (lf 12544308438262509764628) (lf 9445881521099733975230) (lf 9150593950447406153752))) (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 9371972922318135263308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17114587355) (lf 3359035)) (node (node (lf 10134659219) (lf 954873077803057192) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 16845832296) (lf 55531042054213) (lf 55531042054213)) (lf 13282196222757367775272) (lf 3391851)) (node (node (lf 1318945) (lf 102261695397940) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 101165808025632) (lf 44535388872717) (lf 44535388872717)) (lf 2023543) (lf 119852807651339)) (node (node (lf 1417261) (lf 1116994970223198266) (lf 1417261) (lf 1417261)) (lf 16577716423) (lf 3416479) (lf 868392))) (node (node (node (lf 11074183301) (lf 119860995244116) (lf 11074183301) (lf 11074183301)) (node (lf 103916399648923) (lf 9371972926716181774420) (lf 103916399648923) (lf 103916399648923)) (lf 15369789635) (lf 3342661)) (node (node (lf 117108257235077) (lf 1117018059967332392) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311429) (lf 7305793433487435923464) (lf 125907840311429) (lf 125907840311429)) (lf 13429720636300764741676) (lf 3375481)) (node (node (lf 15235063971) (lf 1026937269984591924) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1071957877524906022) (lf 7449731143) (lf 7449731143)) (lf 2023607) (lf 10201071640)) (node (node (lf 1450155) (lf 1117015860944044096) (lf 1450155) (lf 1450155)) (lf 14295834777) (lf 3211535) (lf 139649520484396))) (node (node (node (lf 13422895236) (lf 136354475212896) (lf 13422895236) (lf 13422895236)) (node (lf 69823216705591) (lf 1117012562409242714) (lf 69823216705591) (lf 69823216705591)) (lf 134155788370084) (lf 3342673)) (node (node (lf 18143619751945) (lf 918828887084367916) (lf 18143619751945) (lf 18143619751945)) (node (lf 40136939708425) (lf 7305577262904345001996) (lf 40136939708425) (lf 40136939708425)) (lf 958547) (lf 3359103)) (node (node (lf 94569074278532) (lf 1117019159478976564) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 891820483728162884) (lf 14698586323) (lf 14698586323)) (lf 893021) (lf 6863008534118911098904)) (node (node (lf 3691421747) (lf 8486457146985404858440) (lf 3691421747) (lf 3691421747)) (lf 122610245001371) (lf 3293467) (lf 109963377180726)))) (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (node (lf 101717107957927) (lf 1144024264971468872) (lf 101717107957927) (lf 101717107957927)) (lf 14832804045) (lf 3211569)) (node (node (lf 2214731785) (lf 1026920777309929512) (lf 2214731785) (lf 2214731785)) (node (lf 15235326147) (lf 738671711003901972) (lf 15235326147) (lf 15235326147)) (lf 9076870067985174806694) (lf 3490145)) (node (node (lf 14631256219) (lf 9150593961442522431532) (lf 14631256219) (lf 14631256219)) (node (lf 119860459299010) (lf 828753601236353050) (lf 119860459299010) (lf 119860459299010)) (lf 2056371) (lf 14630469643)) (node (node (lf 57727649128485) (lf 7822320309438543102010) (lf 57727649128485) (lf 57727649128485)) (lf 14295802005) (lf 17249067233) (lf 11543085096))) (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (node (lf 136351858475160) (lf 8412697198885266473044) (lf 136351858475160) (lf 136351858475160)) (lf 53332689952801) (lf 3522875)) (node (node (lf 10403111059) (lf 1117002666804314152) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 828744803935240200) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 59930565173291) (lf 3539307)) (node (node (lf 1319064) (lf 126450682822708) (lf 1319064) (lf 1319064)) (node (lf 112713566560397) (lf 87967910199328) (lf 112713566560397) (lf 112713566560397)) (lf 8523800679) (lf 1026937269984591883)) (node (node (lf 11068262641749675245580) (lf 1117002666804314176) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1843413) (lf 3383707) (lf 100067101294636))) (node (node (node (lf 188423) (lf 14227947604) (lf 188423) (lf 188423)) (node (lf 9224227824150620029098) (lf 1144030862041235540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1035953273856082082) (lf 3260743)) (node (node (lf 116558232961156) (lf 136347495776296) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670170696942895236) (lf 891787499989942280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438291535) (lf 3473785)) (node (node (lf 1351717) (lf 1144030862041055284) (lf 1351717) (lf 1351717)) (node (lf 53331750363153) (lf 891817192172601406) (lf 53331750363153) (lf 53331750363153)) (lf 206716307161204) (lf 125354526933016)) (node (node (lf 1400999) (lf 1117019159478976576) (lf 1400999) (lf 1400999)) (lf 1117015867118911640) (lf 3326223) (lf 13422362676))) (node (node (node (lf 221195) (lf 136354743648356) (lf 221195) (lf 221195)) (node (lf 140200551866551) (lf 9371972933313251541088) (lf 140200551866551) (lf 140200551866551)) (lf 61029942616135) (lf 3473749)) (node (node (lf 101715094462601) (lf 8043699245025388494892) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729796874309) (lf 666609717644263436) (lf 57729796874309) (lf 57729796874309)) (lf 974899) (lf 10200743947)) (node (node (lf 125355869642884) (lf 1116992771199598646) (lf 125355869642884) (lf 125355869642884)) (lf 1728707) (lf 2105589) (lf 8486340027006813945880)) (node (node (lf 3959873587) (lf 8412697192288196706376) (lf 3959873587) (lf 3959873587)) (lf 9224371956933029609626) (lf 3162407) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 14630469696) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 8486484170782192386124) (lf 105015642841239) (lf 105015642841239)) (lf 69825498701915) (lf 3391797)) (node (node (lf 5436088337) (lf 1008908577555300392) (lf 5436088337) (lf 5436088337)) (node (lf 14161633475) (lf 1130514567479771162) (lf 14161633475) (lf 14161633475)) (lf 66527500755017) (lf 3424613)) (node (node (lf 4228128799) (lf 1144008871808679980) (lf 4228128799) (lf 4228128799)) (node (lf 14631395522) (lf 8191093047033168429088) (lf 14631395522) (lf 14631395522)) (lf 9224480056518695862450) (lf 15435874315)) (node (node (lf 58827831877675) (lf 918836585679126586) (lf 58827831877675) (lf 58827831877675)) (lf 1827015) (lf 3195139) (lf 524328))) (node (node (node (lf 4630814725) (lf 116561923440716) (lf 4630814725) (lf 4630814725)) (node (lf 34638576050203) (lf 8412724220483030745172) (lf 34638576050203) (lf 34638576050203)) (lf 15101321377) (lf 3350935)) (node (node (lf 14161240211) (lf 116555346772008) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182403) (lf 720650714149552136) (lf 125908377182403) (lf 125908377182403)) (lf 109412288167125515646877738) (lf 3285391)) (node (node (lf 15033704600) (lf 1117002666804314164) (lf 15033704600) (lf 15033704600)) (node (lf 120960037978252) (lf 828759099599880230) (lf 120960037978252) (lf 120960037978252)) (lf 16712130791) (lf 1144034160575987723)) (node (node (lf 97318390292621) (lf 981901273039798336) (lf 97318390292621) (lf 97318390292621)) (lf 1843401) (lf 3260681) (lf 112161729380396))) (node (node (node (lf 22541666230281) (lf 125358956118106) (lf 22541666230281) (lf 22541666230281)) (node (lf 9224227823600260169882) (lf 1008926170412744794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 59930430971941) (lf 3195211)) (node (node (lf 10256632915856606773254) (lf 1026915279751774252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12027736546106405347334) (lf 5903624713299868942348) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1958119) (lf 3219847)) (node (node (lf 55528357437477) (lf 1144034160575987764) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502259728) (lf 1071961177267748926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1040507) (lf 139648178307096)) (node (node (lf 1958055) (lf 8043699260418551283784) (lf 1958055) (lf 1958055)) (lf 51133398278171) (lf 3227927) (lf 15033172020))) (node (node (node (lf 9887797105876965343236) (lf 139653412798566) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35738356162593) (lf 9372063005305799114848) (lf 35738356162593) (lf 35738356162593)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 10268876937) (lf 9150503889449974857772) (lf 10268876937) (lf 10268876937)) (node (lf 13490512069) (lf 828755799320117260) (lf 13490512069) (lf 13490512069)) (lf 811091) (lf 11543085067)) (node (node (lf 10847144904496058220550) (lf 8412670160794827784246) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1744981) (lf 1153058959936684220) (lf 7822320290746845429784)) (node (node (lf 12550824099) (lf 9371927884122838220872) (lf 12550824099) (lf 12550824099)) (lf 6510321755) (lf 3309863) (lf 136351656640566)))) (node (node (node (node (lf 1597587) (lf 868416) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 1008918473831350348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12913288357382577569822) (lf 3359031)) (node (node (lf 1812111379) (lf 125351036977192) (lf 1812111379) (lf 1812111379)) (node (lf 55530236715075) (lf 87969185464352) (lf 55530236715075) (lf 55530236715075)) (lf 66527500738601) (lf 3457383)) (node (node (lf 6375596059) (lf 102258876825652) (lf 6375596059) (lf 6375596059)) (node (lf 51132458688581) (lf 891813892027105312) (lf 51132458688581) (lf 51132458688581)) (lf 958517) (lf 17046683659)) (node (node (lf 10994736881380117200906) (lf 981886980462428218) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2023575) (lf 3293443) (lf 14630469672))) (node (node (node (lf 13221568645) (lf 126457528238156) (lf 13221568645) (lf 13221568645)) (node (lf 11585104751532957843482) (lf 9371954912317672259668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7181475939) (lf 3522881)) (node (node (lf 46732801155093) (lf 1117012562409111592) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377215173) (lf 828759097586614280) (lf 125908377215173) (lf 125908377215173)) (lf 7315742765) (lf 3359091)) (node (node (lf 2886000675) (lf 1026932871938015284) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 909828290939273254) (lf 7449747535) (lf 7449747535)) (lf 2089207) (lf 94568200896536)) (node (node (lf 846773498580123812) (lf 116555346772032) (lf 846773498580123812) (lf 846773498580123812)) (lf 1646745) (lf 3195149) (lf 125355869110316))) (node (node (node (lf 79791760605869319544422404) (lf 139652607492186) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35738356244535) (lf 9150612001129799385178) (lf 35738356244535) (lf 35738356244535)) (lf 107598678076771388835266596) (lf 3490125)) (node (node (lf 1253401) (lf 819749697295401004) (lf 1253401) (lf 1253401)) (node (lf 126457260597442) (lf 6493920523659648335884) (lf 126457260597442) (lf 126457260597442)) (lf 1949872) (lf 3441021)) (node (node (lf 55528894275589) (lf 125351439925300) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107586627) (lf 111063023288394) (lf 6107586627) (lf 6107586627)) (lf 2089211) (lf 1035911484024356888)) (node (node (lf 1369121227708629008) (lf 9150503904843137646664) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 104576584825608357357961242) (lf 3490073) (lf 16643981364))) (node (node (node (lf 13691363460) (lf 1116987273641295912) (lf 13691363460) (lf 13691363460)) (node (lf 1597507) (lf 1144039658134257764) (lf 1597507) (lf 1597507)) (lf 135805726941351) (lf 3539291)) (node (node (lf 12416393353) (lf 954857686116761644) (lf 12416393353) (lf 12416393353)) (node (lf 110514207752328) (lf 828750302298767380) (lf 110514207752328) (lf 110514207752328)) (lf 2023669) (lf 12482723847)) (node (node (lf 126456052375714) (lf 9150566945342316298294) (lf 126456052375714) (lf 126456052375714)) (lf 12544308438262509879364) (lf 14093884496544902398014) (lf 9371846792941266337816)) (node (node (lf 1387172460461703188) (lf 9371954905720602493000) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 6510321741) (lf 3260715) (lf 112162668904506))))))
set_option maxRecDepth 524288 in
private def p22573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ee2ab857a8477157411d43e38ab60f8a1efc55b07bd09062ae8240847f157411f423d8aba08f22a8c5190aa10dfe28e837e8afb155c2be45818aae16020cec0710339118628d846088b7146c22d445d8a361172336c6cd0cd9188e36686228d231b3434b46818dba1a0232dc6dd0cb5166636285988bd71b142f546558daa30ca320c6d50ca918fe320863e8c5f1904317461d8c821872305c6410c151a3e348868e8cfb1a4433e46718d2219c232fc6910cbd1a9635e86aa8d3f1af434f465d8d7a197234cc6bd0d3113f637484fc8c6f1ba435244c78c6e131a201c63708051ade31b86ba8d4718dc35146878c6e1a1a333c6370ccd191e31b86468d0b1a1435c46a18d0a1a822f6c6850bd90d8e35b83628d071adc34146458dae19122f4c6d70bd115a637285688d631b8c2b446818db615a2334c6e10ad1168e36f856889fb1afc27e44c78d62131a201c68108050d8e3348362802b168c00a459f8b3e00522cec59d002916662cc8014989708dc08e826897b701445ed466182261982602c51f180918962af862488cf148c23345898abe16222c2c55f0b0909462b182508b07157c2c145878abe161a1f6c56107d90fbe2b083ee87e315841f843eb8ac20faa232c52308c911ae291846a88d3148c23443918a4a0e422aac5210aa9095e2b1825684a7158c129424f8ac6093a1f9c56107e52e4e01f8b92985f163c2bb466180de027c08146098d7a18222ffc66106a917962ff85e48c6b1a1431a45f380a2047461785f317b5312608e823717b609ac2f9c5f30d8a18c2623c15b1709172e01e8066810f172c04340f9807a03e22f7c5ef00f11fee3f182630ff5311601c8062988701c45fa4c3b8c9216c22e2c087187617125ffc6410c7e09f232bc6d70cad2ef65ff81cd177931060e484e2987f0bc41a84c3d86320d4a2e4c5c9010d30ee36a866106a517262e485b500b9173e2e78086883f15e420f4c398af209aa06ac04d01ca0352185c4b106152e362178b8c986f037c09b4c358b6a19922cdc04d0b3516862d082d69867171404349c587b627120b7c16f02ed1b0636e86c109f922261308888986309843fc4c2f846e09a2616c27703c130ae21783568c671adc3194be98bae178a2cbc015010e2fa42cb46018d0a1802329c6370ca517be2f780868373010c0dc814302cd171e2e38086971b021c1ab8b8d0b8930a660c827c984f16d42e04199846e0662612c0710331303e28c8c0e984707440e581be9843077413e4c1f84c209e2314c6dd0c5117fe35b85fe983b199c31b85c2837706ec5f24c1b807a018a60cc6cb0c79305e01f8068982b1f74609c753017e213a2a6c54d182315a436486dd0db5303e294854c981b1bac33bc6dd0ced302e26484869813175c2fe44dd83b6132426e46cb8d9a1b2a2e6c5cd010d19ae36e866a980f147c0f481fe980b07a40fe45a78b4e15a2601c49117091b9e37486e7179530060a0816697ff15ac2714bfd8d8a17ca2dac6c50b692fde02780d497eb013c5fa4bd98a3e07f45e4854c8bf717ec5fb81de8b7f1b5c2df4b8797b2077a2d7c4fd0ad22e1c35f457f8b5e15fa5fcc5190b5e2f2a5f9c6d70bf517de0288bf88bdf171436a85bc8b4b1f043ed815d10d5168632980870b4a173a2cac5ef0bee16542d085b10ca22fca326c5c9010d166e04385c50b9216542cd85b10c9a2fce5f9805c97f71b143264bf9827e05da5fbc6d70c1d175e36285d697eb021c2e4859b0bae035a309c5a10c252fce00382d48ba71b542e94bf18d6e17925f1cbe30bdd2fbe0ea822297db1b542f745e18dae1782324c6d50c912fae04385e117d31b5c2e34be7810e17242cd85d701a92f96021807c97c71b542d845d18dae17425f0c5a10bed2f7e37586a78dba1a9a0b7c5f7010e16842e6416982d200640b74bdd8ac615840874bdb827e05d25ecc0870c1a1b542e24bd7808201f25eac5290afa2df42a54bd3803600840b34bd18a5e15f42d7c6e70b5e1b6636c8568977b15ac26d46258b1a13542c245ad8b5a1892313cbbd0c4d2f3e06c8222979b14ac24b854a979714a45e04bb99772189a5e4c6c90c2f1b7430b45a98d9616a431e8278978f051c0114bc58a6215fa5e1c12b04f5187e374861e9783155c2bf46198c3209ec2d4863c977f1b9c5dec6e90c292e6e0ff86c38ad22e6c30c454f8a32153a336c6c309f9177e366866c8b5716ac2ef46758dd219d25ddc67517731ba43634bb5976a145a5dbc6cd0c312ed600e801f089d2ece20782c306611a3621886cb0d9a1a325d8c53104c608225d7c14502862e8a5d6c251175707445d14ba987520e8405c4ba785220c3a5d2c291062d09562b1825904a92e8e2b182549743193c2ecc6b70bb12e7e28d8461173b15a434b8b9b8d9a1b7a0a3c145028e145a075c0eb025d2e6626d81cd09c52e5e19c8354972b03ac09840f981f2018a5c9c0fb17230bf403240f581ea0f3a5c7c40d066d2e3636a866096e315a413c86db0dba18ea2d3c6df0b52186436d85a70d922dc25c5c3fb0ab60c0c25e83dd171315a433a8b878dd21b625c2c5190a9a11745c1c6c90d2b1b7434a4b81881a15da5bfc55b07f60c0c1f14b7d8d8e2dee37486e696f302dc0864b778a3214b42a74b7586d20dac0114b738a322dc62a784ef03f92dbe2ae81ef04be08ea2a5c5190a95) (ReplayFast.packedGroup 6 0x333e2078cce9b2714a42bd4d9184c22f2a6c7c287060d36363648d8b8c2e07f26c4c15b180934f669e855098ff004c0028c7e9a6b0ab432285b2870f02fc1c34c77850231da678cd3503f92abe0708aae95fb33c407280e715f933c657f80e3160d1b5e36b81788d1333c43444d8780b22ac26c2c01305b1360e222848a800f16dc32782eb05a6001c02d4c7b822e31ea2cac59502ed36060f88d7f84b209426bec13b02ed35ee01c8064972300fc5c84d7985160c3a6bbc5410b0935d61ed81069873049461c46cd82361b326b9c36f0532145a6b8c12101ad35be08d80a301c22fa2301c19b0c061adc2684d6d85320c426b5c6691ad31a942594d678d4a19ea6b2c7d90e9e02fc4254d638d921a5422d453d89aa14f42c14d618a56152a6abc3650a8e145a674c4c11aad19ce01d806887070a9c339838309ee13ec22f8d3503fd19ce33786730d3218746744d5f854e357621f845a9ab703642a383bf1ab134ae27684ef1a5535661b683eb19da0eb26abc2a5093a116a6aac2a719ad354e222846499c3119c232804b19c135461fb841707b9353e34986370965353615882c10045352e131827a8d87147c3614d4995762cec1738b3c9a8f2cd459f84b1168d35160b98b449a87111416d848a840302ec1004be397c60172312c53d0c49350621e851b0b5d34fe338837e9a7b1b2430b8c069a7707fc69cc61d0da6153a69bc49f170934d634c861a9a67079c0ff46c38d863012698c6c90c2e3012697c43f08b934b61ad83809a570e04694c1ff0c3a19ca693c6690d32116a692c6a50969348e22285169943328425a4d218a5a348268dc61d1a3534861058d1f8a9e16b436943df882e0f7a1f8c36d07e1337666e837e9a3b14642a586c90d2a1a04278845c9a371b4c2a54bd18aae12fc2658bd08297052c0a685169a3301c42e64d1786220c5c68ac4091955344e092864c849b09340854d118a5e15f2687cafb005e2c125cfc493173d1b9e37386c697072e0c2a54d0d887e117a09ac1350461342e6088b7698eb31d41694135877204d207ec20501fa08aa684c027063a01da683c0470199341634786b097cf013c5f346e182361b842f181029a07012c0114d0181f6019267fc44b0a8a145a67ec34708de0b5267dc195049d33e61d783b7059533de5db863c99eb07c41274cf380fe0702678cb7b0af533be21e845c81a3102c2bb40cb81a2005c0654ced85220b7a675c6910d5133a61008ce789f2117a672c5910aed338e022832f19c30a2c1654cdf83ce18740fe4cdd8ce21ac266dc41707ee10ca66cc4bb1931335e335869508b6335627b837e99a70d9c1c84cd184c208fa667c2c30721196e32d868a999b0364665c547075933262a38220998f079c131820a998b19a435284b68c0b18dc3024cc3858611a2660c62b176e301a65fc54701b2088265ec25d04a132ee2248022997315cc26d4cb7882e0f8265ac6710da2153a659c5290a9d32c6364854e995f11242238022995b0d9c1f54cab86da0fb2654c2590aed322e1fc8c8a994f306413d41b18c1606c2652c2450aed328e29f858699431a943344c9f84ba09ea64ec56909d2153a64dc1e90481326603980711919325e36586a8992b30442a74c93991e19e2648c2410c56323e365854e991b10fc25b4c8b86b60f8a2c4c53f0b11322603983450ca9321e00b8166990b10241f84c83808a01fa640c313062e0a2c5c74c7f85aa30ec02e4c7d8ba616f263dc27704d131e6016809103260bcc02e4c77805a0b9c16a8c759876016a639c03900fd31c61b683ea96f302bc08543e587ca2de2637c46f09a105b628b81470046111c0b64c6d86da101421083ea98d702a40854c69811a00c4193807898cf042c08780b707d517ee0d485fa98cb113c28b4293852a0a4c28b4c63881a0cc25f1cbe302ed3026604819e98c30d6c1ee4c5f85f6019262ec53f0b1e10942c34c5b804e0bc4193805b184f309c03b4c5987ee168a62bc0ef1835315620785768bd704f40cd85eb02c1314e14082d298a311c42684c4f83d208ea626c32700ed31260a3816a987f17642ce4c3385120b2a615c02105992fa65fb8be9020908e611c85ae97f3051c0b64bd597c62f6a5e2c28905bd2eb60ec85828dd3046c0518bf68dcb2e7422f46e385120b3a370c5d717ed17ee09e85fb03350a3e2b4863f04f50a36147828d0a2d1b7e2c7853f084a160a2f5c5eb0bf91b7601d80628db7197c35846d78bea176406b46d58a8e089a112c5d701ad087610e850904491b3605180d68bdf01b42f7416f80a205ba2bfc5570afd165602985948d8b0144624419980e2066235fc093187d1af619e8c2a861701cc185441f8692107a35dc55717f11ae62b18bac81ab045406a46ab8aae2f5234bc55717890176026805c80bf013402f405b809a016a030c04d00c112e62ac84b8896f156425b44b58ab212d2259c55909650f862ad83e087bb156c1ee445f8a36117a081c06f020505d6028817480f301b403c419b80e2066a082c06f0209041e037810685ab014c16a430980e60c22169c05305a50b6602982d885af014c16b417980a205e20bbc05102ed035e02780d6860f01cc183407780da01da100c51f040107fe28f81fe8407147c10143838a3a0e0a1c3c51d070d0e1628e8384870314741c041fd8a3e07f20cfc071033d)) (q (ReplayFast.packedGroup 6 0x3ac441b83ff10913ac620083fd10753abe24f879c9d5b010c03f4eab88ca05aa74cc1e71d313aa6131828e9ac3056c451491b83b606fa48cc919123634ae2488d60936312f425d89b09a4334ac6904ea7897a12ec49f4ea584b2068473d81e30622070400d807e9d4712f425d8a249d4314742b486b10d02325430e86710d9213b4294855116e60dfc22c88709d3f12f425d883c9d3b15141d6821b09113a6e6a6846508d60a640b280229d33053c0fe4bff97fe1aba74bc44508ca3a5614583109d2704046554e918b2610146544e8f86ea04241f64e8d8922152a745c26f0a82161a744c5571d0f14a4742c51f192938f625e8e3c99ff158c0f88cfe9d070a441884e818996344273fc1d909b539ee73d81d903c6137a73ec1bb08d539ee70882591bee093c12981f9021939e625d86809cef0d6c6b34e6f83c639bc0b181be9bef384420482591bee042418681e31cde06fc0a2824f03b2137a73ac559087e12ec739cb9d08b936360f38d8c9ce3078c0ec84e09cdf078c011807b038139b62ac843f097635aa735c4451cd3150c28b4ca98ac632a2462c4a3092e2312733ce3b0a9d39962ab8d049bf7008c0648dfa9cc7103c1628e5d80f60cda706c28b062d38161da80c89bc718ac2948c8e9923146428d8960836b103c15c8e5d01520e420a6c367081e0fb40a680a9038e0e440e982c3065e13842b98e0c829b103c2b0852506ce0fb40d08e0502020c340ca8301004605340a1814b1986149c0da859119220c0473141b5881e14942b081b4992332447048de2992321e4648880a9cc71f7470487d8994716346514e2384be388a730c58b1c05397e1318e229cbb103c15c8391078e0322066c01f0036033272dc0bb03fd396605f81fe9bf3076c13e4c299852153a646c4bb1919367e29882630af9359e2ac84430a56367a5e4c261181e2ee462744e7980e2f2460744e59bf2139427384b71ace0f8a6fcc6d9198a19d46fc4c938a52324c71c4e578576354a72ac0af021934862a786c90c2e19ac6ff40a390f2216c11a825d04de1fd40f38b771a421b2430b8677191607fc05f80a29ca736342a84e518d921542727c6810b461b245db8da10a9539365bb87c89c9711147224e498782032a723cb891c71391629b84849c871aa45db82029c8302fc3ab4e3f852e007c29085630a720eb46b981f101b938f62218cc49c7712343644e3986b635425ddc35b1aa214a45dd4e37804607e471ac3710a2d38ce24f87969c6320844118e2f1039332e1b880db199538be26586aa8e8f02fc3a340b98a22036c05c4e2d81b60dc405c4e2b882e183a714c4c909b5389e5bd8502988f127c6234d459a8a2072672c52119c9326e00d816a8873164c21c4bbb9776152a313cc9b0c4e3012373c6e70a9d389622184cb0971388e6538b769c4305942344e1f85760bfa70ec6cb181d386e5db81fe9c33146428e894c8e9b02fc3a64cc58ab2331270bc5570d021b246074e15992e3582709c529170938460e981c709bd383e364854a9c1b37b40e24e0b858e008a704c51b1bf9381e09587409c0b005c08541b5836a15da701c5350b0d06d60da84e29c03068c0114dfd8ab212ec6fe4dff870213ec0ff4dfd887e33126f1c80710de32460f48c909aeb155c6b1c5291929357e6088550924f15742ac892692d7155c2ac896a9aaf12446b140078126001a6a2c4991a89344e04c81e09a1b01446894c6f868e31ba65bc4bb1bc51a1e176868698b7047c6ba4c4d8976357a616c5251aad1b860468c4c8147028c3704a9987ee32da54bc59309c52a560468c5a8d7b025c35e4a93812a30b220fc125083d2a4625d8d0c8a07098c34b448f80de15840398a97174a2a540388a93039e2a440e98a990a16140c247453d8b1a14f201cc03900cd37ce03f80451be506c603680710e361bdc0d887149bf70a2c1c84df989ee0f8a6fbc3ed0a2a2e8a6fac06f00e2326a6f9c01b0082334c18a448f88ea123c38b47378aae156c39b4c998176080a0d8cc9902ba06c43574df183e2087a6f7c49502ae130c6774ded803a005c0b54deb828205fa6f4cc970a9d31fe289848a8b2b31fc2ca4de7884e32aa6f2c58f0b0d37861fc8de09bc70aa46864de1880220e26efcb730fc137761758b669bb70d9c1f64dd98a2e0a346ebc44d004537566ea8dd70f5a056c3df4dd782aa055c3ec4dd58f1e1e8c0ae87909ba7006c0644dd18a8612126e7c04500f931a6140833b18d217045fd82d29b9b130422d4d638a5610f46b1854a9b97079c2d74dc989822e126e3c47502ed371620783909b870fe41ad837e9b8315ec5be854e9b4704ec6d14dbf8b521542682cd05086936ee08a8dba9b7b059c2344dbb812a2f9a6dcc58d0aed36de18c82ca9b6b04546d9c09d17ed2da60918bf696cf2d9c17882f316d92d9e5b382f516d136c62048334811700bc04580769b5f14441c84dad897e3252564c40f06ca0e42343c2e9159117763678550883b107434385dc9b57065c5b74da98c3a080a6d3c54b179207fa6d2c13f02dd183e3738c0e8bd305840ef85e90c1d368e0c0816e9a5b0fe46964d399a72301a6d0c4ef03fd367e2a584fd0d8d36763278bfb0bb219340048bf695930b945644d9b887e12ec22e4d99888a119a5b5c2e716d5123630b82028913123428284889b2f148c2bb4d9586ca) (q (ReplayFast.packedGroup 6 0xfa6294854f0da618fc36486171a4202fc2ab8e85151e12fc3a983e9035b1fd41318ec3035a09e2547c5290a9e1b4c31f86c70c3e2dec36486171a4202fc3e186f70f7a1cfc1f4896b8f5e079c1318ce71cbd0fa61f48d5a8d3b14743e3886910fa21ec1fe8559097e15a42d18ec90c3a1b2c6cc814f1bbd1a4e0d5837d081225ac3f086930c17182c21c46939d4a1eb43ee84bf0a3a0c043eb83fd0d261ac433485910ce21a9475b87db1aa60a6c1bf84f71c511a4e75287df0a3a14a43d68dad0fb90e0e20485630705182e1dd812e89c711146cc854308ca051c705438385761194289838287d307c42918563088a151435c83e90a2d0f3629183cf06da356c1e5c5471a450e0e29182bb066e119423585110a0a010c0b6437d83561024752837d09c60e0c40d87cd0f66057440f84c30b260c0421f869287070c04305869d0fba1f0c43c84c302ba0f2c1e6883118260e0a34ec59308722a3c34e83cd025d1a7609387c502ba181434e863f184330843d44a8f887e12ec2c987ad1c521aa43488dd50c091d3628e8cdc8c170ee443744e386fa06ac2048ea50c16206c271881b0a3a0c04410859119be2062305c37d03561024752874d10da138e28e87dd10ca21ec3e1887907fa155c0ae84c30b2233542b4829b0c1601d6271833703b601d40d9474d86fa06ac7528301151e10241808ea11c6605746fe8eb107fa219c4348ecd0e9a1fba766c43f0ab214740f385311d86186c30a869909fa0de4548474d82ba14ec2aa82290e9a080c767861a9d63057425d85590a3a3b426fec4bb0ab2147418085730b22219c1fe8dfd0ad2065430e8ec30fee09b60f8826c9c6714743e28e330f793a8628e87df0fae38ce2c88cde951f156428e87d910c221bc43887150f7e0ff42c884bf0ad219a436c863f0c3a16b43528b7b1d6e21ac29b8555151e1fc40f3853104c6352c673cd9f041607fc13c812b17ff133404e8dba951f1f641148dd502d23594547437d9d4a3ac45ff887b0f8621b42ab852902ba130c750854f0d921a5430b820303fa0df46734d8d9b1a2dda5ffceb1035610247528bff1c66206c21f84bb0b260c043d9815d0d271a4c3024e3397fe3a947198ecc9dab05743024ed387fa2062768c6691d9f1a643024e338976147440c882307fa38cc70b4bff9d6206ac2048ea506023b3c2c98439024e3b4425d843f17fd3ae636486951d713b4643887bf0a52153c369863f18421e8a767cecd0976156475083fd10d21ef4294815d0a9e1b2434a861715220df41014ecd8ab2147443088710f7e0ff44794eb18fba3ac43e64eb99baa1172758c96b0356102475283011d621f6475c8439024e1f8472f87c89d7312ec765851d1c9b168c3658e4c9d6310243ec87ad1d62164c7668eb90c092ffe26d84e30992076c5ff4605887e12ec548829b066e136c27180750992076c259860503653b3621f84bb0d271a4c31b8e289d63147475885730fae337e1fe8cde9d633ac4765c3fd0fad3ac628e8eb09d73055c3c84eb1887e12ec0f88cc515430654136c26d049d2a3e101861d0ad22a84547822901953abe25d85a3176e1b2c2ef820303fe13ec277838508b2152a626c49d189923ce2948dac83573a9418081ab0b1a14f47458ebf11e620dc3dc884f109a1fac42587d3097a05742218ec30c361a64352845d0966124426488511ad714d42c14d4f899235aa47ac5330a3612442a648f39d4a06ac2c68e8b0a7a3b2c47988410f8621cc3fa88f510da0aa40ae843d03ce33c422f4a238992353a479c3010b1a3a2c2c6853d144623cc29e858d1d623ae421f87b70fd2210c0ae81e70a6a3abc0fe4eb18ab2147441e886b10de10047584eb988023ae2511c8f31d9a288c75c4ecd8ab220f443587f1080214cc7424ecb8a3a163418087d10fba1f642008cde9ad335a430d4eaf9d5e186a758c4430cd214d4757c6a50b06132425941ab9d4a3afc75281ab1d5e212c41b83ff1092213c1fa85670602205421f8593152e136c21c81db0992049c5ffcbff09653abe20087d11d7e3ac4200884106023abc1dc88429d5f100441e8a23887e3ac42c9856714461aa4714ce29096506ae75281ab10a61f4c3dc8eaf1d7e212a757c301109e12fc2ab851f0b461a4421f815d1cda11742648eaf1d762142196c1db09bd06ae752832d0356210443d87c31d963afc4364ecb8aae13140ae82a919ab147435885a30ce21a4466a845e83573a9475f81aa9d7b210c43e8875097a3af2764c51d10ee3b1e2958c949d83211475b883e83573a941968ec11d8e156428e8e9f0cd21a9434086eb1d060c0476481ab10e2206c4378eb70a4221ac1888537052e0a6467f84850fe213246cf4ec98ab23a7c33486a51d060c04421883d108a39b475b8311099220fc14c8e449d8f147418087bf0f8a164466f4ec582ba3b0e0f381fc9d83156474f8ea0865b1eb41968ebf9b7a0c42196c7dd12d60c043e887d903570aa425e851d0d62168c6fe865f0d220cb40d58cb69b5336a42b44ebd8cd21a9475b4ebb8b22136a6ffc6b10ce215a430e8dfe9d73147466f48f3897623ca6dec021003636f275bc443099612ca75ac4bf097a234a66fce291cd9288e3658bb708021edc0ae8b729223337c2b448f59222130c26088f4922324442628a2291e712fc25e88f29b7b0a641458dbc9d67) (ReplayFast.packedGroup 6 0xfdc25d851f0ab23252123c43f0976147c2ac8ba50602091c5198a51147a105c1fb81ab198a39b435886d914960654264867d16f62a646a8850302020d644bd8e9d03e2095a123c8470602138c123841587ee2122123c43f0976147c2ac8cc51cda168c0ca86cb082a28fc1238c0e882b147c358867d099208d420a841715321aec080825d1972094a20ac51f0d6219f4340863b0b462edc2368c9509da1acc1ee841509a51ace35a86330d66178427684ef0a5a0f741f181ff1872198413d495f89762e0c6ae44e38976147c2ac895f09c6293451c852907ee3a124afca3506f628c248ec07501460fa41898559145e291c5228a3707ee3a1c25f8e7b11f5138e25d85590a5612442a586c90d4e1a0475b83f7147d0fa605187d286f712ec75b84911c2906ae75b8bdf1231028e03a8a6b00ea2e942718075035639ec305807507d20dec0d5853d0b1a3a2c73d8a27123a0c0429f80a30b0d254e2618680923b254c4af88d912d2259448e855b098623d21bdc07512f20dea34dcd3f0d350dee1bd8075154306ac52cce7b14450dee03a8ba506f6138e52c831686f7138c03a83e9035639ec2c68e8b0a7a1474180895109923204736837a92a309c42c444e380ea0fa40d589511cf61634745853d09c61eb2547cb9d1ab90fa603a897900ea0fa4535caa114450fa603a83e90602300c43d8557144e1474432885b0f8621b471c84c3171129661e08e3e870302fc1c04a538c3a325a513c3f907fa295a1f4c8f300ea0fa44bccc030c15251e3e2894710dd256e2c984da920b12f425d8a2687d301d41f48a23120a0fa248cc4cb0a5e15ea485c35b0e99241673d8075062a008400f82991d363382481c1e70d8232c245ec2a919ad0fa66018075060224644ad88bd07f2156428e83e912f212ec36c86751c72219a1f4c3f91926302c1f4890a917b24142b383fd14b2240c529852902ba10fc45e490590ba302c1f4890492b7254453588d70ab214745478e4712b52a3e64987d694d7254446b85590a3a358c4aa491986021f84535887d06b62a3c2ac851d046a21c425d8e6d1232168c36c80bd0d9619d41ee8c8b0692047c08185e70d0a34ac2694a6b951e156428e8a6b14c2242425d85a782ba169a64bc4ef03f932061fc83fd10a922f669b88bc981712ec744495187f20ff44a84c0380ea2a8673d8312951f0fe41fe8a5a949302fc6904a239b7a0c5a305c3170c1632024bcc5590a3a29b44898a5f097e391a4a3c15d1ce924662ac851d1d5d23f60f8810d1745182e00d807c8c13142428984848367182435281b306fa12ca0d6c4c909bd01d62b181ab081206b42c68a23035606b42c6894700ea3a2c29e8ea511fa23fc5218a4912f20574761860b0c3523f6204858d09fe132429e85631232181618088fd109612fc21f815d096633ac30248fd91f6240447e84bb087e34ac4a5cc970965251e03a81ad0356102427f84c90b1a14f47528563060223544a58949097e110c25986a90d222a3c5118946951f14f44a48def110501d60d681ab081216342b180751447148c122c2450aed1abe1fe87ee848b14fc6f382450b0d01d60d58409035a1634745853d1d4a1abc3ee87c310da21cc3fa84c302ba10f4761861b0d32182422f829b00e91abe20484ff0992163474583011446156428e853d06f612ec21f84b30d521a4435787b3103a1f940ae853303ce39b454883790cd91abe25d843f09661abc31f86a90d221b2c28e853d0b1a39b41fe8ed50f7a2a3c21c8e03024e327a547c7c10f8a1ebc2998e8c86f7156428e87bf10d61fc425f84430a66079c25986a90d4a2edc336866906f607fa511c53d06021f643d687db11ae10fc25986a90d2237bc3c8496b8a56300a4b3c1e70a6613f2283cd691a6513fe2c685630b12160c28384ff194a0fb248cce0319ca09146f348d7897612fc46b44e3897e156428e86810b461b2434883cd12c2259c6f78884879b2ddc48c41ad83561024747830d1d4a06b427188530f72213c3e984bf11e6214418085290a9e1b2430b86a71d6e21342228d9908ca053c1638ec303fa008c3f584f902820f32271c1ad03561024752856306021f4c4b5859119ca1ee4427884b097e0574271496b835a213c75281ad03561f4c3dc840910a6212c42885291962057418086950c2e1a9c3028ec303fa32342b987eb03ca2a82479c59117311a762358467058e32ea349c63f096613246fc84e08c171a646f788b689c710fc3028a2319710fa628f855711e50df6264832c848f127c45941ad835610243058ea503560df42048e8f0a4614741868563060206b440c881f10461ecc1fe8559097e19a43528eb706da138c40e41ad86fa06b42b181ab081233947478523061a0db429c8cab048e145c2248023058e11ac0218336870704ac68241ad8d263a940d5837d08123a3c1c1830d06021a740d6856707fa219c43285290a9e1b2430b86a71d6e218c2228d9908ca053c1638ec303fa008c3f784f902f60f362a28c0b096506b620481ad0aae14742048e8f061a158c18088790f8a12fc2b486690c3a1a9475b8875088a3664232814f058e3b0c01187f703ee0f320d6c5570ac614a42a78e850d921b4c30b863f07d225ac25f8cab048e0f340d6496b8a52153c369863f0d8e187c5bd86c90c2e158c3e186f70f7a32ac12383cd12d5)))) (q (q (ReplayFast.packedGroup 6 0x1e921f4c7c702aa1eaa122c367080e0b0c6a983ed036a159c29283010f9e1f6c5e686c90d4e3adc12287e08367132427f414d80ea0d9c2038e8f07d23afc2038525060232a474b858d122214a46f489110ace3b0475b83ff10c503a60b68559036603a40a645ab84b20684737414d80ea0d9c20382c3072202ec28c814d04033a142d184ef1c35053603a82c31aa60d9c20383ed036a14642d186cb0f9e2f343ed40e982da06cc25f80e9029a1eca074c4bf00ea0d9c20383ed036606d40b682c31aa633b41c880bb040205341e384390f821ed43de8bcd0da216ac1da83ad0e7e034c09580e8928f158c2c68ca50b0d10e628285271986153c0a78e3a878f2f5c5c74201897e1eb40a6c075080e0c347478259029a39ba0d9c16d00ea101c0d982011d7e1564203852519523a5c2c68e891d0a0dee295887684033afc03a8407036614941808ca91d2e16343ed87e10a56138a0d9c525060212f425f88130f6e09646548e970b1a20fc0d888450a9e132c36486c70d4e2dec7128d111b3e065412e8cf50fd106c6294852b145105b603a820103621f7c0d9856710de0c04203836708721f140ae843f02da12cc1bd86a882db101c26484ff10fa132c43a88670f8a057441084071d1e0d9c2928563146218ec1da81370eaa150c095827b1a9615e43fb8b1703e221240b642b987d216ba0d9c07504020d9c20383ed03621f7c28f82b9036606d4419894709421ea21bdcbb70d220dea0d9c2b9087e12ec03a820106ce101c74781b10fbe147c2ac830107d2210c43388210f8a05742d186690d2206cc54882a5064e20cc1e38d0502561d5215cc86f0363080415c89c10ace01d40d88367080e0fb47478a27036a08d41808969139e1b2469585510a9e1274294882f0a7a20d24e7c40706ce1a5430b86a7146232340a9815d02be1bd43da8c25093a17f46ae829b053e0e442cc80bb03da07fa4b4c367080e0fb40da882d12d2153c5e6852910d614f443849698ace1b246ea86a70c2e101c74783670a4a158c18082031d8607f405d87f109f207941c884b3058a132427f88711d6e25a44354439939e10e2518c40706ce28ca513c367080e0fa4482843f0ace0ec451883ff0f7a20ac0ae849d144e3722518c7b7104a05745184a338d2a185c1bdca9106f6080a518c49d170a289e2778e52938301d41b384071d1e2704292840706ce0fb40da87cf0fb209143f0849d0fb210fc2b38eb9181d273e1e2812e93830fa445a42b984020ae447d85190ab2168c5db86cb0b4a23d247dc4bb097e1efa122c5630b1a09122d2cd2b1d122dcc0ae85a50a7a1f1a47ace891d0a2dcc438852b0a7a169215cc519040201d41b3840707da156418088d70fb2168c36588f50fb614f43f08529057206d43e7849d0a950ae618088f505721f6a47ac5590a321b6431b8eb711ea1f843e4858d1d150ae603a851906ce1564292831119fe39320dac2b9036a0e44302c041066d0fa6188802100360f146fd437b853602ec1c842019bee01d420385251952163474883670ab20c04302851f06f63a8c2d783e913a627342d18e6d176e1a442658d61139e2a4447d829b12de0e440f382008b5f210c1ff886687d33a8c28f82590ab20c042d186d90d022edc3118b7b0c7627041f4887d0fee21bc38e85030836079c1318531087e10642d781ff041609ec05080e1025a2f9a1f4c51f0ab229dc53689831c120fa41318195029e246c5b84789876a1e224e0c5590a3e3a8c36c8637060223ec43e8eb710e925e653b8eb714e123ee1b3852512f10dee30280750a4a3a441bd89c1136223ea4e0c075080e1494654858d1d2223ec2b389110a52241421f8c470f420ffc3f4896584c62ddc72f86c7085a2dec34b490590c20ffc41e48fb92ca01d42038525195216342ac89050a3e342c3fc437b8a4a3a4447d837b136320641ff881286f7101c47d83010a4a32a42c6882313620d9c1bd8979103926c64d8851f0a4a0d9c2ac83010db218dc75b89c912f333fc18848fb880e1494654858d1d2223ec29489650ace25e4430843f12f7311c3d049798ace14a41ff883d087e311c3cd49698a8a37624b2c5290a3e156474f8c9491f723ec488c86907fe211247dc90503e2147c12c855906021a0431d88711c120654127825d04f2076c6f981c08c0b1f7c03a85251d2222d46488604916b1f5c1ff87d08c0b3a9c03a86050fb1212620383670cf3012c02383908c0b10fc2ac85a30d221f4467483b10f9d028e20b86790dda2a645e58101197901d60518075109d0fa628f8910848f098c5b8407580ea300c51183e91806091c0518075174a0c5c14c860509ae3912302c5910c16105418b82970532181428f83011d7613244248e0304ba147c2ac8e6d137623ec45a84bf123b07745b848499cda291c4dd8a4112ee23ec1318bd08d6b12f425d8a128c0b14842b181f10a76145a123c07514d60fa412380a300ea0c4c73d858d0a7a0c4c180895109921ad43024415882a211a35ac51f07ea39b442545a98b52152a123c0751542091a349c44508ca0ad418b44e39bd23ada123c0a3102a028c42884e3087e12ec03a82470b260c04189840d0872049c35a85290a9e1b2436986a70d251ad6051885289c7028c425424781460fa403a891d048e270c4e089b90a52138a359c68d181d138e0518075136e) (q (ReplayFast.packedGroup 6 0x285425f88ec91b33ad44a188d88dab036436a496989da1d321e5c523079523d62ac88f4921b25a430e81fd09ea13bc64a43df86b60f7a478c90d097a12fc478490d943e131448649cb83ce14b410449c183ba09e24c3c5290a5a14ac4c3497f8a32357a4a1c4c5128525ee12881f783ee07e401149798a3e2e6a4b5c55b0ab2299a4b4c6d31939259636c867516fd25462918db8922f148c2b181f70892145a47cc917097a12fc47c4917922e1314516490b86b213ec485494782aa07f2487c1f119f5242e72d839091fb051c0b348f58aae156c534469382aa3b0a283c52d1d0910e62ad890a878f0ffc42042b98b1635aa100c20109d213d469d4255981e06ae5c286c909f2362a0a6c4ef19e101d603a814d078e05340d58312848738ec2a841b587fe0fdc50c41ab81d21f7403a814d081e14942b181ab0b1a15dc2c685630a7e090a0d5c0e900ea053415c887900ea05340d58e63036a03a412a83010a0e383443d8259081e0e4405d85290872399c2d3c15b0f4d141e07488648357147c12a80e900ea053415c8507150a29a453a8a7f0356245c2ad83f70b4d141e43c886511ea0fdc42d44398a5229744e58439082e07c42a789851c4e1b1a21cc52914ba323c0514255829a29620dac25503462dd20a6c075075e10e40a641ab922e130c53f414d81d21f7403a80e9029a101c29281ab0b1a06d465488790a7a21b43e1884110e6057421e84910a5637220dacca91d7d06ae0748075029a101c74781ab10f2219443d886d1082155c29484c1036906ae74a81aa836b0ffc74241ab86ce101c1c88e05109211aa0a6c075080e0d9c1f68525029a14fc4a3414d81d201d41b3840707da06d41868e8f0ac61a4c43281ab058a0cbc01181f710321f7414d83670a4a21ec0a6850710f223d440f89650fe905362ab814d11ea29f448a8a0d1502130c0ae8b9e91eb3a2446bc86d09861f0a40cc25903c606840e041ab80ea101c747836703551a4e1b38407058606ae0d58390848b158c122414d8ace21cc43687c310f220c421e852f02ba0532305cb1b0aff2ca42bc8b2488730ecc03a42b9881e0c5c010801f00360a5c1e48dfa81d301d41d9807501d20ae41e3c40b08710ae607482b906250dee20b891885730ae43ef80e9057201d41bd85250b1a103c6548a2306021694437851f078d141e2a2844d0a2d0dee03a840f057203a42ac83010a0e12ec34982590342095470683910176182c2d2851f0b461b645db86751032235c43e84171aa22a64276810106f615fa349c69306d20c5a349ce0d0d25235e6998982903334cc4bf46ed82ba056c43f4693881e0e445eb83368a0f03a403a8507034209542078e0d0722398c18b801f1c09169643383f710b9141e15c80e9144621ba15cc0e905720c4a1e6c4bd0fa10ae615c851901d2156403a8525081e141c2d2858d0a7a3a2c6548a230a9a235c34086c90799169607485a500420c5a2d2c07501d216947318b75081e0c5c00f83b51bf5182e0f888fd01522e8a2d2c075057203a428385591446235c3ec854d0a32168c3658c950aa214a424e83b1127115363eb83f70fa9080628c820087d30fa41fb83ff14350ae607482b90625138e28c8c9487d328841fd8a5a86d70d3421842b981d201d4292840f0a0e138c25d843f0572163429e8ca907d215341fb87bb06d621622a6c7bd10c60dae0ae896a8573138c07484bb00ea141c20785590b4a15340d08e0d0572095628a836b021a09522d2c0750a0e15342ac84bb0a32168c3658bb708a216922a6c43f097615342948c4712f616ae1fb879e8a9b21a41fb885e89c701d40748507081e14642ac852509c6163429e8ca9144623ec42b886110d60fdc7634507881e10e6292843889c703a427188171036208c40c84170d26207448c87970dda126470e44e381d201d4180854d09c6096473181a10a0e14a42d58857082e32cc36386cb16f6028c28181f10fe116ae20782c3066e39f40df814f02c62dd41c880bb1ccd141e731840f10e20b0c349833710ee1eac73e852b093206fc2a5814f02c6141a271c4e30a32156451188fb0b462edc36588f48a9b01d4207886110d20b0c51186931c220cdc12c8e6310c639f43d081bf0932053c0b18c0f0a0f2dd436483910c2e3262271c5670602141c1fb885710be1a4c29484e310b1141e180886110d21a4c29484e310c513fe28c854c8873164c654860a87d3146418083c79cda13244a8437b84ba094a15cc5190b462edc1c880bb1b423a12121c3170b0e090c6b9424583e230b20d9c049059905b605d8d32829b12745c240e980ea0d9c2038e8f02da03a40a682b90fbe156429283010a3e3afc6548e970b1a3af20a6c0e90fbe01d4203830d01d205b474785ab029a147c1618d53080e156418087c510ea12fc22186d90c6e3adc25981b310f906ae19b80411c090536203830d1d1e16ac4108367080e0b0c1c880bb060205346a988750886159c0d5858d09fe3a2c26485070fed06ae6a988750f8a159c43e83e9035618ec2168c20829b101c161836707220f1c2b380bb1aa60c04487814d1c8629c422184b3036625e20a6c155118503a60b68075080e3a3c18080e9029a0c3412285ab080e0b0c1b383910176354c2b383ed0a4a10e44a383e90d92153c294837a87d3354c30b86a704060fa475b87c102aa) (ReplayFast.packedGroup 6 0x1d9c3b44e3f9c821f8271ace350e7938ee1fe879c9c6b1e8409587968a7702d408542298a7608a2565c2eb05c62b2a719c0ff00d538a601f806692cb12f44b24e2786ca39a25dccb7717722dba514c1e91451388628d8e6c9c3b009c2548d050d4616ea071c0e316052d9e1768b6698ff142463f4e1b97f60b526d7c40f058636bc6614e19900a0ff44004e1790a20ff44334e158ace372e24f8dca9c1b0ff44254c2f90060fe44004a578abe30ba4bdc023021225ea50fc3ff100906d60da8a1f14ad382e1648e209c0701fc0e14dff8892058c6614dfd898205326fdc87102b61eaa68dc52d1a363b0a6fcc32f190537de27c81fc987730ec6a54c11982234aa6edc4c31bb5190e32486429be704846d94def887a349a63ac09318e9296625d8a58994f14b46534de990a202fc3ef4de782b62f5a520c5331481246e12f8b6f04f2065448d4ddf817634f26edc15d0299335e66b8e0e985700646154dd7872e12226e5c15b0299337e66f8022852f0db414b4dc988120faa2a9c5530465095629484c304a937062928561080e15da6dac4171b2536b628f87de9b43099c0f7823a969f2d3c2398b389a6b00b414183211a6a3416044805c92c314cc0b98d0490ff231c442815d10fd055e0aa815712c13676013805a966f0c041f542cd802e0b3211ec1ef04790b3600f82cc8c8f008400f8b368b87191c2e14d8b807a3aaa6bac8630ea204ac40e4d6b906a20ac20b88288eaf208c434812b0ead35a625f84d088630d2419f8430987f013c028820c84130834104804f187d0fb6202842307d906ae2038de6829b06ac275814c835706ac2a549038a3e240a6b3cc0511c1358e19c835298030b6c2a184451aa636641608c010915358622582dd0915347628d8d1d09d613a4739457b8a56132c2bd4209841208340908bf69abf012c6584a4b8a36292a6aec47508e22d6a515ca7d098228aa2e4c04d0b9135460918db29a970d0414382d2820b027c08981049a7f101c6ed466f84ba19ba69dc09100b934de2db805a9a5f0ffc3404d29813209f2692c2bf08c9348e2898505044534462ae81e909f9342e30b855d03d213f434083f5121534160f7825f041133fe15f8d52800f0cec0034c8181c236d2138c58d04e112ce25d84b292a3157c4a844159902105267dc4bb1ab9313e2ab8c4e9353155c4d44c918a3e324267ac51f1b9533c60278d9c98eb0bc4016805a8007039400382eb0bb20354008800318e933a601e8bc692a7146c4a94ce787f6168a653cca70a951a5e20b869699c3036c1114cdf988e325266ec4d709bd335622382b708c910e61fc843888ff11fc28b476784c21d9a4e9c44902c6119a4c4c98913a52bf622484669467151c5194aaf83c60712556cafd15622abc5564ccd83d232f2664c2c3066d26a62ae85591351313e2ad855d1341265e26284bf132d06a60d48c4e9367131425f89b2998f065462749758a8638d236dc26112e9197613089c086530d341fe865d065213cc36d4cc5898a0d341ff8d04997b098411e4cbb9b8624aa21ac3fd08691b5610f86d5046532e602584648dc300c43704a3d8a26051451e4cb7815e0372643c01d190d32c61458022994b146470b4c9f862a111c1458468852f0a5c18746198c3207f264ec51f1c312f3e06c8bcf03aa3322298c531198d26264d5825f13113266130827a92eb270467b8c0492df22bc461834d116125b62a28c470a2d22564b6896e911724e46c6897487070ffc1c14889912a22244454c9782aa301264ac5471c69324e28c8e76988f07cc623439f873e0e5428b4c8f8a32359a623c1f5004522561318267112928e62948a38984314a46e04c0b89da0dfa601c12b13170ffc5a6496f9316099c4b74b4d869a10d2538cac5169a061c5a24a638a8e0dc40fa85168b0316046888a63082e29c25e7c547179d2f7e66683ce979b098411d477184be1dc259bc1fb051925b6131826112d902b605580ad0a2d2afe5e68b3703162afa5ebcd31181d297652e8d9e97a305cc5d84bcd8312064c55d4bbf86e60c425cfc543090d09560ae8254896710fc2594b9d84de18925cdc26f18b92e262a28486949f155c2ac8a4e9707098c13c42a785520a9c4ef458585522e0a138c27109b216125c1c2a713ad287e1fd8a1e92cb15641fd8964829b053422e4b738a86145c2258dd696530acc1c846e78a521b9a2eec5dd08b91a460ae8d8c88bf1a445db820303fa02ec27c845f07212c5e26184bb12292a861fe851b121a1a0421c84591ca12a4604c835294ff163453f46418c8216f2547c58d0b09177634c85dc950b16346bb4a81893e2232481c52d120529fe26a84da94ef079c72c422984521552535c0bf1bfd299e1fe80bf1b51117e14d845e8d131a242194a5d977e3b0a52cc559151d29461538dc2949b33c46974a4b8cd210fc6924a4182e611da32dc65b065128fe2ac851d173a32da51ec4650096059a51cc54f16fa15f251ac5191ae928ce1b785169463156c2ac8a18945302fc6948d2c87070d341c14a2786062dfc1f084f7082612cc26482b8944735342324211839e0844127493b87fe0ff449d4a218aae15645424a1b83ae37424e7c1e712f1250e09e85990bfa3092337c4130b0d1976151834d06fe0ca432e866e91ff14b465a8dc28d1b1a342a748ed91da131425e88fe91db))) (q (ReplayFast.packedGroup 6 0x2a3454480ed15b6120c16f819905c2047c02b8ad30242026c6b885d50bb617645f986350b6e09a41358c7b15ae03e45548107033e067400281dd00b9041e26680f383ae2bc2076c05715a6048404d813f040e08942fe8631184a09a40ee8bdb0bea17646b840af80ae2b4c090809b015e041c1e880ed0136015c5698121015e041c03883d101e62b6c103813f17ea1b341828c0881e701c402b8ad30242013c0798d190d0a075c578819908da2e9457484b109a1066602b8ad30242064604d801d17ea047e102817e81e7075c578834501db2e9457440af80ae2b4c0908071009e2fc404380af15b6075c67e40b398f22bba057c5e70c6a18042f18bfd027e081c0cc817503ba312a02bc09b003e02bc56a806f023e015c57881cd03b2074c0eb8adf15c62b7456d8651046e01440598ae707522bb468b8ae918b60d0c5f540b380ae2bc40eb8adb0166074c56e813f002e073456f80ed151605da076c18703222aa2059c05715e2075c56d8051015e2b540ec8ae303a62b7411b81cd15be194408f806f0136007c2f88bfd0bc235a4326405781662b7c0e381c915ba2b6c07985f100ae11b42fb818513322aa202bc0f30be202cc56f81c915b601440578ad503962b8c0e38add046e04fc0588257023e01bc2cd85c704262b9c23a8dc7030a2b84554808f00ae2b5c076876e842702cc56f81c915b602bc56a81cb15c6071c56e82370162095c2648ba90b122bb4577857908e22692079c0af15aa02cc56f81cb15c6071c56e823703922b6c09f811f0136007c5f985e1033e041c2588d3a816702cc058801d151a2a242e68adb01e62b9c24180db02fd03ce2e68adb0ca21aec5548d8515c202bc56a80b10166007410980f302fd36160c98aee8d77005c0c845cd8d7619441cc8aed0692173231bc63715d5173608f8051015e2b54037864d17f617345f0839d15ce11d46c28dc6823f02bc56a811f07322bb26b4c107068234ee1e8831715d1344e2528aea8b3702c40578349068e2bb45d48ae6890711f4241851681e72a24546847f15e20d1c236806f15de0bb4079859a88ff11ec23f4b8d82322e32681c33f0c9933c60c38d3a85ab2b9c16a846f15dd0b56573828106760b8416a8c7797f6199435e4c3795ca2b9c140833b00a60b8425281cd15e230dc56b81c9038e072c56d8add15c611d408b8e1b18a130de573833b15ca129407c8aa9039210dc56d8475186e31da629ccf105a52a1e1cb8ae69333062c57744a58126025c25246d785c6314a328c095012212963288ad683232664031411b83a207540e58add15b62b7c038813f0dae02440b7811b05ea2baa07cc4a515c22bbc07c819115b1129657780fb00d6306c57582fb15b22b9c2528a869a030b8417982df05122b9236bc47103b22bc204ccaf1067e0264236839d15a6013c090800f15b6073c56e8d190d0a134c2bc8cf6801f04840278207001219345fa8bfd001e05e2004c00900161b5a2d0c46d05c20b6c57380530b4133f61268af099ef0e5c5764c6f85ae0bb45774b8d867a2e3262bc47115dd3146038864c97970a346814a919c662b8207fc0ff00d12a2e2398aee8d43005c68044a585022a2c19d82d308b212920c8c1910ca32a4455444a58ca21a845458bcb09492f8e049805c979711bc578847303ae2b6a548c0fb025d2a2e17582e315522a1e5c98ae493770a1c1418ae715ca0be4714499f80e2369235dc18915dd18de0ef8aee81ff03fc57045c5812a046408e44a783a22b742fb85f90d6e13442588ae907ce2e9208dc08108e206242fb85f90d6e129c258811b15d1129e628824d867e2baa08ec47103120934038811c849b05bc09f811d83a22b7208dc18915d6077c5738ba5023a046c571411d824a047457683e715a9046e57581df15ce093456a811b023e0d5e56983a915d90936238808507ce2bb40918ad3015e093456e85f70bf2199c35b83570836134a13bc00100162f8a079c0f315c1077e04c833b00a60ba44cf81df1a26064c0c4818f15522b8456d8ad901f2075456b8ae3022e09dc67e827f001a0a1c2e28ae906320c4213bc99f03be344c0c78ad903262aa457080f915ae062456d81d515c6045c04c833b00a62fec3268071039e2b720efc1df032606240c78aa915c22b6c56c80f903aa2b5c13b8ae283bf267c23782e901320cec0298a871516077c35d82d50ca22fec35086850cca12942538c6f09a635a4548835707fe254c36c86eb0c6e3364326826508362f2a35dc099133e077c23782e90676014c00682d70ca22fec35086850cca193425384d31ad22a441ab826508360ffc35d499f88de0ba419d861117f60b5a09ac33b15d503ce0798ad701da04d2079c11315aa03cc65b418595de061456c8c5715c126660778ae09313270467b89468eeb136427047718ab2267a2c0c57d0a5216021cdc9bb04c226621c9c39b0726145a3b5c7670ee21dd23b3c7670ed5225644a89889ca70efc11947839c7e1e0a728c73f0f7202fc3d6499f8ab615744cf45fb812a17ea726c5c11c8f175c6404e4580360b7a721c82d0cc7127c3cc435386a6198c32b8308819f01240674d638636358a720c56f1731307660e835295732f9c678801105a529c65388b33168a060c5624a7194e2062c0c28ab894e32cc40c88aba8ea31d4442680bf0fb51da655f8a708ecf) (q (ReplayFast.packedGroup 6 0x47620b868882370ffc1a6865b1699044601e8068820f0a6418a40ff82b607a45ec40fd8b262e02068c59301a103e625d8a4a81e7147c5b840ef858a3712076c4f11709035604d80d50a5629fc52a409b81aa026c36f40d5813614a44ad8a5a816f112c16e8484813714a404d8a5b0a52255c264852b14ca29a406a8d991aa6012c0a784450a4614b44c084ef0a4e13ac05b81fd0c361a9406b8d831ac2311c076802302c6242425f84b5032e26842b1839281db2ef464a40d7841e05ec5de80ec816f14a446080b709460edc4fb40b78a5214ac5328a6901aa36646a9804b088a148c29689810a4e2a9c05b817b01ae03b664a8bca81af07c40fa82151342074c0858b55169208dc58940b78a5214ac532852d1302149c6c18d61188e02da06ac52912ae298429488c1097613bc24f815b149902de294852d1302149c059c39d044502be274897e813714ac26a88588133007c6e9408586ce14a41c8829b12bd020e04a8b8680cf3a646cc405d8a26141410f4057867a049432a400f81be032c556400b8ece1dac13182670ed9002601d8c5e800b05045e5400180022b8c00480051552003c02b8adb030e07640338af08003000402e808315cd0006575800900ba2b9c007805715b6001455481870ca200040578add01322b9401682f1010a172413b85b100e6002c2368bed15d233b40ba820503a22b8c1038ad3077e037204cc0af15ba2bac004805d15ce003c0028aa90ca20134144809b0c9a074457181d315e2026402b8adb18ae1c5a04dc0af15ba2bac02e8ae7001e026c16f81d115c6074c04c40af95d6002402e8ae7001e015c56d80051552061c328804d00e2267c326846d0b6a0214572828905be026e0028aa9001e015c56d818715d616d40428ae500ba0bdc5734085805a0bc45f14083824204941ab406782362bba004c009150e0176575800f00ae2b6c0028aa9030e1944175833b1516165202bc1d7065a003e56f800f15dd00ae0c1813b00562f8c0b085ed0b71003e083800f08e202da007c00f039a2bc402b81c915b612240e38add1a26072c03885f715c62ff41cb824d1a1a2bb202bc107039a2bc40028aa9038e2b7468985f717da16c402e8ae7068e015a02ec005155234040028aa900ba00b4572828905ee0b7a02bc2ed0b29003e0028aa90316041a002c067000a2bc40578adb15de06240078ae708e6001457880f915ae074c0ec8add15c6015c2fb4067800a03ca02bcbfd0c222a4a007c0f915ae001457881d915c6045c0e98add00e2073456f8aef03ae2b6c0c480510ca22bac54986110c1a2ff432a8bdb067a081c1ab400595de0014236846f15ce0bec7228066800b2bac548800515ce2bbc0ef8adf01f22b5c17e8ae505aa30dc576400595de0004002800f15be06240c78adb15b200f40a0802305120a546c5400f800a03e456b81c703922b740e58adb00e204fc0c28ae300a22b4c08b820715d605e42528bfd1a0500160078adb06fa0012007c0f915ae003c576811901062b8c0428adf0ca2015c5494085801e2bb40418ae30af20d240e38add0bee17e435b84d281070d2457780f915ae17140e58ade801f03e456b800f010a045c0898ae3094e2b52007caef01f22b5c0078adf0ca2015c5498ae3049a047202bc051000218443068bfd191205dc6be8ae902722b64148803d0045003e0e38add039617dc57185f50c661a0c02b820715c22b4c077800e80af17dc2fa86330be2195c000808301361b1402b826a813717dc2f88bf3027e09840cf84cd1a26267a041c0010be609a402bcad5046a04441e883e715d20d144dd830a801f000406e83a9040a2bb42bc8c39083e1b1411a83d102222b52000c00115ce04d40598adb00022b9c02b8ad31a26026c5788475001e2b8c0e58082813702cc56d805715a6026c0ec81d315c62b740908207188502ce06a8ad701f22aa4059846d00ae2b4c02781c915be19440e78add00e2075457181210c9a2fec0008c6f15cd035605981cf15ba01c40e48adf0ca2015c569804f03aa2b8c090864d0bae026c00b8be701aa037c55485a100d102ce0e48adf0ca2015c56981d515c604840e78add00e20642057c1cd15bd020e31b8ade800b072456f400180ae2b4c08f80af15b6015c5698005040e2b8c000846d010602cc55481cb03a22b7c56e8651030e267a057c0b31552020c002805715a6013c0e481cf15de2b7c56e81d50ca2064c5718121015e346412f861303c102ce00082db002e03fa041c39700132bac19e8aec80032bac67b84a5003e0b7c02b8ad302460cf400082fb1551000600f82df05c2015c569809b00122fdc5f385d9000234da004c00500ae2b4c0728ae101fa2b5a002caeb19ee129400f800505be11b41b8805715a6026c5468a8902460cf45fa806f00122b5456d80b50905001606b85d90b6e0bec554800515b6072456f82f701662b92002c2fb1552035c2ec85b70bb62f841708199000a2b7c04180ec800b0b844cc800500b906660c38cf1000b00140ba40d780ae2b4c06b811f824633da06bc05715a6026c06b40ed80ae2b4c027809b0396071c5718add024201c41128d130c9902be0578adf01da041e0e48ada81db015c5698207027e02bc56f812100e2013c04d82250bfa18c4326819f04d6133405bc1cd15e102be0578ad5016e02d4038801f003a) (ReplayFast.packedGroup 6 0x3760b082a70a6a14842af849508120db42138e610a7a0dd41f982991d060c4411583ad003e0f0410b80dc892b12540b0437582160dd42f343ef88460fb45df83ee854f05841538409092b109c27142a7904e058424a8533105a109c29e8981049a13b42d186cb0af209341538a0d092629622bccd2b13b627ec456849f047514ce0b08423080a138e29e84e289db130425d89dc89c714fc2bc449588022092225c3fd105510e663383ee861704ac3bd42958e9a13b4271423b88020aa418584eb09da1a6c6e64237852a383a0b0c827046e0584414858d0f9e08a4359416182c210543fe8a7f105220441ad824d105a26043e7882f04761f9a0b0c2370a4205842068a5704b610962c681e30ee908ee21e81e904be14cc4b38d410cda185431c84bb0c563624761827904f617ec11d4237904e20b4414823707e312ec418423787f208da15cc3f9105108de1ad87cf130220cc1f8897f08b21d320b0c24d02c2275c4c689d513b2277445284bb07f226042d18bb7126505860b0824d087227844f289e9133e263c4d6830309820fec2c68981092a08a43bb82b9084a278c09586690db238f414786a50cea08dc2254495931e26b44c089710b46188c4b088a68573266415c443982c209342c28439092a29fc4f84495887227cc15484011152125452c458593de0d6c2c2853d08262e2c501458593de0d6c2008a011406110c2c286c10571161618184bd1302353a0b0c161104908e624f8491115905861268981047227bc4f089f50b0a130420085a30d96177c0b04239849a0fec11c84c1132227ac4b2899f94fe279a4ccc4c91c4126462608981133125964c08c1084730fec4c8824d13022794502835b140612f418189651716104c29e8a010a56110c11c8e3c9323264c4c8898f08730aa4260843892673624499499986b60aa4200874c854f27ac1538a049303156441849578a7e32ac65b8d5882f705ec5c4492385020aaa48bc40719a524362b884e091970cec16948af8ab6339a344c1e70d110206040805a861713041854091811e024461444f1897a25fa24dc3bd1ca5124e249849b14f21284504449b893612545024493915e231c24988ca891713c45688b6b16d9075e28985090916075c30444f19bba13c456749098a46158c48b8e36871314940568389068923de7068860918b12040e484de801b2ae40068c52849f0964127451d8a36147452248c196ea0e4245eca3319bd0dce1ba8373004522de0e481d709bd2266021816a8b8b0ffc3d0453b8aae15744d540e381c62b02125c24b0a75099e2e28267101d1fee2928c548edf2ddc5be8d9e88ef01d423b476d8eda1ea424887a48edb125424f88748c27184c4e98d4c890f142428984868ecf0cd46e783308daf1b5c51284c512251b5e26184c111ed1b3658b8913097e29f2362c54108463792360c41317151aee14d846a8b2b165442146b78a5e105c5e046b38e9228a43fe46998ab61574491468b8a362962344c52d1b4d1a1625d884e8d071464727465184c218ca31dc68b0c7604ac3288bc28cdf215c0ad879e8cb720bc24c87988cab105c2c346518cde10ca2f7c08d0bdd193621d84688c6f110c520463582fa135c5cf463384f6306460746138c261192318ce3f10a502e628980b88c37204424e881a8c2732bc0b2846a8c23274c51145c58ff6099e2e2882304ce1f922f7c31d067217ba306c8350bef127443845f59bd21d522f9c19f0f95088612e8220847b097c11e45f18bc2098470c45ed8a2608522f3c53b176a042a20ec1e902b610722f0ced31029066e256819a8bb728dc25d8a3a8b9b26f426589be8b93378c66645c7913212ec44d45c584be30c209fc4270a7e04fa166c2cd0721170e1198214862b0c5443245b98a8e311c10a45a180d22ab22cdcd6d07d5165625e88788b1312f43ee458784c21b9a2bcc5271ab114de25e886c8a4f0e645bc8caa852b130414a42698a5e09a214cc2991a2d13c61748aca89df149471344e5893e379a269c3411b1d134619d86d6813710ac04d40b78a8602da004c0f7001112c62078b28894f02246ce44a5804e3412241c5431ac111de2038cac88eb155c75443298a3a0ca2225c3fb144d10b62ad84e4883f0b8c634441d897629321f8c51f12190f7e2ad8aa08753130451f436b87f20f7a1abc49d11890d2e20e8db2868f146428f8954868b011c5e34337865e31ca196c3e7062d0c563a9812b103d0c2e1ff82a919ad0c1645b849f14850b7664c8c1919650b5629b8e4b03ae360a14bc6950876116a0d1c1a317450a5620088bc81a3149406842918586354a13bc84917f109ae2b98b9884d3110c265847684af046408b860e849b146c28e89e48457148429c82970a2d089615d8464819b0e3c066421597de0882072cb191612039455d42138a5a13fa0eac15b03a9081e2ae81ef0d8107862048d5a83bf00c415585c300ed075628f86690ad21a6430e8df708b9067e1308a3519661b9c369842d0c7e32620cec51f14cd06666988cb2832f0ff4742419387fa147c5354191845a0f04115418f87fe0daa001c33b0005061e28981f503e6288a0c2c0bf102905e61a584190d6505de15d846a819b012406682ce82c3302c2a74141866e102418b8332827f2eb42c341398b4613c422d413583a60764127412598d60fc208fc53f151d))))) (q (q (q (ReplayFast.packedGroup 6 0x12f43d346918fd212f43fa414182822f940bb468d92762514200893c8d0f214c20088448cdb205420088128cc71abc3f5459b8bc20df400286af0b3517162e2879a8cb7212c200883c8c470df43118a3486fb2ddc369863f0ede0df45c146238c46237425d88de8c4712fc26189848c3723ec46b460d8fd20ffc3f743c7878e2192304c55910f5171e06b8c010b8d135626a879c8bef150c6a145c78bee182424f860b16ee1b2430b85c68c1700143f846098c121e8c34887908bbf177c71d88b28c1300143c945f78f1e127c3df45c78d261f622cdc005150225da2c2c3bf01ad14ce1fd83ff14a9128e221835b1205087e202858481af035c10f865a81af035c10fc21f000a128c2228467029e1f9c6c687ce89df13bc47484bd11d513be25f84c513b9128e10f8e42890b098c29986e68497108c125444b9a3e272a125c24b1bc90e26347898a843f112c1d784850896087c22289d319aa382c1c481f70b350e26242821f0a9200141168a7f13a6112c2228e0b19aa008c5ba84a304ea33546cc8d53088a14942a18bbd0712145c05883b507be38d409b8b1b155a22243b5449d96ce1a1c56382ef1599121610f844b088a36645de8a3d09dd0a5627982948897127453f8d99029e112c00286090bee32cc25186c90c2e171a225c49d1b32053c6a9829b14fe0e54002860b0946112c44585291966121436484fb0c2e07f43e7460b800a182c4498d8d110d182e2ef85291966121436484fb0c2e07f43c84609929e36344be45f79106363444644f389e60dfa2cdc5631b32354c02584450a46150c2cd45df87fa1e822edc3fd10d1171e4b88ec31269166e1468e3688ff11fc0df453396ee1b4c31f876f0692397c5c1811901051276299849d0cc514ce299882c8b0b1444211859a8907073c24142bb9d961f4a112ce35093235d20a0c2250576111c0a0427384e61364542457f884e31c22bcceb708262cda26ac4010f35065e0108196892f11c43af448788c622f20cbc01f0036065a241c1c9037d115e3d5849910ed0d1600b82c908ae335429184650a22142c2828344800b00141cac5931731065e6a68caf08c900162418549032e00140c385470466085406d839d072a184c2438bd3177a148c0a38ce91a9a0bfa243c46b15fa3532242ccb506fd120e1df800489031f04262883e800b001406b865a88ff3ab40e0447d988e30b222bc46b08ce0b24657445588ce0eb628983ac87bf044460b846a875b141410a4393856a11920bec46b056a1a7206bc4a3092e1e92002c549032e354c6cc804b088a148c00283cf19aa0d945de896c800b0ed42a48197000a354c6cc804b059605f424140059aa60b0c1e78d531b32012c15a8c470a46111406b80050ad639fa002c4450a8a148c5318393000a360a06bc0d90a8a32fc06b8226835332cc369863f0d9218a413081990352307a1cdc4c11a5d0d5e0808d14861710142bb4197832e0c143d1849910d509364e48499113d08e611c824c860b15243b6424d9192126453d42398922127c466422186ae08e41ab824d115504962038124843f128c24e87a2823b1d6c08e875c843714942b083670a2d070e13581c2832f05f40cb82db09ae122210cc1bf113207020cbc19706ca14942a2821b099213543068c210826087c24083ad04322ef423f421f832e086c26484d50c1a15241da8233147209742a2821e8437065c1da839b19661b4c31f8197075e086c30483970a9208cc30d8137060a15fc13d421b8a9208cc2a2821b08261b9c1cc82208437065c1d7862306ca151418583ad043604dc182860a8617149423e8bbd0725065e0cb84130616132426a8c210c190e6e53f860c861705f46eb8196860b186c71a849f09460c2c4fc41978a7a18342ab868d090a0c1426481e503e2186c2948cb314721b24130839b0c2e177c0fe83df032e225c24f89a287bf171c22b866c860b1214264853d0d1a1524243848117be0d641b683df19661b1c5bd86c90cd6308447a8519082a1a0422a83050bb612ec6da8a2e88ab0dfc22a8d6b0a67128c3d143df8af2161429985f713ee283c50384bb07bd19b62518992890f1214264853d0d1a15142a484870cda089a243c0d9079d121634685450a920f3c06c84870c72231424244878d1a15241e780d90a7a186c2a28487044e097426f81db04f218f43658cb30c191a6e0e584de8d1b135c4ad421f843a087c1ce8c7e8cdb097451c860c8cd322bc42346398a2211f41d646238a8a122424380b28c2b036c06444ed89da20b22f3c52907ee105c346439b873612744c74345868a0e422efc921093a24922c2c939093a258a2bcca6f093a27fa299c9ed093a291a13bc36704ed138e1fc885684ef14942b08276892b0ffc1fe8a1286df0dbc5b9444b8896209a1dcc61f13950dd60e081471131037606e83b3057320cc06e882d0572157c2c684c10532209215cc82d0f9e372c3cc429984d61fea126c499140108ae41583ff104908a614d82179216240a06ec82701ba08ac126882d07e2163422589810b462edc3e782170f3208a40ad8ec30fcd037641980dd04560934416844b07e20a62153c4c904ba047a14cc9810b461b2c5bb8d2b0fce2e74417422b87720eec3a480dd045620cc52487ce845716341fa82b9084614f47458956842f26043e7882b03261d220b0c2df0759) (q (ReplayFast.packedGroup 6 0x8a62ac84bd06f2084c24083f5116a08a448243798ab20de2240c5590d6a084c34680370929114e0b9879680c7002c031444b829e246a103c52d0a322ee4257820687bf33644a18c8c87af12f44704379897a100410942db84c60242153c7d107f61f52125c24b0a2d0a162ac85191cf109f6296855909fd00ae01587f5005609f4135800b0a5a152c368868f0d92185c3ee8ec31a661e9c0a7815b0176304c4368daf001e171c2ce427d8056207a0c6c15b1d8500ae01587430056002c0c681850f9200ac13e856714921faa13ec00b005615644bf83f50cc60b6c2c9856104d6365a0c6c18d026e1524118802b08a6002c59341cf89761fc20c2c7c90fe21e4c21f84bb02b617720c0c14f017636ba048c52d1d8616a40c089ca80570a14005802b012215241188185039e1d040e787910f9e01641ef8ac4839f14b42a586cf0d3e1b2430b8ec31a66053c6cc81cf075e1d442218a41044a132413e86df0f0509f653b86df10a5073e30b83af0e7a29dc3ce41858a5a152c36486170f9a06140c6c26b0b8d06166998747030a1dca048c52d0a961b242a48231026e02440e7837909c204dc296854b0da618fc36486170a9208c4761814f1b320a9c13e8181031a2c64558817f003201a21bcc5490a3238d41e787910c2e15647618d33029e02ec6d787990f421e6c662878e839f14b42a586c90c2e1e5c3e686930f65024609b8549046202440a781cf1a3613820e7c091029e14b42a586c90c2e3b0c3e640918a920f3c6cc813708a214b42a586d30c7e1524118837901220f5c240826b04fa073c58a43d7826e14b42a586d30c7e1b2430b854904623b0c153826b07ad0a9e296854b0d9e1a7c6ba8443044a05cc5208757054e112a1ebc27d039f076c0c081bf039e2c62048c1370a5a152c369863f0d92185c2a482311c6a09ac3c88b15034e14b4699827d0066076c0df81c5039e311458c8ab1027602442f443798f9a14b42a586c90c2e34cc05d8daf00c726c42ac84f1102500ae1db8285001614b42a586c90c2e15241188137164e38d4015806309023b0c6998693029e003c728406380160a140158549046204dc5938e350a5a152c36486170ab2018c0a784b31d8633fc72b88d906f1018e2ac800f02ee0f5c1bc402b8a9208c409b8b271c6a00ac0a780630966346c24044b38a9208c46f58d44805736640d3802b13a605fa015c45105c211ac5998b4517222b140158b60850b14b42a482310016152c3648617050a12cc6b28d330fb112ce1d7813709322c9a24ac495146d0a16305800b0a5a152c36486950a9208c46cd86611baa1524296854b0d921a546cd8cfb05360a1431c84bb0d4e156425982128c7308c431c4661801614b42a586c90d2a33ec25d86170ab20ebc10b8639826e13862408b268967164c1fa811d18c62e3c18084b3177a132427081bd0c4739042bb428582b60a143ce40378a5a152c36486951b3633ec35384bb0d8e187c31486170ab23a147628285006d182e005852d0a961b2434a881b1b361f340ad87968c0315644bf45c7977a03422cfcd6f041508de11b886c8b3b20c43a98865180621021ebc4bf097a239a1eac8b504250de629685e109fd0d8e25f84d8850b12ec5bb86c70ab214b40f383791d0900de01b8cd9087e156429681e71a66054c4818c3f050a02842cf859d0c020d8c1ea83d7191a08f4612459b916a1a0228ec4c508020a8c14a421784260fd410b4509897a1eda24bc99711c5059e0b3883888a7125c3f242179b1a0a6c22982168927147c688444d8a0a18e2110c221092503b627480ec8007023c001424b8a12092a0bdc44d02f50e4e22383928963146428e436986d212c22c2c51f1a15153e2ac8ca08273146c09c44fd8ac638da24fc5191b5903fe24f80fe89b30ff427f432985460ca207cc55901f103b62b280ec89af147c4b344418aba1b0a1d4c40107510a7e14f844108b50c5618a84bb0933206c3a7812b10c1125e3f7812b0e85120670387d68453154436486170d2a156421f822919f5115e2c98ca8846f002c4208237109d0fb618881248497145412583ec86fb0a6c67d43798a3210fc4af837909f90d161fb885685b71fac1fc87ec857f216c1fd8840849b34b466d866106d508e62b981be844b132c3b742198176245a0e0c84d07fa218a0b3c3f7107504763e984010fa1035e42784011081018e16d8445143617da007c2bf08d5002e00583b101ad002e0b3842502ce09ac06b80050a92086430989d3002e08e44c3817f072a16141178063026e002c0fc81e30d721da465b81091c6a003c22b8415023a125c58c400b800a1524117813704d6184c00b823900c6274c0bf800b001e0e7470f81e300fe1da40e08793032a1e545dc87968017001413a81370016089458d42398bee395c0e781c919e508660b380d7000a08e413582db043108e64c38239049a00142a786c716f6187c1a284990922188c44743458a921db4435421983c6135c6e88489089a073c10c416782ce0c162c68e7f09b2047a0b3c39502ce171c22b424d849a124424f88a082cf166c2e380d7060a349415f844908d605040b383f50901059e1a28166860b171c182824d06fa182a311c2631b3e132c23889cb0fb9166e2e384570b8e1a742e380d7000a05042cd83050c46093234eceb3090328d424084990f36) (ReplayFast.packedGroup 6 0xfe43ce40a584de1b1201bc4e3109500ae01580370fe900ae05283bb0055029606080b7014a00dc331800b006e00ac16180c5029e1fbc1fb87c90fda031e10c8242818b36bc66180c5018e32ba060c0370016061205bc0370fde156400580b712fe00dc25f87ae816f00dc3e4800b006e029410b80b704d600ac2a886c716f61b2433586170fd6348437d86fd018202f41df87e701a60dfc14d829d1aa61fcc2218c8f03d616642f185fd0cb2044c29584928227002c2a886d10d1e1b2435386770cd6069c3f181130fda093413887f882270c641e882290ff205e41838c251c49034e1ac84fb06b607f43f6814f081236644a887f30ff2132c48c86ab08260f5413340b7806e156400581cf12fd029601b860d001600dc2ac869112fd018e42783fd10c900de01b80630fba14b4005854b0d92185c3e186930f4d02462a586c90d961a5409c4063814a069c01b800b0fba034c2288523016e018c206809108ae202a048c52d0a961b1c30f86c90c52185c68d81e71b4e00cc12f8b6f012217aa031c52d006e002c05b854b0d8e187c36486290fba346c0a781e71b4e02940698113109e047c405855d04be08f471180630b3d047e01b802b014a1f740698113109e21941fe81e7001614b405b8da7017a1c6c2a586d30c7e1b4434786c70c3e2dec06f827110f6367c5c185311cbe10c46dd411383ce14b40058da703023632069c03710da14b4005854b0d92185c3ee818d0f4d02960528037016e14b4005854b0d92185c3ee82170aca044c6998d1b0066053c0f386c70c3e00ac06f871b109e018c05e8d9910b61e9c439815102e62f441df836d041a082443d80d304fe14fc2138160814b00dc10b80d7108200dc052884e822700dc015852d076a08da05bc037103d0296296800b0a961b24335803700561f74283829505460efc4c040679b5e0b0c6ff81651181018e1ad88ff12060a6c326403780ce002c01580df076a047c01b83bb014a1ee43de852d0a961b1c30f86c90ab2136403187b0814b14b42a586c90c52156425f8dab1c32084a031c62904be08f47118113014900de015806300ce002c01b811f016e08940d380df03de09ac1dd852d0a961b4c31f86c90c521f5c09d880483df14b42ac84d90a961b1c30f86c90c2e099c6538129014a1f2c38086ff101e024424240a58c5214b40f7823d040e082c052835b17d10896135852d0ab229fc4a883f5081213fc296854b0da618fc3648629044a246c103814f06b6346c3ea42258f96202440181e7192504ee2258d1a823f00dc03180670056089408f83bb0016095c13e84bf02761eb213ec3b50ab2084c09d82ba84af0ed4296855914fe095c27f84bf045215643e087ad09461eea114c4090451047e1da83bb0a5a002c06f811f0016156412b84ff097e1ee212bc3f5082a08a62bf842701d108960158063006e158c291852d00ce002c2a586c716f609ac07e80b7044a09c409d895d1b3e132c4ac85431aa6366422282b5058e058c27e4225801600ac0318067006e02dc296854b0d8e2dec138813b0fc2098c281869708261f540b7c07506da372209dc52d0a961b2430b8d1b1a66053c05e80c11b3208a468d81e70a5a152c369863f0d8e187c5bd86c90c2e098c5c186331b3e2ec4112825701220254266813b0e2e05ba114c14f1b3214b42a581e70d8e187c06f871f10ee323c1ae87ab02a205cc10440b7876a037c05b811e82b300e455d411f8a5a152c369863f0d8e187c5bd86c90c2e1c2c3e988531a66098c5c186331b3e2ffc29840b784d60ed406f8a7f12a21024296854b0d8e187c38587d3109a1e7442381e71a36323c0a8815902e60d84114403780ce00ac05b83bb0a5a002c2ac83b5006e23ec27f40b780560eec05b800b0056019c135852d0a961b4c31f86c90c5215641da803709fe12ec403811f123502de01583bb001600ac03381a70a5a152c363861f0d92185c05b84bb04e21f6413e82db10e109f629681e7187e1c54242887084e314fc138411f829e346c3ec40b7876a09f401bc2bb006e23da033c02b07760de401583b50ab214b400585e1016e047c411854b09fe1b2436386170cd619dc5bd806707d60ee42368d5309020a6c65d43eb899612ac240892d1c7224aa033c9b71372019c6da411f876a14b40058a7f023e152c1dcc6cf0d3e0ee4497863711010ee6367869f0d92185c24086370f2d047e2c6853f0bc2132408f858304ba104c1dc85590a5a152c27f86c9095619dc1f58c6112550fae363861f0d92185c240845313950ee62968929137a22742a5817307721b1a05bc37904d6018c2048951001600ac29683b50bc215642a584ff0d921b1c30b862916f6208c05b83eb04ce15f21f5c4ad09963684240891e816f10241b680b707d6364a05bc4c90996120449785431aa6111405b82c712111206761814f1b322072033c9291386019c2e643eb88260f5607483ea86f300ac1dd8217001617842ac852d09fe12ec40d406380560eec031435f897a19a2114c35f0411018e29680630ab200ac06f800b042e3acc27f84bd0fa22ddc363861f0d92185c2ac852d03ce346c699814f0066366441b80bd0e0e1e6c41f81510886135c0b9835d0411085e1da802a80c7018c296800b042e15647598e9f09fd085e114883d16ee1b2430b85590a5a12ec4af821707a9))) (q (ReplayFast.packedGroup 6 0x9bc260800501221f742ac84ff0a5618941514099805602140f884c1000a02641ff83fb031a06c40898d5701aa10840f640d5857e03544af41ed800a21ec4398c0f0a8a1b2414b821a822700ac00284c1029a057c6ed83ff046a0a6c15282a1063e0864125891102260f1c3888529181e245c36480bb0d4e369c0f683de849714941fa845684331ef41e187b48363130400287e1116a0a9c60786c90d2a06c46ab845b0fb610ec2a2821a83630a9415b418d8362135204cc02b000a02640c6802b000a13041ea809101760a6c48b88f512fd063626083ec813300ac00282c9000a13046528dcb01220aa445d4085898200ac0028099010a157c2a0818d04320fec125837f02260f1c2a88d3d0d9202ec34a837c86ff0014062809b057e152c4af843f06fd08660c68099098200ac00283d5012202ec14d89170ee225fa0c6c085005606341fd84011d660314423418d8132034e01580050982372c04882a90f39021604c802b000a0f140c680850432034c210c95f0a520ebc48840d3875e0f1a042c80f01a60d7c042880a878b130400283c51b9606346ed84010d0e2004384870b0a52098432880838c1e1aac2d4811901050f16260866d194a208a04cc02b000a249c04c83c5116a031415343c58982099a04cc7dd09820b241f688b5054e1f84042c085078a026210fc525043d092e29280d306be087e1b3821f049510462ae897e84330a6c1d7891102260864273418d8982372c002809107aa0a6c05d818d122e313c4bf418d8982001404882a903190b26260811d194a0b24048c519012213ac2748d2687df162449f437d86fa245a1f4cca50c620f521ebc4c30982234a1eac68309d213d46d341678226059a042c40701090e9604b8b8c86ff1b24363829b0b090de674f886c86b7372c26a8ca485930aa44a742b787861f3a151c9410552252214acddb0fc109f615484608363385408e418f994a21c209fc401054606c208fcd9900b902e606d821480bb0174057c27300550176057800f0056002c2a48547075e119c1da8551026e1b24368868f01721d5c08f826b031e0a5411984830592017454e8c9f1caa0e6412e827d16422c34592813f1389047e3ab891111f210b413e83ef0ab2262c53a40b9805602bc1da84670016152405c826b031e120c60786c716f60ebc2a38549052a08cc164805d04ba047c1ea8ca4831f142c2a38139076a036c14a40b98056002c23380af001e0ebc2a38549056e02e41da8295031e0b260da839908ed02e61648547195e036c1c583b5071e02e41bc818f86b6059c1ad8557194a063c478841706fd0de62ab81091ab2104c0c7858706bd0d6e2ab8113194a063c47884bd098a105c48342b7936232944d98422852b08cc2f641b18a3206c4364854b09d225a20d8c66b074904fe13d86330c7a1b2c2a5852b036212f454140af852a02bc2a48233005609ac557837904d6120c611805c815f09ac1dd80af0b1a254409f8410815f0eec759800b015e0a541ad82b687ab0f5425e8845107e132c2c043d590ca21ec43986b710b50f361e687dc86b709ac241802b01b2151c0058aaf06f2144c1ad822686f3320c234435b84ba36fc0ed81d1037d0ade40984bd103d0a5615b82950056002c759837907aa329409b875706b50de647688d906f229243a5437991b212f42628a490ec50ade29183d700160edc15b80d78a32154406b837887af08942108c6d00ea096a14ac3bf00160eec15b8eb3052a00ac1eac58d12fe0de42ae8559084e3a2c405437992fe156c2ac885a856f23b427785510d92108c33584bf0a3a210214ac46b05360e540058294815f02bc27f8ca50c110a562a886c90c2e19ac15b829511b20de427d894708450ade1ea83d682730b2415b8138836b026448b411f836a0fa4717811e885b13bc1f544238a121f0a1fcc6010fb90fb665287e0813302641f643ef8a321a04652855914590fae4c0822b12fd0a567598295194a214a1ebc4d5052a06321eac79b098a1e3a1dcc55b10bd0e962798680844b164c112437f91de12fc50c43798ace0dfc476427d922209f21b7c497132e0f5a1a5c12306950d7e50f87fe831f15444bf86d111e213bc34784330256063c3a540f9899203e21aec00b0aa10d6e54f897e86b31e141818780868b157c6dc430b944a297c1818a7c85d7051c63242e79d4628aa16dc34510c10b3e28d86e4859b0c0c21642c386ca0ec4166428d8aba15644d3427f922a1a2c489410b98560a3422740d781ae3784365810a84fb146465284ff0a5606c43c589d114160e0c5394267800a25fa12fc5db10a5095e3dc83f90f75020e1a48082849b208409588668487146c6f7423d935e284423a8972846f28344ef830313e908a665b83991a7d085e5588217163908962b0830a842f0b9c58f416182c22ac2109c3a50445038e0718b0a83030604467420d965e0bac596420b92ea0dbc011401f803e0b3a0f7c1ef15750826104847108e62d72104cb3d08de2d1a103cb6116b20c9c57d41ef967a0bac5a041cf80062d020b0c1611645063665288ba830b1274245418191620c0c45f416185e22c7209dcb5d168e11cc5b24139995e11f208fc533142e0fdc50e411387fe0fec42a410b86be20da069c7ff07f6200a062c405014a108c21c831107de007c08540c18faa0fe43e940b78f3e) (q (ReplayFast.packedGroup 6 0xe745a18b09024636cc2ea85d90b7e16dc2538abb007e2e4c5c88b19076a36dc0454009968203dc55d8009076a2e4207bc28b167a03dc046805500062c04017805b0b76199c19d85b10c920b4c008800716120e645a1805300da073c02bc1d900ae2ce20e7cb3d067601540018b01005e023402d85b10c920b5c1048b44800f015400385d906761ba45b48b0f168630f4187400999c62bd407b828b167a0cec01f806505960c640018b0100aa2e4c0788b191612022c08a80090b7903de145800316020b840f7803f066e2e4c5c883b505962bd458c80f10632022c7268b08819f0e5c5a180cf174e0f445a080031602015419e839d16120d2c1a780f7014d033e170832f16822bd4046833d01ee2c2471480ce81ef01b40018b0100aa02740918be681eb354458440df85f603ec035406198ea30d415a401f80aa0b8417c8abb168a024c06986650b6a018400f8abe8007000c1dd81de81a70c6419782bb06a1033e1ce81ee8113129c0448c26805b2aec02a805f094e00b2004c6490ba60b4c0088bf68007000c1df8008815b2aec02a85b5094e0184016caf50ed2007e0dd8a70801300240654003800600247244003803e2cec00483cf01ea03dc58c8abb005a000a047c02b106500b600483cf01ee2aec00f8250800700b4047805500b616ec3338b4100061af45a1401f803e002406740a799062bd200fc0a71612002400f80d3167a02b41e780f501ee2c640e78aba815b01545518aa5078214e433980ad1576118c5a28a7105da1d62069c04900122a8c55286e3019e02ac5e2844512e900c62688031064e034a004c3b1168200241d983b501bd00261da8b41071e2cec004837700aa1de43398abb005a31d42d885b30ba6191449182ab055e2cf4008845101ba0e5c3bf839d1686106c5fb8b0880130b8c1788b3d00122aea06fc38f167602ec02a8323064e0c9457a8d7b15760bc43b282010ef9015606f8055025e2c620efc3af019507360468c1d00ed049e19f81cd168d015606f80551576049c58480e10dba2c02093cb4501be015455d8b41073a2e441cc8b3d16762d0c1728c7709a103966228af480ab049c02a80e5073a015409380e716020394053808f01be2cf40658377071e2cec6a482810192010457a81df064e2d021c3c39d16110bce1cb8b3c80070e5c0018b3c85770ce459f425f86a219945fd84d080070e640018b0884a32cec0e0c2f3168903a60aa86da81af00146ed406384d6018c0158e1707ea10542b08ce480c710542b083f504d6339470b8005070e035c031825f12a20702031c4150ac20fd41358ce51c2e001460785290d8e2dec0748413178217c420a856107ea09ac6728e17000a0e1c06b8063038323dc6ed82ba80c703a40f884150ac20fd41358ce51c2e14a40028c0f0d8e2dec2098bc104ba09441f283cb00c624640e040e9882a0fd403183a101d231c21d0c4150ac20fd41358ce51c2e001460786d30c7e0e1c06b8e190bc219742ef439b87ea159c2bc857a870f10541cd88f70ac20fd41358ce51c2e0e1c15d439b882a1584759852300c60e6c0e08d53088a0e4c4e982c706e625b21cdc4150ac20fd41358ce51c2e00144a8825f181e1b2435385670886132c14b84b504ba243c2f843879c2a177a1c0c4190c05091e2ab8246861f0f9c187420d841a0e0417682e915690e0659582f51565055e43f838102ae1bb446d4381918e055c48941ff8ad2294c27f40ff87fa02fc31d86170cd607fc27d83808107098407f84910ca2376c0414255800a09521bfc00b1c250df650889af04c226521bcc7f710ea05cc3d4416382ca058c011420d841a2ada1adca091422132c50642ff9d060bfa198c04b008a2aba18fc0051a390b26005852909fd0afe28f8da885730e8c1d58146856f0e9c1d08146856b0ce418d86be803f005c00f42a3821a1ae2150c04d00a62b0a02ecdaf00b90a5e00286aa84970b04158824b1a9909be4e9802302ca05f205cc547188e02e4011424b81b616e20a5c5470295087e0fa8e2c833b147c3588671033a0e1c0a786ba84330d9c2b08525109223f20f6c2b5058e311a0d8c51b073506362ab855d11c9035e06b87bc829707d4670413f8296380a089c40f0661035e1fe87b881ab0f4c6c840d38c86248a062c515117900860108c9a814b16ac3d040998f760fdc3de4085823e021441e8091812202641d78085023e2414005860110d9026e2ad897e8123026c005802b010a047c32d80a5018a0f540488d64818b002c1fc40a5810a047c1bc409b8016021408f865b01321f641ea83bb1ac90266042811f0a6d0246042811f000a212c09f83bf07d5021604c80850056029404d80c51b961714002809107aa0a6c05d8917146225fa04dc0850135031604287d0814b0ebc04cc0850056001404c8eb31082156425d897e813300ac00280a50132159c34380c501ad02660528085005602645cd8844813300ac0428005108212ec04c40a5810a00ac00280a50ace0d6c08e40a5994a026e25d8840813310443ff4085814a0214015809904de158c26080d307fe026c45a8dcb0f41026e1fd83ff0a821304002858f043e026c6bb82bf01aa152c264843f063e252a069c099023e1524260802b000a024415282b907620296042802b0132034c1fd84011d66029442340d381a60474042802b0132) (ReplayFast.packedGroup 6 0x5bc02a807d06690156186832d03ee1ae2026c6cd04fe2884410891d0f5100360158deb009a08b443a805102e60032029c5231cd5014601587f6809b00ac3d4404387ce01d200fc01d08121d9a00ec40904b215843118259003a36c403d8043021206840f181bf003e0e4c0b1401f84b206842b7801d1b6205bc0f181bf00f6010c1f28561003e150c1ba401f8ac2102412c8ce5034215bc00e8db102de09b4015887503c606fc03d822d02d637ac0018145056e04d400f404384b2321428a81a306e500760b78259081215841f38043003a15da021c2590a022eac6bf401d83c60074186816f07ce102412c8043175e008c6af8e5c808709640e2823900f6380200ec16f061a0f9c12c801d002e07e45d5897a807304b46948434806714442318390805b354c6cc82d5009630ca013c4ad004b098414b4013881a0212000c8b70bee00a400483bd0a460b84102814b177a000c0138013000a065c43a84730072010c442803315ee2aac57c8bdb005a2fb401185b1004a011c02f83b1000202fc45c4043802622dc00183bd0bee001443a84730012151c0c58ac3030e02ca01cc8b7029600a40cb81630a8e050c0d281d11be100ce45b800900260014001820508a20b840198abd17b617e435184a88067004c002845105c23872016c547028a084c0a34013804e22dc001820500120b84562803300262bec0168b48804f2ef445b80290296151c2918043195e18445e98c47073e088a009c03300122b1445b80290006081422882e1028606e41258afb16b2009c2528d350b6216cc5af8bed0c8a05d400982ad06320bfa019c8b700121da40e3803301b222dc0048769158a2ef4014800300a2052c29182e1169201c41d8812f1a0e06ec5938b0516c22bec68780e7074a02245b182070572092a019c8b70a8e061c111402d97aa1292014c46b08ce0b04014849b08aa036c65740298052119c2248d9900120ef40bf8a71077e08ba014c46b05820ef40bb811f001e22e446782b119f2230c4588401097a1564442819d077e1d82004c00905fa11aa008c875112a004200fcd5d027500465a78b5480130efc60d4007912a2c6a001c00305c2001c55d8011001a2cfc02a82f716822cec0498c750b76199c6b14003800e2aec00f8b3b038200e45a180031602001c55d8029002200242ec85b70059007e5a08011070e01540038abb168a0bd40018b010052024c02d85b500220a2402682de800f004400380df163100460088b3d000e2c640068b3f00062c0402a8b41003e2e5455d81ef0052024c02b401f800e2c64008842b01d62d040068b3f167a0d0455d81ef001a2cfc0018b0100aa00a4049806100b62cec2dd866706a20c6418e80a68023007c0088b09001a2cfc59e80811a9600cc2ea865709a60f4401c8b4307b62c3c0038b1905c21a840864039800e2c6421b81328067003459f8b3d161200440408d4b05c20a1c1a0801f00062c0404e805300e601546f98b390b962cc40198039061219642cc813d03a22cd201cc1d9001a00e2040c0031602003459f828706820154325864f0cae17641848df31672076401cc1d11a8d007e5848b3d001a2cfc0018b0100aa2aec01481ef1a96193c32985d90b7602046d9401196820c640068b3f063a0c6c57a8c831675001e0038af500722cec0088319190500460458b0900220e7400f800715ea2cf406181ef01e235ea061c00d167e0a1c5fd88cb168100460088b41085e025c0068b3f0cca2e5a045c003160200445a0842f012e003459f834306aa391c3324039803e001c57a8011168210bc0068b3f00aa01840ac401f80222d04217800d167e015401c8b3d003e2cec03082fb1575007e01c8b3d000e2bd40088b41085e007c641403985c2001c57a8011168210bc04b800d167e0a1c0458b3b11962fec01c408b801a2cfc1438011168210bc04b834306360d443328bfb119500e6332803880ef1904183403981a6320a008cb43072e01dc008800703de00e457a401196860e5c59e800d167e000c0088b0080ef0e5c59e800d167e000c58082e100230e646a580cf16110036006800715e900360618b4101162c640068b43085e0cf404b8319002217fa006c2f301ca2d0403b8b3b05c60cec0458b19012e01541cc8b09022a0032072c0c3168201dc59d82e30676022c58c809706322d0c217825e819f2e8464040c3968201dc59d805518e62aec63a80110b61022e0458b40809b2d0455d8093009a02b459c812119ba049c0e38c51166902b60ec869a811701dc59d8055002216c463a8abb01f6022a008c077167619242e984d100222cf2045c00701c901de0038df915e9015e61d805a80230e5c0048b42800f2d040468003160200bc008808b167a015c59d8b931722001c58c80f1167e2c2418e8c8118fa01da02bc33b00ad022e0468003160200bc02a82fb072e0e745a18b09001202742ea85bf0ba21b8403b80c316760c641bb803f1865015e19382e3039900465a08003160200bc02a8abb152a2cec0088089063a001c59f40119682015455d8a95167602340f780cf072e2cfc5a18d090b82175c004c003160201541ce80f4800f0a2c02a806d00120b8417b82fd167a2aec1508b41168a024c253833b015a16c4332864905a60b5c0088209000e2c241cc80571685002614580031602015400480cf072e)))) (q (q (ReplayFast.packedGroup 6 0xac00282550121010e021800b098601141fc81a707ea018c45a8525001a096c1a240458a9a026c3ea404381ae00aa01fc0f70fad00c604087d6805f04ec00c822d005e00641d783b5008900be017805700860ec400c8a9b075e00fc416822b006200ac260823c807f0ec457981a7164600fc58f841f163a0ed4066403f964600fc58e82ef164d00fe14481b2806300ac4ef402f80ae00640d383af076a04dc118804515fe2bcc017804f163e00fc5908341050e00c41e88b23011a0c7403b8078806300641d783b5046204dc0228aff00ae2bcc0278b1f007e2c841438341005e2a740d3837702ce00c4591808d063a01e42e08bfb11960b64174802b05ce090c185403180622bca01fc01907620ebc01f83b5008a04dc1188057009e2c7c57983771af22c74018c031164500fe18083af076a01141188137080e08a448b82c3053630ac6588d5f007e021455688330f121e1c3c084c10235013e1d783b5026e069c1ce83971d062c845838b2502462bfc0278af3005e17bc59140578032015c1da823080af0ebc1d88019076a31cc09b8c83008a05840474055846204dc593804580560452021c3b30037006401583b5075e0ec400c826b046204dc0218cb700aa024c2c680451b8202a418985a10035015600b804584d616346e0810c80870ebc08a8137003208c41b281ab00860114135804700d50116077831300ae2c82021c52503560ebc00c83b104d6010c20783448087045409b82310626006c590823700d2361c0c0400784ea001a01ec0190055006e11881370056015408a8b2080330ec429283650a8e01fc024801900362ef401082ea80370ed400c814f00920ecc03f8365177a30b445b801b075e012c0238849007a19e407783f50876151c36a8233026e0974691839d073214f402188f5042e13b4648826700c9010e08a8499062a0dfc3ab401b86ca14945de80490a8e312400cc3b5076201241d980b919220ebc00c8ac9122e04dc04282e712d604540a28233163a2c9c22c8b1480330e2c135801900fe151c1b285250036071402280430ad604bc6ec401b84d614940678043003201146bd807f075e0ecc2a383650a4a15ac6168dd901b6006c064839703921222064c07f0ad630b422680c8803711e423d801a819f071c0e140c989120e740834065851e1ac44e389af071226d200cc0b9075e01241d9807f06ca0064077836900ca2ef4616844f02920b7c00dc23314e2033a00cc0b9075e01241d9836501920e442b6801901ba006c41640c9809201fc5de85470a4a042c616401b922e02141158a0d046e0d6c7104019809201fc2a3826b06ca1494616810b00360a4c00c401b80fe30b4024854704d60d94292818500ca006c00c40b980fe2ef461680b904d614941c685770192041e2a98d22819309ac24140b984d61854035c041155d01261da8049076608ca02ec10f043d0126000807f177a30b422384490766151c1358215179e036c024840b081e101c08380b90272058c241806b00ba0104099405d80fe2ef4616836500a62f3c1d984470a8e085406d8049081601ac0b1813900ba0e740988833022a085a024c54700fe0d945de821501b6012409c83908093151c03f821501b62f3c06480470091006622782eb003204fa03fc51300fe11941d983b1022201fc0fa813c82230ed403f83af027607c40f281b502ce1dc40a3814f0222050c0028233025625fc18a81608287051c1da811100fe0ebc09d81431065051e1da807f075e0214419813b04d62abc6bd8143846604540b0412b89da03744168749063e04aa09ece63076a0324564407f827a07cc0fa814300460acc03f4145905a27345368a2507061e220a1c26b027a07cc557816b03ea143c09c413d84d60cc209dc3af076a04da095c9af06fa24dc4fe812b0c3104ce0428137046604540018b1d162a2ac45908af303060c84458412f876604861da8120824f17d457f412181b607d42a385c2822b09343aa41138a4607b42434109800a154207dc10d175d03de6038804819f04dc067879881eb15a4167861d1bed03ce3ee800b1b3503c61c9802081d7100434040e7800a152a051c4ab0145039628f80f3088215a40ed814f0c5e331c0df40df89760b22069c79d017e1e42067ce350419030e0a780bb1b5e047a030c061062100c61718030816714640ff40a7800a303a04ec5591cf1024e2c6855f0531024627f88b5001a1532024c04908d5022e1c9826e80cf103c03340898dbe076462e4081939e260a03ec31901210186006831680bf1034654405b83a211fa02bc87910ba0c0c421405586b21e32026ccb908cd010e5de8576803f053c042400d973215cc00681f10d72010c00f401d8a8e1b52006c01d08121d9c5cc85930b1a013402b801b0b2200ac510801d0ae6015464e806300ea104c19686b903ca144c00686cd0b461a045db86eb02ae07f4028887d0a0624c2006cd53001a11a202ac409009a245c302804d00aa044a026c04d058a015a026cb990b26018c14d801d0b1a16442b9805b05a2017c258805700360af40228db100ea384419686b904a607c40eb825d00560884026405f858e015a02acb990ae6015403a405b973216440b7805700360b1c15e804500b62e642b986b907ce36c202dc1f1045a016c1cb81d680b70b7c1108b5a80af10245cc801d0ae6) (q (ReplayFast.packedGroup 6 0x1be28d85690c3a1a0437586210a5e10f467a8d9f1a66098c298828f048e028426780e100dd026e47983950f9e20cc00580a7105a02a403180ad013600643f3409b814e20b40548063106602ac08486c90c2e1f3c11587b51b2a02ec04d82028157029c41680a91066002c3f3852d0a961b2430b80aa815b346c06186888157018c3e7822b02da3652054c833015214644c080ab02121b243408831097e1ed2055c833001626043f3852d09fe152c36486170f6a12fc3ee86930f3102a6053882d00060234054883080d30ed403440a98f9e20cc05781090d92185c41a87fd180a053c6cc8811010e20ba053c8330a32260401581090d96029c1f885a2814f029c419401f8a5204243638b7b0d92185c0028c051b222f24012801f02a60e02053c7cf1c2a1e6204dc1550f31025608486c900c6024e28c86810aca156403b87dc8123095c0608ddb006d023e06086990d010226069873c810712fc4a387dc80cb202c25f87b080b71f7425f87ac809b185c2ae8c050b3500a6015854904e600241ca808d0006146400c801080131654046800300321f7c406808d051a0e540318003001209cc43e401180c626a4084811f0d92053c30b8681079a301440584bd0ffd0026410800784c209ac0724003800202344e9800700060c1413a4003845a05fc001802b10ea09ac651889516aa11c45ab81d303c606fc5a5814f03120222003c22d0056000404689d30a4611146a98d990a7a150c026814f04ea22545de8b530c8e058c1058371016a02ac05881e51a2e0fcc5888b0316162d441ed882112aa35bc30c4001884a00041ca80070852158403240078002016c0048467088e1094135808d000e00ac13a8029090608b416f8010800f09ac00480010906001a004c0010012016e2c885390aaa31041cc81911cfe089a004c8b701060004003c0ad0039000613584250a26119400083c1000e08b40f68e1103c611fa003c001078202344e9800703f6022c06c8e11001208740e5805a8013072423f400783ea00ac13a839703ae05fc0084001811a23cc11980070c26000400480ab016200ac13a889501c61d52003c233011a0e5409b806900560454003408d811a078c12c81a1037d02360f18819011a111c0788c8308c902360b2825903ee04d426f4089912222144518a5d11a1020e6f58082810f132c0124083845a00ac0414075801a018403a8d730a7e10a2041c379000501c66cf85030692098c0f3863f0c3a16b413c827b1d862ec404a811900e101de00280768103156c62c407f888a148c105404f801a013a03cc1090d92001428c8681194a0ee203bc0b309d213d45ec401f803e020a039c01f0b2d01c600f8da280df007c6dd4015803e0052036c01f0b9d01ae00f808680d300641e7406586da014a027c1690109011612e81710da900b611980cb026e0454093401f8e36013c032802d0016007c022404f80ca00b4005804f00d63362027c065005a00ac03480430e4601b4016800b0aa21b2433b862900de01cc6458735001a013a034c0710d9201a2038c6770c521034032802d001601bc03987dd009e376c00687230e6a115c64585250e6101b600c873080cb1c6c016800b00ca01ae35486cb0aa101960168703005601ac03687170a8a156428c806f00e601c403280770e761cb405384bd0d9212dc3148677087613dc6688b7f0e521ccc0f8821b01d61cba03bc02d0056111431a4065805a00ac035806d0e2e01bc039807100ca10ec27584f709f2039c36486170c5219dc03b8291072a3664031814f07c609040fe8727001a1c9203bc70300de01cc038873b179a1ca40068733191609143974065805a00ac035806d0e2e01cc03884b7097212fc26480770e761c8403286c9014d0196032870300de01cc03886290cee33443948259001a1ccc6458a990e5e034439c4077805a00ac2228d991aa60194026817b022501b603980711c4a1c7a035c0af005901a61ae802c80cf083c10840579b7a0182027c7dd1bea1caa022cd9b19d63362016c02d0e3a01b403886f7009e1c2c37c80570de605540d78607176e011410140578e0600b437b81dd0de5013e1d9871c805b1c741d986f9009e00b403780730e1e1c2c645867f0c5e37d41388700809f013c1ca8712809f00b439b806f00e61c7c38783f7153219f437c851f0d621c6c381802d0e1e01a437e806f00e62a6433d86a507ee1c74290806500e2382471284bd0e2a1c5c383844514c6022a016c6f9009e00b438e871f0e02162c12c8dc10e0600b438f80890e261c742c585350e1603fc37783c10e39013e38e86f900ae013c3858045817e0112027c02d0e061c7c37c8057017637d43158bb70c520224389871d0b1614d41e486ef0c76013c03387151b121bca016c02d00de01cc03887010e3601ac31686a519b2389438a87171b32053c31386f880d701bc038870119a21c0a016c06b0e360964016871d00ca33942028712805b1c742c88259005a12f4383402d8e3a01cc038807719b2389438b83bd1b8200b4396882d06521cba03bc04f0e3a01cc03686ad0cbe0ef43838705069a0caa035c2590e3a01942048ce480d3098c03780731532303434b406597ba123a02bccc11be9013e1ff8706808b0f043774043808a010c01580050529011602284c3005609543e685f30fad011629485570986) (ReplayFast.packedGroup 6 0xed42a38219198602a429382330759004e024802a800b001400980af10e221b4005861b194a009c01b83af05b500de1b28c0f0d8e2dec36486a7000a0e6c435854304ee021400688070fb237545eb4027801602bc0028027031e02bc0098027007a001432d80370166003412d403d8016018c002818e804f004c00287bf097e21b2009c0af0026001443840138026001443640138056009c0098005100e164c00280431035004e01385930016303c365800504b202b402f80b307ea004c02b814f005601c474f8076804f0014430802b0016303c3638b7b0d9600140138e9f007a201c12c81f1001a015c0518db4807b3a7c60786c716f61b243148005103600941308d91095a38ac11f841306ae015a013c005004e201c002819f1035009e0058005194a241400682da802b02bc3d58027002a023401e4015807a013c05c805d002a105c1fb804f004e00f411a8cb30bce1b9c61086c90da20cfc33b868f19b6025c08b806f06020f741f0836102062fc4378806a80df2ecc3ce405d802a14a42ab800b0f4e0d8c3c7404f802a10ac2e2878f0f36131451a403d800a1e8c3c8803d0056042436486170f2a007e602814f003d00f63c880150856018c3ca803d0a52066451a8d39029e02ec044811f00561e9c25f878f1b32000404581e100b900f605787aa804f00143d1401f814e047a00ac3950f410016015806f0056009c00281090d921a5400f814f1b36005450a800501da042436480150a3213046fe80c8804f007c00281090d921a540a780c31b360054420401f810a005628c802b000a0424364866b009e026c00a801f007a02bc006805714a21a146aa8a4f0d01007e015801f0032007c00a83f5015a018a00ac02b003e006400a8099005604243648695009e026c6268800802b026401581090d9202442b38027000a053434a8cfb0536013c04d8c4d02a6057c14f808f07a218a430b8319180e02ec48b80af102a1c2400a8c07013e3334429401580c610ac20180148123024404cc0270056042436486171016169c60240918056042414286c8811f00f401581090d92185c013808f180a056c335804f0136015c52880af117600ac08486c9004e023c30b8091180a056c3b880df0f4d0246013802b02121b2430b808f180a056c01e80b6811f007c015801900560424364866b009e026c02b8a510ee202bc4cd899d097630bc164406f8032007a01ec03d003d013e1df83b1004e00ac08486c90d2a001400f804f081a02b40478cfb053601bc5de80aa811f185c60a848d180e056c44d404f876215240578063004e00ac002823307d204dc065845109760c5460a8afe80870424369863f183e13740124027815e010c3eb802b02121b2434a80f30fba12ec2288027001a013a013c1090d96009c02b404384d600ac3ee84bb003e103405980ad008501be5c781bd152d013e3e685f3017d010e08486c90a32006404740278a3202043eb401f813210ac02187ad013201bc01581090d9202742ae81b10122013c12d840f016210ac02180050f661bd43e38bc9003e009c0cf409d809e026421580430f6101be04c842b0086013c3d880990856010c05787c7005602642158043009e04243648519015e0634031868109761eb401581090d92185c04c842b008607a460284e500de1eca04cc0c10132114430d40998132013c12d802b02121b1c5bd86c9013a03140ae80af014214640c686810c52015c3d881e90f661f1c06a8cbc818b0264027825b00560424364851901420ebc04740a18ac202aa04ec02b02121b2430b8695000a366c22e84f903fa1f7204cc02b02121b2430b8695000a02140a780ed0122130422e846109f20aa40fe80cd023a254c46a409180560014042814f01da042436486170d2a013c228809108ba33bc27c81fd11a625044a98545054e09dc08e40918986359c1eb404f812200ac08486c900861464027809d0f85013e0488043009e0262048c0af075e013c015800501421144062809109861ee439f8a490f59033615283c301350316002809100f102861dd80a1076a010c3dc404f88a2013a050c3770a3200ac00281090d920284042814f01da03141eb80c9823a1a02062c085029e00ac0028ddb1bfa1eda050c0a100560424364866b001a015c52883b701350286015800506ee010c060806304761edc01581090da618fc368868f0d9219ac00280af08a21ecc3e38039194a23ec006805714a22eec6e180a10bcd030e260827c8183010c3de40bf9bf61f8205cc00d00ad02d603d8aae80eb390403a40b39c820892058ce41068902b672084568157390407e40a5901e2464404407d9c82144406240718a3224fc1f788ae80db155c28f806c80df1b4c31f86c90c52326460f85fb1799015e1ca88f300ad01b6037807080af205c42a885d00da0d1c01581090d9201f4401808d00ae09cc47a80a50d02216c25f87ba8153023402b8bb2814b018c5d9816680fb1f54057807d0ace029203ec8f50056042436483470d02215c25d885a80db1f54036814f00f901b6036807d980a1874369835d10b901b642e807d010a19bc22880a702ee36640058063015e026c42f817904c219440cf81a914721c3442c8129025a132c263806c814f002c6ef8dae80bf390402f40a590ae372c05240a186720c6c141835280e31a042b486eb00e1))) (q (ReplayFast.packedGroup 6 0x61ca802d0016006c00a808d0006000400e86eb0c2e00840a78d9902fa11ac5e28cca803b006c046801f00360c1400189d3072609ac01f8bbd002e00941308c47007a014c74080648037004c00a8305002e00940198019803e03a401c4011811a010c00c801b001e00d40068005001612ec00a8011032601ac1df803900c6075200dc05b0159006600c801b002d00662b18259003202ac013401b80220064006808d000a002c25d801d0202158c12c80ab0a36010c36c867506d600d200cc01b003207c41278195003a04040468005001600dc25d802e80330234002800b0976006200ec08d000a002c25d801b1b02006600a8051001a009403680168027004c0288305002a079c0198025002e098c4c480388027005400c801d001a0c140218013001612fc01940138a3e003c3588979057e19c427d814f00261aec1c2401d801a017c00e804f057d00761828042803307c400a800f0066009401c8305002e006412e801d008a32fc0338573188100662ab851f001a247425f800a801f0ecc00c8005076201bc1d983b5075e003c02a401980320ecc015401987620ecc00783b5071e0e54118813700d22c745938061046204dc0348b22801f23cc0118019075e0ed403580490076010409b8069001e00a4018823300ba0164558400f804600640248047001d00a6034813700510126011802b876a0ebc1d88d95026e01a4015802984662c8a00cc023005236541d783b5076200640068069060a00ac0198037006a005c262849f1cc900ae01b804b006900a60908e0480470ecc014840f003201240028015006600dc0ae80570ab60fd4011807080530ecc00a8019192200cc182800d000a0d94261815d08be00a2011c3b1004500a602185a2802700ac0148155002501c628d80f480df018c01c402d877e00b202cc0590135018e250809a80c30bbc04d4057880e015a02dc40500ad00fe0b280b4807b143403e400391e6000a018c40f199100be1fd82cc8013002402d400d872a00c401f803d00c6002c1b38ccf017600bc2b3800d0522007c092806506023adc3548bb7180e0052018c03d007e00340028063003e00e400a83b10136128420e800a805f0c1400b4023854a026a010cc05003d006e010801b004201bc0138021011a00ba010c2590062008c0df81db004201bc12e800b011a016c039404b869a026a011c14f0042002c0468005006e0ea4008402180e20964046800d1bda008407d8061004601ec025833280e3002c04680050976096400680570ab601bc01881bf03b63274031825d00e100c603b8563006206dc037824900ea0cd42b8800b011a0014006803f032a03e426d4077811a016c01881db001601bc12e80738ab2324401e807196e20092018c00b032a01bc0468005192212ec21f8071001a00fc018407180160234002843f097632440ca806f007a00c4005406f8b2639c2018c1ad0a9d009e013800b000a12ec6488559001a00fc358868f0032003401f80570976156403783b5159201a405d803119b6005a037c00d007e0ec404d829b0d16128401c4027804e000a002c00510dd00b6002802c80130014004406b800a1d52018c005006101a6002811480cb001443a405f800a055a02ec00512dd016e00282e6809f0014366404d800a14ea024c0050dad011600285f480870014510403f800a169201ec0050b5d00e600287a8806f00144214035800a219a019c0050f8900ae002894c805300144804025800a208200fc0051019005e002887c802b00143ef4013800a22e2008c00510a1002e43c8005815e00cc00587e10f9600141ca802b00260424369863f00161f5c02d80010fba1b2431487cd004a307c32a84c9095a076c02b890d1d263342005c0af000a0e540098033005600542a4801f004e02bc0028395002600cc0088015003e2ef44e980010ace00ac08486c716f6002c402880f1002202c0458a49002e07d43a2807f014a105c014400b800a02bc00a8395002600cc008801f005604243648617180a053c235829b1b32301c000866b001618c44298dc30053078402b400b815e00140098033005604243648617180a053c00a801f08ce1414289843b1b3205440d386cf0d3e1b1c00585490a52124c014881f103a38c40228268805304243648617180e0b742c385c9004a2f241ec81050bca066a00fc02b02121b2430b8065192e30143e1814f1b321ecc3e380870f81004601581090d92185c28c802906de236400f80108067004c1ca8005015e00540468033006a108c25f84c5108100d6046856700560424369863f0da21a3c3638b7b0d9219ac30b800b0282003404d80571b8634b414d8035053a354c02d80bd006e12fc041881f0e3221ec43281eb007227040bc826500e500de3e187c70f7a0dec3e04033800a0234009803301521ee425f884e806700ac0f88005011a158c00981090d92185c08f88d911da053c10180bb185a321c2828033043215d415140138056042436480af072a00140058519006e004c08f814f190e0254026803d06be059c45a85630272031a01ec10901261b22009c0af005604243648519002601e4340800d1351004e00283950056042436486170d9614640318d95015202ec01f80810026015a01bc02b02121b242a48519011a26a43408063004f0ec40344013800a004c01584070a92) (q (ReplayFast.packedGroup 1 0x400a8033060a005c009801880030c14008804d002a0034000801f000e005a000c003000213140194001800200da001c0090003000400284bb0015) (ReplayFast.packedGroup 0 0x479800f004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22573 : (runProg 6 (evenMask 217) (s22573,get4 s22573 0) p22573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h118 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4969 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1312 u28 28),Z5693,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u62 Z2365 62),Z3524⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1663 1),(R Z5864 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z3749⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨Z1871,(R Z7097 u28 28),Z1871,Z1871⟩,(R u121 Z2953 121),(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z971,Z5487,Z971,Z971⟩,(R Z2159 u44 44),(R Z3235 u64 64),Z4857⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1390,Z5737,Z1390,Z1390⟩,(R u107 Z2428 107),Z3574⟩,⟨⟨(R u1 Z396 1),(R (R Z5122 u84 84) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1718,(R Z6363 u28 28),Z1718,Z1718⟩,Z2682,Z3799⟩,⟨⟨(R u7 Z722 7),(R Z5328 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z7447 u28 28),Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126),Z4231⟩,⟨⟨(R u87 Z1051 87),Z5565,(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R u107 Z2226 107),Z3326,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1472 u30 30),Z5774,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2515 57),Z3620⟩,⟨⟨Z460,(R Z5171 u84 84),Z460,Z460⟩,⟨Z1754,(R Z6839 u28 28),Z1754,Z1754⟩,(R u62 Z2789 62),Z3835⟩,⟨⟨(R u65 Z840 65),(R Z5368 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z1126 u118 118),(R Z5615 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 (R u107 Z2278 107) 108),Z3375,(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z5036 u14 14) u78 78),Z166,Z166⟩,⟨Z1557,Z5827,Z1557,Z1557⟩,Z2586,Z3689⟩,⟨⟨Z547,Z5224,Z547,Z547⟩,⟨Z1818,(R Z6891 u28 28),Z1818,Z1818⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z3877⟩,⟨⟨Z887,(R Z5406 u90 90),Z887,Z887⟩,⟨(R u57 Z2102 57),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4766 u84 84)⟩,⟨⟨(R (R Z1207 u23 23) u56 56),Z5664,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,Z2319,Z3443,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4974 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1363 u28 28),Z5700,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2382 126),Z3531⟩,⟨⟨(R u7 Z335 7),(R Z5088 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2662 u116 116),Z3758⟩,⟨⟨Z644,Z5291,Z644,Z644⟩,⟨Z1894,(R Z7217 u28 28),Z1894,Z1894⟩,(R u121 Z2957 121),(R (R Z4081 u14 14) u78 78)⟩,⟨⟨Z977,Z5508,Z977,Z977⟩,Z2171,Z3263,Z4892⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4994 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1430,Z5746,Z1430,Z1430⟩,(R (R Z2451 u79 79) u103 103),Z3591⟩,⟨⟨(R u65 Z418 65),(R Z5130 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,Z6713,Z1729,Z1729⟩,(R Z2692 u56 56),Z3805⟩,⟨⟨Z768,(R (R Z5342 u90 90) u96 96),Z768,Z768⟩,⟨Z1945,(R Z7452 u28 28),Z1945,Z1945⟩,(R u57 Z3019 57),Z4399⟩,⟨⟨Z1077,(R Z5583 u117 117),Z1077,Z1077⟩,(R u107 Z2233 107),Z3333,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5014 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1484,(R Z5779 u117 117),Z1484,Z1484⟩,(R u121 Z2542 121),Z3642⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5182 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1758,(R Z6858 u104 104),Z1758,Z1758⟩,Z2825,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5377 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R (R Z7650 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5638 u96 96),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u108 Z2284 108),Z3385,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5041 u14 14) u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1574 u23 23),(R Z5834 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R Z2611 u118 118),Z3703⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5247,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1824,Z6895,Z1824,Z1824⟩,(R u57 Z2938 57),Z3881⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z7801 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4800 u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z5668 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2339,Z3489,(R (R Z4955 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4979 u14 14) u78 78) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1372,Z5707,Z1372,Z1372⟩,(R Z2396 u78 78),Z3547⟩,⟨⟨(R u7 Z340 7),(R Z5100 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z6244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2668,Z3763⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5299 u117 117),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z7353 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z2961 121),(R (R Z4093 u14 14) u78 78)⟩,⟨⟨Z986,Z5524,Z986,Z986⟩,Z2187,(R u126 (R u120 Z3301 120) 126),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5763,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R (R Z2475 u44 44) u64 64),Z3609⟩,⟨⟨(R u65 Z427 65),(R Z5146 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1741,(R Z6783 u28 28),Z1741,Z1741⟩,Z2735,Z3817⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R Z5350 u90 90) u96 96),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7491 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u57 Z3031 57),(R Z4575 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z5602 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u108 (R u107 Z2270 107) 108),Z3351,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5019 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1496,Z5788,Z1496,Z1496⟩,Z2560,Z3649⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5192 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1765,(R (R Z6876 u104 104) u116 116),Z1765,Z1765⟩,(R (R Z2848 u23 23) u56 56),Z3863⟩,⟨⟨Z866,(R Z5390 u90 90),Z866,Z866⟩,⟨Z2052,(R Z7735 u28 28),Z2052,Z2052⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5646 u96 96),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,Z2295,Z3413,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5046 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 Z1594 87),Z5845,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2620,Z3713⟩,⟨⟨(R u108 Z581 108),Z5261,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1831,Z6900,Z1831,Z1831⟩,(R u57 Z2942 57),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨Z917,Z5444,Z917,Z917⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3202 126),Z4825⟩,⟨⟨(R u121 Z1274 121),Z5682,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2346,Z3500,(R (R Z4960 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,(R Z5728 u117 117),Z1381,Z1381⟩,Z2409,Z3566⟩,⟨⟨(R u7 Z344 7),(R Z5109 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2675,Z3780⟩,⟨⟨(R u7 Z714 7),(R Z5321 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1924,(R Z7413 u28 28),Z1924,Z1924⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z1044 u23 23),Z5545,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u108 (R u107 Z2222 107) 108),Z3321,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5004 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1464,Z5769,Z1464,Z1464⟩,(R Z2504 u104 104),Z3614⟩,⟨⟨Z436,(R Z5155 u84 84),Z436,Z436⟩,⟨Z1749,(R Z6796 u28 28),Z1749,Z1749⟩,Z2745,Z3824⟩,⟨⟨Z811,(R Z5362 u90 90),Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z7588 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u107 Z3047 107) 121),Z4651⟩,⟨⟨Z1108,(R Z5610 u96 96),Z1108,Z1108⟩,(R u108 (R u107 Z2274 107) 108),Z3357,(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5031 u14 14) u78 78),Z161,Z161⟩,⟨(R u126 Z1535 126),Z5821,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2576,Z3665⟩,⟨⟨(R u107 Z529 107),(R (R Z5204 u90 90) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1791 u43 43),Z6887,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u120 (R u87 Z2860 87) 120),Z3873⟩,⟨⟨Z878,(R Z5398 u90 90),Z878,Z878⟩,⟨Z2083,(R (R Z7746 u28 28) u116 116),Z2083,Z2083⟩,(R u62 (R u57 Z3129 57) 62),(R Z4756 u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5657,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2308,Z3427,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5052 u14 14) u78 78) u117 117),Z270,Z270⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5855,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2651,Z3737⟩,⟨⟨Z589,Z5267,Z589,Z589⟩,⟨Z1848,(R Z6994 u28 28),Z1848,Z1848⟩,(R u57 Z2946 57),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z943 u23 23),(R Z5469 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,Z2141,Z3231,Z4842⟩,⟨⟨(R u121 Z1280 121),Z5687,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2354 62),Z3506,(R (R Z4965 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4971 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5694 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2370 u14 14),Z3525⟩,⟨⟨(R u7 Z306 7),(R (R Z5078 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1666 1),(R Z5865 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2659,Z3754⟩,⟨⟨(R Z620 u14 14),Z5285,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1879,(R Z7128 u28 28),Z1879,Z1879⟩,(R u121 Z2954 121),(R (R (R Z4071 u14 14) u78 78) u96 96)⟩,⟨⟨Z973,Z5492,Z973,Z973⟩,(R Z2160 u44 44),Z3258,Z4867⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4990 u14 14) u78 78) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1391,(R Z5739 u117 117),Z1391,Z1391⟩,Z2430,Z3575⟩,⟨⟨(R u1 Z398 1),(R (R Z5125 u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1723,(R Z6410 u28 28),Z1723,Z1723⟩,Z2686,Z3800⟩,⟨⟨(R u7 Z723 7),(R Z5332 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1935,(R (R Z7448 u28 28) u104 104),Z1935,Z1935⟩,(R u126 (R u121 Z2996 121) 126),(R Z4239 u117 117)⟩,⟨⟨Z1054,Z5566,Z1054,Z1054⟩,(R u107 Z2228 107),Z3327,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5010 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1474,(R Z5775 u117 117),Z1474,Z1474⟩,(R u57 Z2518 57),Z3632⟩,⟨⟨(R Z462 u14 14),(R Z5176 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1755,(R Z6841 u28 28),Z1755,Z1755⟩,(R u62 Z2790 62),Z3837⟩,⟨⟨(R u65 Z843 65),(R (R Z5369 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z7594 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R Z1127 u118 118),(R Z5616 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u108 Z2279 108),Z3380,(R (R (R Z4933 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5037 u14 14) u78 78),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1560,Z5830,Z1560,Z1560⟩,Z2596,Z3690⟩,⟨⟨Z548,(R Z5231 u117 117),Z548,Z548⟩,⟨Z1819,Z6892,Z1819,Z1819⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z3878⟩,⟨⟨Z897,(R Z5407 u90 90),Z897,Z897⟩,⟨(R Z2105 u43 43),(R (R Z7766 u28 28) u116 116),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4780 u117 117)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),Z5665,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,Z2320,Z3445,(R (R Z4952 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1364 u28 28),Z5701,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2386 126),Z3534⟩,⟨⟨(R u7 Z336 7),(R (R Z5089 u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1692 65),Z6031,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2663 u116 116),Z3759⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5292,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1897,(R Z7248 u28 28),Z1897,Z1897⟩,(R u121 Z2958 121),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z980,(R Z5519 u96 96),Z980,Z980⟩,(R u108 Z2173 108),(R u126 Z3291 126),Z4897⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4995 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5748 u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2454,Z3593⟩,⟨⟨(R u65 Z421 65),(R Z5132 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,(R Z6721 u28 28),Z1734,Z1734⟩,Z2722,Z3806⟩,⟨⟨Z777,(R (R Z5344 u90 90) u96 96),Z777,Z777⟩,⟨Z1948,(R Z7469 u104 104),Z1948,Z1948⟩,(R u57 Z3020 57),(R Z4407 u117 117)⟩,⟨⟨Z1082,Z5586,Z1082,Z1082⟩,(R u107 Z2234 107),Z3337,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5015 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1485,Z5781,Z1485,Z1485⟩,(R u121 Z2547 121),Z3644⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5185 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1760,(R Z6861 u116 116),Z1760,Z1760⟩,Z2836,Z3860⟩,⟨⟨(R u65 Z854 65),(R (R Z5378 u90 90) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R Z7688 u28 28),Z2035,Z2035⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5639 u96 96) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u108 Z2285 108),Z3386,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R Z5042 u14 14) u78 78),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R Z1579 u23 23),Z5837,(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R (R Z2612 u116 116) u118 118),Z3708⟩,⟨⟨Z577,(R Z5254 u117 117),Z577,Z577⟩,⟨Z1825,(R Z6896 u104 104),Z1825,Z1825⟩,(R u57 Z2939 57),Z3882⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5414 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R (R Z7810 u104 104) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3195 126),Z4812⟩,⟨⟨(R u57 Z1244 57),Z5670,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2342,Z3491,(R (R Z4956 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1375,Z5711,Z1375,Z1375⟩,Z2401,Z3550⟩,⟨⟨(R u7 Z341 7),(R Z5101 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),Z6248,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2669,Z3775⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R Z7360 u28 28) u116 116),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R u121 Z2962 121),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨Z989,Z5526,Z989,Z989⟩,(R u108 (R u107 Z2217 107) 108),(R u126 (R u120 Z3304 120) 126),(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5000 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5766,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R (R Z2477 u44 44) u64 64),Z3610⟩,⟨⟨(R u65 Z428 65),(R Z5150 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1743,Z6786,Z1743,Z1743⟩,Z2740,Z3820⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R Z5352 u90 90),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7529 u28 28) u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z3033 57),Z4627⟩,⟨⟨(R Z1102 u30 30),(R (R Z5604 u96 96) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u108 (R u107 Z2271 107) 108),Z3352,(R (R (R Z4924 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5020 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1497,Z5817,Z1497,Z1497⟩,Z2570,Z3651⟩,⟨⟨Z493,(R Z5197 u90 90),Z493,Z493⟩,⟨(R Z1787 u43 43),Z6884,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R Z2850 u23 23) u56 56),Z3864⟩,⟨⟨Z873,(R (R Z5393 u90 90) u117 117),Z873,Z873⟩,⟨(R Z2053 u56 56),(R Z7738 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u108 Z3116 108),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5652 u96 96),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,Z2299,Z3422,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 Z1597 87),Z5846,(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2623,Z3715⟩,⟨⟨(R u108 Z582 108),Z5262,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1834,(R Z6936 u28 28),Z1834,Z1834⟩,(R u57 Z2943 57),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨Z926,Z5452,Z926,Z926⟩,(R u121 Z2126 121),(R u126 Z3203 126),(R Z4828 u96 96)⟩,⟨⟨(R u121 Z1276 121),(R Z5683 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2347,Z3501,(R (R Z4961 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1384,Z5731,Z1384,Z1384⟩,Z2411,Z3568⟩,⟨⟨Z387,(R (R Z5111 u84 84) u117 117),Z387,Z387⟩,⟨Z1712,(R Z6309 u28 28),Z1712,Z1712⟩,Z2676,Z3782⟩,⟨⟨(R u7 Z716 7),(R Z5322 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R Z7444 u28 28),Z1925,Z1925⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z1046 u23 23),(R Z5547 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u108 (R u107 Z2223 107) 108),Z3322,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5005 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1469 u30 30),(R Z5770 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2507,Z3615⟩,⟨⟨Z440,(R Z5156 u84 84),Z440,Z440⟩,⟨Z1750,(R Z6808 u28 28),Z1750,Z1750⟩,(R u62 Z2777 62),Z3825⟩,⟨⟨(R u1 Z814 1),(R Z5363 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z7589 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121),Z4691⟩,⟨⟨Z1114,(R Z5611 u96 96),Z1114,Z1114⟩,(R u108 (R u107 Z2275 107) 108),Z3359,(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5032 u14 14) u78 78) u117 117),Z163,Z163⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5822,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,Z2581,Z3672⟩,⟨⟨(R u107 Z535 107),(R Z5206 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u107 Z1799 107),Z6888,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z3874⟩,⟨⟨Z879,(R Z5401 u90 90),Z879,Z879⟩,⟨(R u57 Z2089 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4760 u84 84)⟩,⟨⟨Z1182,Z5658,Z1182,Z1182⟩,Z2310,Z3428,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5053 u14 14) u78 78) u117 117),Z292,Z292⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5856,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2652,Z3738⟩,⟨⟨(R u108 Z590 108),Z5271,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u108 Z1853 108),(R (R Z6999 u28 28) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2947 57),(R (R Z4061 u14 14) u78 78)⟩,⟨⟨Z958,Z5471,Z958,Z958⟩,Z2143,(R Z3232 u64 64),Z4843⟩,⟨⟨(R Z1282 u90 90),Z5688,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u62 Z2356 62),Z3519,(R (R (R Z4966 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4972 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,(R u126 Z2377 126),Z3527⟩,⟨⟨(R u7 Z315 7),(R (R Z5086 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1668 1),(R Z5871 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2660 u116 116),Z3756⟩,⟨⟨(R Z621 u14 14),Z5286,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1885,(R (R Z7135 u28 28) u116 116),Z1885,Z1885⟩,(R u121 Z2955 121),(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z974,(R Z5495 u117 117),Z974,Z974⟩,Z2161,Z3259,Z4881⟩⟩,⟨⟨⟨Z35,(R (R Z4991 u14 14) u78 78),Z35,Z35⟩,⟨Z1392,Z5741,Z1392,Z1392⟩,(R u107 Z2433 107),Z3579⟩,⟨⟨(R u1 Z405 1),(R Z5127 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1724,(R Z6412 u28 28),Z1724,Z1724⟩,(R Z2689 u56 56),Z3801⟩,⟨⟨(R u7 Z725 7),(R Z5334 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1936,(R Z7450 u28 28),Z1936,Z1936⟩,(R u126 (R u121 Z2997 121) 126),(R Z4259 u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5580,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u107 Z2230 107),Z3328,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5011 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1476,Z5777,Z1476,Z1476⟩,(R u121 Z2535 121),Z3633⟩,⟨⟨Z470,(R Z5178 u84 84),Z470,Z470⟩,⟨Z1756,(R (R Z6846 u28 28) u116 116),Z1756,Z1756⟩,(R u62 Z2792 62),Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5375 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨(R Z1128 u118 118),(R Z5631 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u108 Z2281 108),Z3382,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R (R Z5038 u14 14) u78 78) u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1563,Z5831,Z1563,Z1563⟩,(R (R Z2607 u116 116) u118 118),Z3691⟩,⟨⟨Z551,Z5234,Z551,Z551⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,(R u57 Z2935 57),Z3879⟩,⟨⟨Z909,(R (R Z5408 u90 90) u117 117),Z909,Z909⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7768 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 Z3181 62),(R Z4787 u90 90)⟩,⟨⟨Z1235,Z5666,Z1235,Z1235⟩,Z2334,Z3446,(R (R (R Z4953 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4977 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1365 u28 28),(R Z5703 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2388 126),Z3545⟩,⟨⟨(R u7 Z338 7),(R Z5092 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2664 u116 116),Z3760⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5294 u117 117),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1902,(R Z7297 u28 28),Z1902,Z1902⟩,(R u121 Z2959 121),(R (R Z4089 u14 14) u78 78)⟩,⟨⟨Z982,Z5521,Z982,Z982⟩,(R u108 Z2175 108),(R u126 (R u120 Z3292 120) 126),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4996 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5749 u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,Z2458,Z3594⟩,⟨⟨(R u65 Z422 65),(R Z5133 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1735,(R Z6738 u28 28),Z1735,Z1735⟩,Z2723,Z3808⟩,⟨⟨Z778,(R (R Z5345 u90 90) u96 96),Z778,Z778⟩,⟨Z1949,(R Z7472 u116 116),Z1949,Z1949⟩,(R u57 Z3022 57),Z4531⟩,⟨⟨Z1089,(R Z5588 u96 96),Z1089,Z1089⟩,(R u107 Z2241 107),Z3339,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5016 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1487,Z5782,Z1487,Z1487⟩,(R u121 Z2548 121),Z3645⟩,⟨⟨(R Z490 u90 90),(R Z5186 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1761,(R Z6864 u104 104),Z1761,Z1761⟩,Z2839,Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5380 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,(R (R Z7695 u28 28) u116 116),Z2041,Z2041⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5641 u96 96),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R u108 Z2287 108),Z3388,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 Z1590 87),Z5841,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2613,Z3710⟩,⟨⟨Z578,Z5258,Z578,Z578⟩,⟨Z1828,Z6898,Z1828,Z1828⟩,(R u57 Z2940 57),Z3883⟩,⟨⟨(R Z915 u90 90),Z5429,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7825 u104 104) u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3198 126),(R Z4813 u96 96)⟩,⟨⟨(R u57 Z1245 57),Z5671,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2344,Z3495,(R (R Z4958 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1378,(R Z5713 u117 117),Z1378,Z1378⟩,Z2403,Z3563⟩,⟨⟨(R u7 Z342 7),(R (R Z5102 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1701 65),Z6268,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2670,Z3776⟩,⟨⟨(R u7 Z710 7),(R Z5308 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7401 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2963 121),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z1023,Z5530,Z1023,Z1023⟩,(R u108 (R u107 Z2219 107) 108),Z3318,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5001 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,Z5767,Z1447,Z1447⟩,(R (R Z2480 u44 44) u64 64),Z3611⟩,⟨⟨(R u65 Z430 65),(R Z5151 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1744,(R Z6788 u104 104),Z1744,Z1744⟩,Z2741,Z3822⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R Z5353 u90 90),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7568 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z3045 121),(R Z4635 u117 117)⟩,⟨⟨Z1104,(R Z5606 u96 96),Z1104,Z1104⟩,(R u108 (R u107 Z2272 107) 108),Z3353,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5029 u14 14) u78 78),Z141,Z141⟩,⟨Z1498,Z5818,Z1498,Z1498⟩,Z2572,Z3661⟩,⟨⟨(R Z515 u43 43),(R Z5198 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1788,Z6885,Z1788,Z1788⟩,(R u120 Z2856 120),Z3866⟩,⟨⟨Z875,(R Z5395 u90 90),Z875,Z875⟩,⟨(R Z2054 u56 56),(R (R Z7739 u28 28) u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3119 u116 116),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5653,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,Z2300,Z3424,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5049 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5849 u117 117),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2632,Z3733⟩,⟨⟨(R u108 Z585 108),(R Z5264 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1837,(R Z6961 u28 28),Z1837,Z1837⟩,(R u57 Z2944 57),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R Z938 u23 23),Z5453,(R Z938 u23 23),(R Z938 u23 23)⟩,(R u121 Z2128 121),(R u126 Z3209 126),(R Z4837 u96 96)⟩,⟨⟨(R u121 Z1277 121),Z5685,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2348,Z3503,(R (R (R Z4962 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4986 u14 14) u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,Z5733,Z1388,Z1388⟩,(R Z2423 u43 43),Z3570⟩,⟨⟨(R u1 Z389 1),(R (R Z5117 u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R Z6311 u28 28),Z1714,Z1714⟩,Z2680,Z3783⟩,⟨⟨(R u7 Z719 7),(R (R Z5323 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,(R Z7445 u28 28),Z1928,Z1928⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R Z1047 u23 23),Z5550,(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R u108 (R u107 Z2224 107) 108),Z3323,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5006 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1470 u30 30),Z5772,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2509 57),Z3616⟩,⟨⟨Z450,(R Z5165 u84 84),Z450,Z450⟩,⟨Z1751,(R Z6819 u28 28),Z1751,Z1751⟩,(R u62 Z2780 62),Z3830⟩,⟨⟨(R u1 Z817 1),(R Z5366 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R Z7590 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3055 121),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨Z1116,(R Z5612 u96 96),Z1116,Z1116⟩,(R u108 (R u107 Z2276 107) 108),Z3372,(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z5034 u14 14) u78 78),Z164,Z164⟩,⟨Z1553,(R Z5824 u117 117),Z1553,Z1553⟩,Z2582,Z3675⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5216,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u107 Z1805 107),Z6889,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z3875⟩,⟨⟨Z882,(R Z5402 u90 90),Z882,Z882⟩,⟨(R u57 Z2091 57),(R Z7753 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4761 u84 84)⟩,⟨⟨Z1193,(R Z5659 u117 117),Z1193,Z1193⟩,Z2316,Z3430,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5056 u14 14) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5858 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2655,Z3739⟩,⟨⟨(R u108 Z591 108),Z5272,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u108 Z1859 108),(R Z7043 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2948 57),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u87 Z961 87),Z5472,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2154,(R Z3233 u64 64),Z4847⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5691,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u62 Z2360 62),Z3521,(R (R Z4967 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4973 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1358,Z5697,Z1358,Z1358⟩,(R u126 Z2380 126),Z3530⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5087 u84 84) u90 90),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u1 Z1672 1),Z6029,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2661 u116 116),Z3757⟩,⟨⟨Z625,(R Z5288 u117 117),Z625,Z625⟩,⟨Z1893,(R Z7192 u28 28),Z1893,Z1893⟩,(R u121 Z2956 121),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z976,Z5502,Z976,Z976⟩,(R Z2162 u44 44),Z3260,Z4887⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4992 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,Z5742,Z1393,Z1393⟩,(R u107 Z2439 107),Z3589⟩,⟨⟨(R u65 Z415 65),(R Z5128 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,(R (R Z6564 u28 28) u116 116),Z1726,Z1726⟩,(R Z2691 u56 56),Z3803⟩,⟨⟨Z758,(R (R Z5336 u90 90) u117 117),Z758,Z758⟩,⟨Z1937,(R (R Z7451 u28 28) u116 116),Z1937,Z1937⟩,Z3018,(R Z4283 u90 90)⟩,⟨⟨Z1076,(R Z5582 u117 117),Z1076,Z1076⟩,(R u107 Z2232 107),Z3331,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5013 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1479,Z5778,Z1479,Z1479⟩,(R u121 Z2541 121),Z3641⟩,⟨⟨Z481,(R Z5181 u84 84),Z481,Z481⟩,⟨Z1757,Z6856,Z1757,Z1757⟩,(R Z2795 u56 56),Z3858⟩,⟨⟨(R u65 Z847 65),(R Z5376 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z7596 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5636 u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u108 Z2283 108),Z3384,(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5040 u14 14) u78 78),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1566,(R Z5833 u117 117),Z1566,Z1566⟩,(R (R Z2608 u116 116) u118 118),Z3696⟩,⟨⟨Z557,(R Z5236 u96 96),Z557,Z557⟩,⟨Z1822,Z6894,Z1822,Z1822⟩,(R u57 Z2936 57),Z3880⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5410 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7798 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3191 62),Z4799⟩,⟨⟨(R u57 Z1239 57),Z5667,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2336,Z3447,(R (R Z4954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4978 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1369,(R Z5704 u117 117),Z1369,Z1369⟩,(R u126 Z2391 126),Z3546⟩,⟨⟨(R u7 Z339 7),(R Z5096 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1695 65),Z6115,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2665,Z3762⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5296,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7322 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2960 121),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z983,Z5522,Z983,Z983⟩,(R u108 Z2177 108),(R u126 Z3293 126),(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4997 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5762,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2463,Z3596⟩,⟨⟨(R u65 Z424 65),(R Z5136 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,(R Z6754 u28 28),Z1738,Z1738⟩,Z2726,Z3809⟩,⟨⟨(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R (R Z5347 u90 90) u96 96),(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96)⟩,⟨Z1957,(R (R Z7481 u104 104) u116 116),Z1957,Z1957⟩,(R u57 Z3029 57),Z4567⟩,⟨⟨(R Z1097 u30 30),(R Z5596 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u108 (R u107 Z2269 107) 108),Z3341,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1495,(R Z5785 u117 117),Z1495,Z1495⟩,(R Z2556 u117 117),Z3647⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1762,(R Z6867 u116 116),Z1762,Z1762⟩,Z2842,Z3862⟩,⟨⟨Z864,(R Z5381 u90 90),Z864,Z864⟩,⟨Z2048,(R Z7734 u28 28),Z2048,Z2048⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5645 u96 96),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u108 Z2294 108),Z3390,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5045 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1592,Z5842,Z1592,Z1592⟩,Z2619,Z3712⟩,⟨⟨Z580,Z5260,Z580,Z580⟩,⟨Z1830,(R Z6899 u116 116),Z1830,Z1830⟩,(R u57 Z2941 57),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5441 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3200 126),Z4821⟩,⟨⟨(R u57 Z1248 57),Z5681,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2345,Z3498,(R (R Z4959 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4983 u14 14) u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1379,Z5727,Z1379,Z1379⟩,Z2404,Z3564⟩,⟨⟨(R u7 Z343 7),(R Z5108 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1703 65),Z6272,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2674,Z3778⟩,⟨⟨(R u7 Z713 7),(R Z5309 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z7408,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u121 Z2964 121),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z1032,(R Z5538 u117 117),Z1032,Z1032⟩,(R u108 (R u107 Z2220 107) 108),Z3319,(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5002 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1461,Z5768,Z1461,Z1461⟩,(R u108 Z2487 108),Z3613⟩,⟨⟨(R u65 Z431 65),(R (R Z5153 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1746,(R Z6791 u116 116),Z1746,Z1746⟩,Z2744,Z3823⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z5361 u90 90),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7578 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z3046 121),Z4647⟩,⟨⟨Z1105,(R Z5609 u96 96),Z1105,Z1105⟩,(R u108 (R u107 Z2273 107) 108),Z3355,(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5030 u14 14) u78 78),Z158,Z158⟩,⟨Z1499,(R Z5819 u117 117),Z1499,Z1499⟩,Z2573,Z3663⟩,⟨⟨(R Z519 u43 43),(R Z5202 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1790 u43 43),Z6886,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 (R u87 Z2858 87) 120),Z3868⟩,⟨⟨Z877,(R Z5396 u90 90),Z877,Z877⟩,⟨(R Z2055 u56 56),(R Z7740 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5655,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,Z2302,Z3425,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5050 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1614,Z5852,Z1614,Z1614⟩,Z2635,Z3735⟩,⟨⟨(R u108 Z587 108),Z5266,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u108 Z1846 108),(R Z6972 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2945 57),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R Z940 u23 23),Z5467,(R Z940 u23 23),(R Z940 u23 23)⟩,Z2136,(R u126 (R Z3210 u118 118) 126),Z4839⟩,⟨⟨(R u121 Z1279 121),Z5686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2351 62),Z3505,(R (R Z4964 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R Z5734 u117 117),Z1389,Z1389⟩,(R Z2427 u43 43),Z3572⟩,⟨⟨(R u1 Z392 1),(R (R Z5121 u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1715,(R Z6343 u116 116),Z1715,Z1715⟩,Z2681,Z3789⟩,⟨⟨(R u7 Z720 7),(R (R Z5327 u90 90) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1929,(R Z7446 u28 28),Z1929,Z1929⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R Z1049 u23 23),(R Z5562 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u108 (R u107 Z2225 107) 108),Z3325,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5007 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1471 u30 30),Z5773,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u57 Z2512 57),Z3619⟩,⟨⟨Z456,(R Z5170 u84 84),Z456,Z456⟩,⟨Z1752,(R Z6829 u28 28),Z1752,Z1752⟩,(R u62 Z2781 62),Z3833⟩,⟨⟨(R u1 Z823 1),(R Z5367 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z7591 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R Z1124 u118 118),(R (R Z5613 u96 96) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u108 (R u107 Z2277 107) 108),Z3373,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z5035 u14 14) u78 78),Z165,Z165⟩,⟨Z1554,Z5826,Z1554,Z1554⟩,Z2585,Z3677⟩,⟨⟨Z546,(R Z5218 u117 117),Z546,Z546⟩,⟨(R (R Z1814 u67 67) u103 103),Z6890,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z3876⟩,⟨⟨Z884,(R (R Z5404 u90 90) u117 117),Z884,Z884⟩,⟨(R u57 Z2100 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4763 u84 84)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),Z5661,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,Z2318,Z3437,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5071 u84 84),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1659,(R Z5859 u117 117),Z1659,Z1659⟩,Z2657,Z3741⟩,⟨⟨(R u108 Z592 108),(R Z5273 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7072 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2949 121),(R (R Z4065 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5486,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2157 u44 44),(R Z3234 u64 64),Z4848⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5692,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u62 Z2362 62),Z3522,(R (R Z4968 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22573 ok22573)
