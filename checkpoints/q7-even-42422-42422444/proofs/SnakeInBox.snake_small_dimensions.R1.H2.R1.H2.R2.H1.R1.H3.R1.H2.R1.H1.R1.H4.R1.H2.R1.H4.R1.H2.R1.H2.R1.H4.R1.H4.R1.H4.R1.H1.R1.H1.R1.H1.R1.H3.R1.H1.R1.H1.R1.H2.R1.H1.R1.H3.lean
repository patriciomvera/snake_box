import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 13690830900) (lf 12013887651) (lf 12013887651)) (node (lf 13893214411) (lf 6493920523659648335884) (lf 13893214411) (lf 13893214411)) (lf 15906676909)) (node (node (lf 80999653353768227677749252) (lf 819740897712504856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1144037459110920250) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 7969849205141493235732) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147479)) (node (node (lf 12013756563) (lf 774704901707366428) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1103463281961631756) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 7010528450110397169700) (lf 136354006221012) (lf 136354006221012)) (lf 3162383)) (node (node (lf 86322065875085) (lf 13690830888) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 720657306387382280) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709823844512) (lf 3293511))) (node (node (node (lf 1597573) (lf 94567328481320) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 1080980466318344244) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 7453160222693544607756) (lf 130305886822541) (lf 130305886822541)) (lf 110621361578709332567638062)) (node (node (lf 253963) (lf 1144008871808172056) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 9371900858127027437632) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 6494001593950499291158) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 1144000075715215388) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 1103489670777962516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810645) (lf 7305703377987562766374) (lf 1810645) (lf 1810645)) (lf 3244315)) (node (node (lf 4228112411) (lf 954857684640104492) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 101165136265224) (lf 5033746499) (lf 5033746499)) (lf 1603336999258325028) (lf 3424597))) (node (node (node (lf 2483134469) (lf 123154631229492) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 100062672142390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 6493929535256949604372) (lf 7449731143) (lf 7449731143)) (lf 202317723713616)) (node (node (lf 1433759) (lf 139646432919576) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 909809593470238742) (lf 122609976631495) (lf 122609976631495)) (lf 69826438225983)) (node (node (lf 963870385950048390) (lf 123155772080156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959775259) (lf 1103489671985922086) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932668928030) (lf 7969786166841337839658) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3408169)) (node (node (lf 53328528793629) (lf 1080958476085575724) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953940565911115702276) (lf 891802890870751240) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15504007367) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 14362001415) (lf 22541666164741) (lf 22541666164741)) (node (lf 783720904639398026) (lf 15435874362) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 7305649324896429572116) (lf 5839167571) (lf 5839167571)) (lf 2007267)) (node (node (lf 11879456909) (lf 116555346771992) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8412679184486756958292) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 7231862355198526914592) (lf 66526963769431) (lf 66526963769431)) (lf 3449251)) (node (node (lf 10404224882845128286218) (lf 918828887084204072) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356211759) (lf 1103512763743715396) (lf 35738356211759) (lf 35738356211759)) (lf 9371954918370892693662) (lf 3424567)) (node (node (lf 1008894837821505680) (lf 100059450884148) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027664488512300269574) (lf 12348686344) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712081637) (lf 3260783)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 15301640244) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 7305577262904345001996) (lf 1679437) (lf 1679437)) (lf 62129856929895)) (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 1144039658134208570) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 7969903248337021779988) (lf 117112149942421) (lf 117112149942421)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 85765799706652) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 1103473177566429196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087307) (lf 7010555471708161441828) (lf 14967087307) (lf 14967087307)) (lf 3293455)) (node (node (lf 121506572181645) (lf 17046683688) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 101165002031112) (lf 106115691389105) (lf 106115691389105)) (lf 7181492323) (lf 3244363))) (node (node (node (lf 1335435) (lf 100059182333963) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 1026938369496236084) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472097464460) (lf 6051252709085342334988) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140203907735759)) (node (node (lf 81605370723245044590002182) (lf 123151745187864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 126457528238156) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907527) (lf 7305658333195195957270) (lf 65427317907527) (lf 65427317907527)) (lf 25233924214)) (node (node (lf 47832447000599) (lf 864776894657544220) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1103489670912180246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 891813892429758502) (lf 15101305037) (lf 15101305037)) (lf 3178785)) (node (node (lf 6375858207) (lf 1144008871808237612) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 738675003700232200) (lf 14161584323) (lf 14161584323)) (lf 15369789605) (lf 3277145))) (node (node (node (lf 11074117765) (lf 131950724382772) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 7969669061156398088212) (lf 16040714443) (lf 16040714443)) (lf 132507192107185)) (node (node (lf 1187857) (lf 14227767320) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 136354475212896) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 6051252716781923729434) (lf 122609976533143) (lf 122609976533143)) (lf 140203773386943)) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (node (lf 483381) (lf 1103512761998884906) (lf 483381) (lf 483381)) (node (lf 15101321423) (lf 7969876242132420296752) (lf 15101321423) (lf 15101321423)) (lf 3195179)) (node (node (lf 87045020344130017658339344) (lf 117659287601196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377247941) (lf 1071946878649925640) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 1138794) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 17046683706) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 828753600833699860) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 1543675923) (lf 1035945568885194776) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328720) (lf 9150593983432754987092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 6494001599448057430048) (lf 53332287332377) (lf 53332287332377)) (lf 3178761)) (node (node (lf 10537361555) (lf 426024) (lf 10537361555) (lf 10537361555)) (node (lf 96114251527134608588390430) (lf 720652908340805640) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 53332689952801) (lf 3277119)) (node (node (lf 1008911880453062800) (lf 1026920777309929524) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127008023044291) (lf 909834881834975240) (lf 127008023044291) (lf 127008023044291)) (lf 16644882660) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 16643981364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 8191020978444014092300) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574823)) (node (node (lf 112711552835717) (lf 94560953106456) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 117660629778496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 6051252714582900473878) (lf 121510330671253) (lf 121510330671253)) (lf 17114800375)) (node (node (lf 83417800140907063963435012) (lf 954848888547082268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091751) (lf 1103490769752735756) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966939803) (lf 972878685588357156) (lf 14966939803) (lf 14966939803)) (lf 3162391)) (node (node (lf 990878240020267148) (lf 1117015860944044072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194036617376) (lf 909808493555515400) (lf 869299194036617376) (lf 869299194036617376)) (lf 15369789635) (lf 3178833))) (node (node (node (lf 1597603) (lf 136348770959400) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1035953265466703924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 7969759128750899150860) (lf 5436465227) (lf 5436465227)) (lf 1144046262788341966)) (node (node (lf 1433745) (lf 131948911951896) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 828755799991205910) (lf 119311441748167) (lf 119311441748167)) (lf 16712130745)) (node (node (lf 84023517546404981246148614) (lf 1026906483658801180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136902151184567) (lf 134702523695130) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 999900283486847014) (lf 14832738461) (lf 14832738461)) (lf 3326241)) (node (node (lf 14966595743) (lf 8412535047308448284716) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 747685501624123400) (lf 15235342531) (lf 15235342531)) (lf 15369543845) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1080963975456096310) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732491784) (lf 8486466144289054965814) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 62128917192783) (lf 6051252713483388846100) (lf 62128917192783) (lf 62128917192783)) (lf 974947)) (node (node (lf 5435957261) (lf 15435874328) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 131956831289446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 6493992588950267789338) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140203706269886)) (node (node (lf 48929945346057) (lf 8855392004271011168284) (lf 48929945346057) (lf 48929945346057)) (node (lf 532525) (lf 134703731900490) (lf 532525) (lf 532525)) (node (lf 140202833862863) (lf 972885284000301124) (lf 140202833862863) (lf 140202833862863)) (lf 3211569)) (node (node (lf 106113677910173) (lf 139649520484396) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276964839618) (lf 792726996127137800) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 352267) (lf 1080990363735162982) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1144026463994478650) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 747678907372978196) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 1812127763) (lf 1080990361923141656) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8412724221582542372950) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498008) (lf 972878685319921696) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3293449)) (node (node (lf 18143888236557) (lf 1026920777309929512) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 792710503452475400) (lf 140200686117039) (lf 140200686117039)) (lf 1585320401054597152) (lf 3178821)) (node (node (lf 2886000675) (lf 117653516009524) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 111056043720712) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 58830516477995) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1008922871206674484) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 6272568601973985820684) (lf 112713566560397) (lf 112713566560397)) (lf 61030076833839)) (node (node (lf 7527046280383705464964) (lf 125351036780568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 12885770304) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 6272631657866327261206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975)) (node (node (lf 85771907383428) (lf 1035913683047710748) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841255) (lf 1103512759985618956) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060556288154) (lf 8781623046772594769956) (lf 122060556288154) (lf 122060556288154)) (lf 3293463)) (node (node (lf 2214846487) (lf 1144046255204073512) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 720658405899026440) (lf 106115221553312) (lf 106115221553312)) (lf 1035953273856082082) (lf 3293521))) (node (node (node (lf 1409359877) (lf 9328607284) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 954863182198292534) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 101164465651724) (lf 5302214727) (lf 5302214727)) (lf 9372026984762097385646)) (node (node (lf 1695883) (lf 475160) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 7969849206241004863510) (lf 122610110881943) (lf 122610110881943)) (lf 2007261)) (node (node (lf 118209782145171) (lf 8412580074508629049372) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513974) (lf 134700912476192) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701855) (lf 8781505954281794551846) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 12819095703) (lf 1008900880973905964) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 765702099425329160) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3440993))) (node (node (node (lf 581639) (lf 1138746) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 14227767354) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 6125057704176870785044) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 811059)) (node (node (lf 3288604689) (lf 17046683672) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 139654083887216) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 6125057710773940551712) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 48930482233353) (lf 94561490010152) (lf 48930482233353) (lf 48930482233353)) (node (lf 368669) (lf 134706147819630) (lf 368669) (lf 368669)) (node (lf 17114587343) (lf 7969885260326791331908) (lf 17114587343) (lf 17114587343)) (lf 3473717)) (node (node (lf 123705863938193) (lf 8486457131592242069548) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 101166881308680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870067985174806694) (lf 3441003))) (node (node (node (lf 1400971) (lf 139647305891946) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1144031961552699450) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 7969759133148945661972) (lf 48933972369429) (lf 48933972369429)) (lf 2007253)) (node (node (lf 14161191059) (lf 10469310492) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 9150612004428334268512) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 828753601907441700) (lf 136904298930389) (lf 136904298930389)) (lf 3244301)) (node (node (lf 1946329101) (lf 123151745237032) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 76971182751752) (lf 864796144030826654) (lf 864796144030826654)) (lf 123709958095064) (lf 3162439)) (node (node (lf 15235063971) (lf 131948912001076) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 5903624713299868942348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175177957) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 14227767348) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 828743704692031500) (lf 13758980291) (lf 13758980291)) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 85765799510040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1035953265466703930) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522401300) (lf 7453367392674450538516) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121147447)) (node (node (lf 14161240211) (lf 7822194192156302082076) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1103466580496564236) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007638) (lf 7969759141945038684196) (lf 136354476007638) (lf 136354476007638)) (lf 3211535)) (node (node (lf 88521223348365) (lf 15033172008) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019320927797406) (lf 738671705165299720) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1859683) (lf 3342663))) (node (node (node (lf 1204359) (lf 3489988615) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1117009263874179124) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 675616915288408076) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 110621361578709332299202606)) (node (node (lf 385055) (lf 100059182432280) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 116561923440716) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 828753600967917590) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 116558702747780) (lf 819740897981153308) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802505322647) (lf 134700107169812) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810637) (lf 7969786164642314584102) (lf 1810637) (lf 1810637)) (lf 3277083)) (node (node (lf 6375596059) (lf 1026915279751774252) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 855766396733407240) (lf 6644359235) (lf 6644359235)) (lf 195719848296484) (lf 3490133))) (node (node (node (lf 4630618117) (lf 125353654517812) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 112162400469046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 828744804740546580) (lf 7449862223) (lf 7449862223)) (lf 202317723713584)) (node (node (lf 1695903) (lf 12885426200) (lf 1695903) (lf 1695903)) (node (lf 26941189365801) (lf 136353804124246) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 7969903249436533407766) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563640414)) (node (node (lf 963870386419851398) (lf 125354795368476) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576115755) (lf 1103492970520854566) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424395685918) (lf 909828291610361904) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457321)) (node (node (lf 53330676293663) (lf 1144008871808286764) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289283) (lf 909817289648668680) (lf 117111747289283) (lf 117111747289283)) (lf 15504007335) (lf 3424613))) (node (node (node (lf 22541666230281) (lf 15033171975) (lf 22541666230281) (lf 22541666230281)) (node (lf 95669055742090) (lf 868410) (lf 95669055742090) (lf 95669055742090)) (node (lf 5839151123) (lf 738671708118220820) (lf 5839151123) (lf 5839151123)) (lf 2007251)) (node (node (lf 11879587985) (lf 1080980466318344216) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 8486466160781729382484) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348761) (lf 7969732118148251156512) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 10404224882845061103626) (lf 1144008871808172072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 1103512763877933126) (lf 34638576148527) (lf 34638576148527)) (lf 1843297) (lf 3473719)) (node (node (lf 1008911880453079196) (lf 12214255668) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027736546106338197510) (lf 118759604551688) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136355549855972) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 15435874356) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 7453151215494289850380) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574827)) (node (node (lf 112710479126669) (lf 85769020735512) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 139646433312826) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 972858889278717972) (lf 121510599237829) (lf 121510599237829)) (lf 7986798679)) (node (node (lf 46731190542357) (lf 864776894657495068) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091763) (lf 1103475376589717516) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967087259) (lf 7305703376888051138596) (lf 14967087259) (lf 14967087259)) (lf 3326223)) (node (node (lf 720662262378037388) (lf 1008922871206674472) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389089) (lf 855765297221763080) (lf 106115691389089) (lf 106115691389089)) (lf 6913024067) (lf 3342667))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 1035945568885194804) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 6125039685380314759180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735727)) (node (node (lf 1187979) (lf 125351036878872) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 13691076684) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 747680006884605974) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161176)) (node (node (lf 47830836371475) (lf 10469457948) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 1103490770423824406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 909828290939273254) (lf 15101304989) (lf 15101304989)) (lf 3211553)) (node (node (lf 10805829787) (lf 819749694074175532) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 747682203089190920) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3162463))) (node (node (node (lf 13221601413) (lf 100064886734902) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 7822338321638029361206) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 8781325800401094754324) (lf 14966972615) (lf 14966972615)) (lf 16175194289)) (node (node (lf 1140957193) (lf 14362001432) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 136354743648356) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653068439) (lf 6125039693076896153626) (lf 135804653068439) (lf 135804653068439)) (lf 140204243271902)) (node (node (lf 48929945346069) (lf 8412670146501176623132) (lf 48929945346069) (lf 48929945346069)) (node (lf 483373) (lf 134702926594110) (lf 483373) (lf 483373)) (node (lf 17114603743) (lf 972874282441506864) (lf 17114603743) (lf 17114603743)) (lf 3309867)) (node (node (lf 87046200935750735069642768) (lf 123156845821996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 101166210138120) (lf 117111747289221) (lf 117111747289221)) (lf 16577781959) (lf 3359079))) (node (node (node (lf 9740061028098951421958) (lf 16644137080) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941055131685) (lf 1026932871938015290) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7231871355800711905300) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 1812111379) (lf 117654858416152) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 8486529211176512684116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865689) (lf 828753601639006240) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 711654513434574986) (lf 112155286732840) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251522628260181950494) (lf 738667307118723080) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 53332287299617) (lf 3309887)) (node (node (lf 1335331) (lf 1035927976698888244) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 107757508788232) (lf 127008023109831) (lf 127008023109831)) (lf 16644964582) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 17046683700) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 8781316788803793485836) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856897071)) (node (node (lf 112711552966797) (lf 3489988632) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 123158187999296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406084) (lf 828750302432985110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130791)) (node (node (lf 83418980732527781374738436) (lf 963856087936040988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 1103492968776024076) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161633435) (lf 7969849213937586257956) (lf 14161633435) (lf 14161633435)) (lf 3211543)) (node (node (lf 990879889489035404) (lf 1144039658134208552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115624272048) (lf 81369229328392) (lf 106115624272048) (lf 106115624272048)) (lf 15369789603) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 94567328546860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1144039658134208564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 7969786150348663422988) (lf 5436465223) (lf 5436465223)) (lf 1144046262788341934)) (node (node (lf 1695889) (lf 136347495333912) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 7969759134248457289750) (lf 119311441748119) (lf 119311441748119)) (lf 16711884985)) (node (node (lf 84023517546408279848181766) (lf 85769020981276) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 1103472079396962336) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 1071957877524906022) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 10671579287) (lf 9371765739143089799212) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 792721498568917000) (lf 14161633475) (lf 14161633475)) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 8486529194683838267446) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 6125039689778361270292) (lf 62128917192781) (lf 62128917192781)) (lf 974931)) (node (node (lf 2214731785) (lf 868376) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491159056) (lf 139653412798566) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076770979996205891734) (lf 7969732114849716273178) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148553160883421374)) (node (node (lf 18143619751945) (lf 9150539909450900865052) (lf 18143619751945) (lf 18143619751945)) (node (lf 532509) (lf 16443179088) (lf 532509) (lf 532509)) (node (lf 14967038159) (lf 1071964475802632260) (lf 14967038159) (lf 14967038159)) (lf 3244337)) (node (node (lf 123705863954589) (lf 7896161321232462676012) (lf 123705863954589) (lf 123705863954589)) (node (lf 954875284410613892) (lf 101166478606344) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941351) (lf 3539303))) (node (node (node (lf 614411) (lf 1117019160754192486) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 1008922871206674490) (lf 3288703013) (lf 3288703013)) (node (lf 1728707) (lf 7969741118750436147220) (lf 1728707) (lf 1728707)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 1144040757645852696) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8486529212276024311894) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 7969876233336327274528) (lf 123709622509781) (lf 123709622509781)) (lf 3326217)) (node (node (lf 15944730714125) (lf 475176) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 101164465094664) (lf 140200686117023) (lf 140200686117023)) (lf 123710025212065) (lf 3195205)) (node (node (lf 11208532131) (lf 125351036928052) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 118753162035208) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1630363545429098570) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 1138712) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 1026937269984591924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 6493929530858903093260) (lf 121509793849485) (lf 121509793849485)) (lf 69826438291503)) (node (node (lf 7527046286980976582794) (lf 94561490010136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 131954281152576) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 6493992586751244533782) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114783959)) (node (node (lf 954848892909928580) (lf 85769020932124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1103469879568367636) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960373571738) (lf 828755801064947750) (lf 120960373571738) (lf 120960373571738)) (lf 3326231)) (node (node (lf 4228128799) (lf 819749693805723692) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 738672804676943880) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3342673))) (node (node (node (lf 2483101701) (lf 105562444922932) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1008906378532044854) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 5903633724897170210836) (lf 6375989323) (lf 6375989323)) (lf 1144045712428351662)) (node (node (lf 1302663) (lf 116553870163992) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 7453367393773962166294) (lf 135804250415303) (lf 135804250415303)) (lf 1941725)) (node (node (lf 118209782210711) (lf 9150449837458353291292) (lf 118209782210711) (lf 118209782210711)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 972868784883367974) (lf 69825364418639) (lf 69825364418639)) (lf 3260711)) (node (node (lf 14966579351) (lf 1026915279751823404) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 792723697592205320) (lf 55531042086981) (lf 55531042086981)) (lf 13208400242012121219110) (lf 3490145))) (node (node (node (lf 1237127) (lf 112159514787898) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 14362001466) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 6272631656766815633428) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 679987)) (node (node (lf 5436088337) (lf 1035940071326973976) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 8486457149184428113996) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348821) (lf 6493992592248802672672) (lf 53332287348821) (lf 53332287348821)) (lf 3252619)) (node (node (lf 1269787) (lf 819749693805658152) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1103512763341062206) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 972885277557784644) (lf 17114587295) (lf 17114587295)) (lf 3506485)) (node (node (lf 123708011454621) (lf 8265105209906579554348) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964839556) (lf 891809487940616200) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175128805) (lf 3457387))) (node (node (node (lf 1663115) (lf 85764591550488) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 1026943867054456890) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 7969786154746709934100) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 10403111059) (lf 1008892084880736284) (lf 10403111059) (lf 10403111059)) (node (lf 100067571941522) (lf 9371981942711529554020) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867454570708) (lf 7010510435711887654948) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260685)) (node (node (lf 88521223397525) (lf 125351036928040) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656622) (lf 972854491231649800) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1013431976714764448) (lf 3211591)) (node (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 6051198665889813790732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175177933) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 14362001460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 7010429357724455305228) (lf 13893198019) (lf 13893198019)) (lf 1080994217999302828)) (node (node (lf 81000834017446539126980612) (lf 10469212184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 125351439925306) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 882786896194338836) (lf 119311307530437) (lf 119311307530437)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 8412490002516081475612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1103469879031496716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354476007636) (lf 8781415881189735350308) (lf 136354476007636) (lf 136354476007636)) (lf 3244303)) (node (node (lf 121506840682645) (lf 868392) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 747678904554258440) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3162443))) (node (node (node (lf 1335431) (lf 3489988619) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 1144030862041055284) (lf 56627600613411) (lf 56627600613411)) (node (lf 990904631520952460) (lf 6051225687487578062860) (lf 990904631520952460) (lf 990904631520952460)) (lf 110621361574202983892762670)) (node (node (lf 647199) (lf 3892740120) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 117661435084876) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 7010510428015306260502) (lf 52232641470535) (lf 52232641470535)) (lf 2039929)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1103473178237517846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 855785095410728998) (lf 1810589) (lf 1810589)) (lf 3293467)) (node (node (lf 4228112407) (lf 1035922479140732972) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 972859988789870600) (lf 13356277955) (lf 13356277955)) (lf 15906676963) (lf 3490135))) (node (node (node (lf 4630683653) (lf 126453166161972) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 7010438369321756573716) (lf 13893198023) (lf 13893198023)) (lf 202317723467824)) (node (node (lf 1695919) (lf 1144019866924613656) (lf 1695919) (lf 1695919)) (node (lf 62125695688745) (lf 126458870415456) (lf 62125695688745) (lf 62125695688745)) (node (lf 118211661586583) (lf 972859988790345750) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640382)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 1103512761730449446) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382309134366) (lf 101166881570864) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522857)) (node (node (lf 53328528777241) (lf 105564659515436) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 90165322481672) (lf 125907840311491) (lf 125907840311491)) (lf 16577847527) (lf 3457381))) (node (node (node (lf 79790579942186610048679940) (lf 15033171979) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 94569476931722) (lf 16107044922) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 7969732111551181389844) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 96767761850508) (lf 1117009263874179096) (lf 96767761850508) (lf 96767761850508)) (node (lf 864788446912544912) (lf 9150548947436481200212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 8191093047033168429088) (lf 66526426882073) (lf 66526426882073)) (lf 3547567)) (node (node (lf 87421711769747) (lf 100059182432296) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823216705591) (lf 666609712007053320) (lf 69823216705591) (lf 69823216705591)) (lf 53332690018385) (lf 3522871)) (node (node (lf 8265006124671624773776) (lf 918834384642424884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736550504854511622) (lf 130854232637448) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 136355549855972) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 868404) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 666609716033650700) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929871)) (node (node (lf 112711552868493) (lf 1080949679992307736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 112163071557696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 8781623037976501747732) (lf 121510599237781) (lf 121510599237781)) (lf 7986798647)) (node (node (lf 46732801155093) (lf 10469408796) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 134702523580428) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005387) (lf 7969786163542802956324) (lf 14967005387) (lf 14967005387)) (lf 3178773)) (node (node (lf 990879889489084564) (lf 1117009263874179112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691323553) (lf 882786895388639240) (lf 106115691323553) (lf 106115691323553)) (lf 6913024035) (lf 3375437))) (node (node (node (lf 1335443) (lf 9329000488) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1117010363385823284) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 7969732107153134878732) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140203773452495)) (node (node (lf 1187975) (lf 126450682724376) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 139651667968076) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 7969741119849947774998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 25233924184)) (node (node (lf 84022336846697872777953286) (lf 963856087936090140) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 134700241387542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 101166210482214) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 10805829783) (lf 100067101294636) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 792718200033984520) (lf 13624729795) (lf 13624729795)) (lf 15906676933) (lf 3211615))) (node (node (node (lf 11074183301) (lf 1035927979182309430) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 8855392018564662329398) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 6051225691885624573972) (lf 16040714439) (lf 16040714439)) (lf 16175177905)) (node (node (lf 2214731789) (lf 15033171992) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 139653278580836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 6125057707475405668378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204243271870)) (node (node (lf 18143619768329) (lf 8486457122796149047324) (lf 18143619768329) (lf 18143619768329)) (node (lf 483357) (lf 134703329247300) (lf 483357) (lf 483357)) (node (lf 15101321375) (lf 909834889216999492) (lf 15101321375) (lf 15101321375)) (lf 3326251)) (node (node (lf 87046201075363972919820304) (lf 126455380754476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 891803990382395400) (lf 125907840311429) (lf 125907840311429)) (lf 16577781927) (lf 3408231))) (node (node (node (lf 106507) (lf 117657073172566) (lf 106507) (lf 106507)) (node (lf 3288703019) (lf 1035940071326974010) (lf 3288703019) (lf 3288703019)) (node (lf 1761491) (lf 7305658332095684329492) (lf 1761491) (lf 1761491)) (lf 1859795)) (node (node (lf 3422724115) (lf 1026943867054456856) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564880016) (lf 9150611997831264501844) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526963769369) (lf 747685504442744864) (lf 66526963769369) (lf 66526963769369)) (lf 3227913)) (node (node (lf 1286173) (lf 123151745187880) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 747674506507681800) (lf 106115691372719) (lf 106115691372719)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 2617548835) (lf 105557411708980) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 972885277557686280) (lf 963883583311200390) (lf 963883583311200390)) (lf 16644964580) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1008918473160097844) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 6051207673089068548108) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826572574767)) (node (node (lf 6346382602072256233604) (lf 3892641816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 7969714098252183502870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130775)) (node (node (lf 117108525670547) (lf 1008892084880834588) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 134699570298892) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060556353738) (lf 7969876235535350530084) (lf 122060556353738) (lf 122060556353738)) (lf 3227927)) (node (node (lf 1302559) (lf 1144040757645852712) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 972858889278226440) (lf 106115624272032) (lf 106115624272032)) (lf 15504007363) (lf 3244369))) (node (node (node (lf 1089541) (lf 94567328596012) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 12214288438) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 882806691430170636) (lf 6376005711) (lf 6376005711)) (lf 1080995317645164718)) (node (node (lf 1302667) (lf 139646432870424) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 14227947604) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881991) (lf 7969786155846221561878) (lf 122610110881991) (lf 122610110881991)) (lf 1121531563521802424)) (node (node (lf 84023517546408279781031942) (lf 1080949679992553500) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 134702523744288) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 7305766428382346068006) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 101165807435784) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3342687))) (node (node (node (lf 188423) (lf 105562444922938) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 12885426234) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292496) (lf 7969714097152671875092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974899)) (node (node (lf 3288473609) (lf 16107044888) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645356941328) (lf 16107044970) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9076798002144061472918) (lf 828753601236353050) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 48930482233365) (lf 9371900838335818137628) (lf 48930482233365) (lf 48930482233365)) (node (lf 434221) (lf 134704671424600) (lf 434221) (lf 434221)) (node (lf 17114587351) (lf 111063023091786) (lf 17114587351) (lf 17114587351)) (lf 3309873)) (node (node (lf 123708011454623) (lf 8265096202707324796972) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 972870983906312200) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407143297191) (lf 3359083))) (node (node (node (lf 1155211) (lf 131950724382826) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 116555346772026) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 8191102047635353419796) (lf 1728659) (lf 1728659)) (lf 2040053)) (node (node (lf 10403094675) (lf 774704900767809564) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 1035945569153761366) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 8191237162221244547104) (lf 136903762043093) (lf 136903762043093)) (lf 3178765)) (node (node (lf 18143888187405) (lf 112155286781992) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551833775) (lf 882782497342062600) (lf 140200551833775) (lf 140200551833775)) (lf 123710025179297) (lf 3227973)) (node (node (lf 11476967587) (lf 126450682773556) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 5534689831825006821388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630363545429098538) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 85771235524636) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 1035944469373550644) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 828744804203675660) (lf 130305886871693) (lf 130305886871693)) (lf 110621361578709332567834702)) (node (node (lf 7527046286980775231620) (lf 954857684640038936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 136352327729216) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 828752501456273430) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 116558702747794) (lf 1080949679992504348) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 1103472078591655956) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885199514) (lf 8781415882289246978086) (lf 122059885199514) (lf 122059885199514)) (lf 3162395)) (node (node (lf 6375612447) (lf 94561892728876) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 747680004065902600) (lf 4765294659) (lf 4765294659)) (lf 195719848542276) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1105972) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 1026920777309962294) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 6124994653782087483412) (lf 7449731147) (lf 7449731147)) (lf 1974385)) (node (node (lf 1433735) (lf 123151745237016) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 882787995705966614) (lf 119311441649815) (lf 119311441649815)) (lf 16376496348)) (node (node (lf 819742003734659206) (lf 112160655638556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644571321) (lf 134701180911652) (lf 16644571321) (lf 16644571321)) (node (lf 12913288357932668993614) (lf 828759099868315690) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3309863)) (node (node (lf 14966841503) (lf 1035922479140782124) (lf 14966841503) (lf 14966841503)) (node (lf 11953868503918561476612) (lf 101166075904008) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13208400238163494748198) (lf 3514795))) (node (node (node (lf 1368199) (lf 12885426187) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 15033172026) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396716473473078755344) (lf 6493992585651732906004) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1666396739890462770)) (node (node (lf 5436219409) (lf 1026937269984591896) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1117004865827848268) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 828752502127362080) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 94561892663336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 134703328395332) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699579599) (lf 8191327254005001420868) (lf 140202699579599) (lf 140202699579599)) (lf 3359031)) (node (node (lf 123708011454609) (lf 9371909854331165917228) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 972874282441244680) (lf 1630279) (lf 1630279)) (lf 16711999717) (lf 3162479))) (node (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1035951066443415610) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 101165002522644) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523817079)) (node (node (lf 12013723795) (lf 1026906483658653724) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 134700912082952) (lf 3557072917) (lf 3557072917)) (node (lf 123159866687700) (lf 7305658340891777351716) (lf 123159866687700) (lf 123159866687700)) (lf 3293453)) (node (node (lf 88521223397517) (lf 126450682773544) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287656606) (lf 675621309442588680) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 123709958095008) (lf 3227975)) (node (node (lf 12013854883) (lf 1026926274868150324) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094859710474) (lf 6124985642184786214924) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16175177901) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 15033172020) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 7231790286609372577804) (lf 927853687049044106) (lf 927853687049044106)) (lf 1957999)) (node (node (lf 95117487743109) (lf 1026906483658555416) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 1080989262411497530) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 909808493958610964) (lf 119311307530389) (lf 119311307530389)) (lf 8523800663)) (node (node (lf 1220629) (lf 819740897712701468) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 1103472078054785036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967087315) (lf 828759099465662500) (lf 14967087315) (lf 14967087315)) (lf 3260687)) (node (node (lf 121506840682637) (lf 16643981352) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 792714901499052040) (lf 35738356162593) (lf 35738356162593)) (lf 7181475939) (lf 3195211))) (node (node (node (lf 1204363) (lf 9328558120) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1008923970718318644) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 6125012663782550487052) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203907735783)) (node (node (lf 647215) (lf 426008) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 123158993305676) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 7231871356900223533078) (lf 52232641470487) (lf 52232641470487)) (lf 206716307161176)) (node (node (lf 47830836387863) (lf 7822239228152575868956) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 134702523662358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 882806693175001126) (lf 15101305045) (lf 15101305045)) (lf 3326235)) (node (node (lf 6375596055) (lf 1080958476085526572) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 720660604922314760) (lf 13624713411) (lf 13624713411)) (lf 15369789637) (lf 3178841))) (node (node (node (lf 10000375941) (lf 9329000500) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 7453160227091591118868) (lf 14966972619) (lf 14966972619)) (lf 16175194349)) (node (node (lf 7600842271574581133446) (lf 13690830872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 15033253984) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068487) (lf 8781623039076013375510) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884563509310)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (node (lf 532539) (lf 134702523826218) (lf 532539) (lf 532539)) (node (lf 15101321431) (lf 1071957878195994672) (lf 15101321431) (lf 15101321431)) (lf 3162411)) (node (node (lf 53328528777233) (lf 112161729380396) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182403) (lf 972867685371379720) (lf 125908377182403) (lf 125908377182403)) (lf 16040911047) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 15033524320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95668988559498) (lf 16643981370) (lf 95668988559498) (lf 95668988559498)) (node (lf 1745107) (lf 6494001592850987663380) (lf 1745107) (lf 1745107)) (lf 2023651)) (node (node (lf 1204243) (lf 1144030862041055256) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880044) (lf 8412724220483030745172) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 8781388857392947822624) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 10671595675) (lf 3892740136) (lf 10671595675) (lf 10671595675)) (node (lf 96111964126363120197550110) (lf 693631310173929480) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332690018337) (lf 3211583)) (node (node (lf 1008911880453079184) (lf 954863182198259764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 972881979022753800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16108011748) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 16107044916) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 7969660049559096819724) (lf 42336231399437) (lf 42336231399437)) (lf 62129856929839)) (node (node (lf 95118293049477) (lf 1144000075715018776) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 116561118134336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 6125012669280108625942) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 918820090991247388) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 1103489670241091596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005339) (lf 101166076264484) (lf 14967005339) (lf 14967005339)) (lf 3195157)) (node (node (lf 990879889489084556) (lf 1008923970718318632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 891794094777597960) (lf 106115288670369) (lf 106115288670369)) (lf 15504023779) (lf 3391821))) (node (node (node (lf 1597587) (lf 131950724382760) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1117015860944044084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 1302673) (lf 7113965592) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (node (lf 122610110882003) (lf 6494019608349008805910) (lf 122610110882003) (lf 122610110882003)) (lf 16712130777)) (node (node (lf 84023517438318590189256710) (lf 1008892084880883740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1103512760656707606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 972878685722574886) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 12819112095) (lf 7822239236948668891180) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 738678302235164680) (lf 14161600707) (lf 14161600707)) (lf 15906676901) (lf 3244383))) (node (node (node (lf 13221666949) (lf 100064887128118) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508196) (lf 8412679167994082541622) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040845519) (lf 6125012668180596998164) (lf 16040845519) (lf 16040845519)) (lf 132507124990128)) (node (node (lf 3288473613) (lf 15301640216) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 15435907174) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 6272631660065350516762) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204243140798)) (node (node (lf 48930482233367) (lf 954848890023739420) (lf 48930482233367) (lf 48930482233367)) (node (lf 532533) (lf 134703463465030) (lf 532533) (lf 532533)) (node (lf 140202833862871) (lf 107764488208452) (lf 140202833862871) (lf 140202833862871)) (lf 3178801)) (node (node (lf 87046201075363972919787536) (lf 11543593004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 972868784883023880) (lf 125908377182341) (lf 125908377182341)) (lf 15503777959) (lf 3424615))) (node (node (node (lf 221195) (lf 1144031962425442390) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 112157300195386) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 7453232284685629177876) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 5570207763) (lf 1035951066443415576) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564863632) (lf 8855473099850629562452) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12691792317210438565912) (lf 7969741125347505913888) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3260681)) (node (node (lf 18143888236565) (lf 139646432870440) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 765688905285599240) (lf 140200686117047) (lf 140200686117047)) (lf 1585320401457315872) (lf 3547567)) (node (node (lf 2885984291) (lf 475188) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 972886377069330440) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61030076604459) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 963886874261880884) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886871749) (lf 6124994649384040972300) (lf 130305886871749) (lf 130305886871749)) (lf 69826438324327)) (node (node (lf 7526974222789667537028) (lf 105557411561496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 6125057705276382412822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130743)) (node (node (lf 117108525670533) (lf 1026906483658752028) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1103503963892465676) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060556353690) (lf 8191327236412815376420) (lf 122060556353690) (lf 122060556353690)) (lf 3277079)) (node (node (lf 2214846491) (lf 139646433312808) (lf 2214846491) (lf 2214846491)) (node (lf 106115624206496) (lf 1071938082556772360) (lf 106115624206496) (lf 106115624206496)) (lf 15504007331) (lf 3260753))) (node (node (node (lf 872488965) (lf 100064886702132) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 918834384642457654) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 909828289194442764) (lf 7449747535) (lf 7449747535)) (lf 1144046262788145326)) (node (node (lf 1433739) (lf 954863182198259736) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 972878684648833046) (lf 135804653084887) (lf 135804653084887)) (lf 2007277)) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 1103489671583268896) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 7969849215037097885734) (lf 53332690001951) (lf 53332690001951)) (lf 3211559)) (node (node (lf 14966579355) (lf 918828887084318764) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 972865486348091400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808365639) (lf 3408225))) (node (node (node (lf 319495) (lf 1105978) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 13690830906) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 8781370836397368541204) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 811091)) (node (node (lf 5435957257) (lf 16643981336) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 17046683754) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 7305658335394219212826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 48929945329673) (lf 8486466129995403804700) (lf 48929945329673) (lf 48929945329673)) (node (lf 434205) (lf 134705074077790) (lf 434205) (lf 434205)) (node (lf 14967038111) (lf 118759604551760) (lf 14967038111) (lf 14967038111)) (lf 3391797)) (node (node (lf 106113677893777) (lf 8412670155297269645356) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 1071950177184858120) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 135805189808295) (lf 3391851))) (node (node (node (lf 1269899) (lf 136348770959466) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1144030862041055290) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 6494019607249497178132) (lf 1744981) (lf 1744981)) (lf 2007269)) (node (node (lf 12013707411) (lf 85765396955164) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 8486529217773582450784) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 6272640672762163413028) (lf 136904298930391) (lf 136904298930391)) (lf 3195149)) (node (node (lf 2214830101) (lf 116553870164008) (lf 2214830101) (lf 2214830101)) (node (lf 140200551833759) (lf 909804095508938760) (lf 140200551833759) (lf 140200551833759)) (lf 123709890961569) (lf 3342661)) (node (node (lf 12013838499) (lf 7114014772) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 1630361895557480490) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 85771235573788) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 116555346772020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 7231799293808627335180) (lf 121509793800333) (lf 121509793800333)) (lf 110620845065368920025317422)) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 7969732112650693017622) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 116558232961156) (lf 1116978477548339228) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 134702523645972) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843421) (lf 828759099599880230) (lf 1843421) (lf 1843421)) (lf 3195163)) (node (node (lf 2080595991) (lf 11543150636) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 792716001010696200) (lf 5033730115) (lf 5033730115)) (lf 195719848542244) (lf 3391829))) (node (node (node (lf 1409392645) (lf 112159514787892) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1035927976698921014) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 6272568606372032331796) (lf 6375989319) (lf 6375989319)) (lf 62129856716849)) (node (node (lf 1695879) (lf 126450682773528) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 7969876227838769135638) (lf 135804250415255) (lf 135804250415255)) (lf 2089087)) (node (node (lf 963857191810515078) (lf 116558702215196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341803) (lf 134702523793446) (lf 4228341803) (lf 4228341803)) (node (lf 12913153249393488019486) (lf 792726998274670634) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326247)) (node (node (lf 1318945) (lf 94565114003500) (lf 1318945) (lf 1318945)) (node (lf 11953940561512599404548) (lf 855774093314916360) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040911075) (lf 3375461))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 15301640250) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 7231862348601457147924) (lf 1728595) (lf 1728595)) (lf 2023669)) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 9372062994310682837068) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 7010501426313609642016) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 10404098780955983101962) (lf 11543085096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956091) (lf 1103500669115629636) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579551) (lf 8781623064364780814404) (lf 140202699579551) (lf 140202699579551)) (lf 3408183)) (node (node (lf 864779649745649808) (lf 9371972904725949218860) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687883331) (lf 111063023042568) (lf 56630687883331) (lf 56630687883331)) (lf 16712081639) (lf 3244399))) (node (node (node (lf 42334217805837) (lf 85765396856856) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 123152416636986) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522515988) (lf 972878684514615316) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147495)) (node (node (lf 14161207443) (lf 774704901304713244) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 16443179016) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454570708) (lf 7969741127546529169444) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326221)) (node (node (lf 121506840682651) (lf 139646432919592) (lf 121506840682651) (lf 121506840682651)) (node (lf 1144019871287591070) (lf 693635708220506120) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 123709958062240) (lf 3260743)) (node (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 6272559594774731063308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15906676941) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd438ec8090e393a8e03680cf04ea01040404ea1805e0f6274fc17703953a761068d709d3305cc4804e7380ba3a626b9c1ad018d1c1e03c8d7281531c1c0544e4d8e6a021238ac2b11c991c1602980a900a61c143fc87151ce604b274dc63f08ad3a662e4823e933318244cc4e9780e2388274ac7790dd11b7e02980730dbe39fa3fac7f50f99386670c81ce87ff0e841ff4e059c0a02a26e9c29f1ba53a4e3bd878790161e1a748c0790556031a380c05301521c0440486e900d200147354e8f85c2031a703c0e303c11df60548e07025d019e05487010e0a20243fc86e90efa019c00383e09d1b017415680c69d1701ac744ce25039d3a0e0d0806f1d053a1e2b1845a9d0b0c0c39e4e8381e20c0c7104e81806e021273fc43100a60e841f14e7d80a60f8a73cce79015139ee054870110121e4422b4e798e0a1bb4034470b8e1602a273bc48f09f939d6029814d025d0ffe2f783fe9ce70c0411e4d7b8ad235ea738c6ed0f291b6e02986da9cdf1c040544e6d8bb60862735cdd504610cde35983368feb20343fa865c9cd31e4422a4e6789562af2732c053049200ec0324e638dda1d4a730cdcd00d5397e02980669cbb0e1c1694e5b8ad2116a706c195015e0304360862306d218f46f1c38505d91cf60298e0d0f661cf41178011000a378a706c0530de21c647064e059c0a08d23b4c7e30ed1396613482e49caf38243904de9802e02a46f486d88e971ecc3a54def80f237ba722c1f51c89395602d81bb097204fa724c1a100de39223bac7f90ee9394e0fa828e9ca3192c6be4e4f81e6375a3c1c76d0f05393632582ec9c97060c6cd4e4986ce05743b587b30e49391e1a4892a8e6b1cd405447038e0602a26f5c345015237ac0ae4d7b8152116c6bd8700915f01e44574e4580f209dc1324df983e637e2721c0f300b606e409e4e4180a6032c04080671c7f1bb437c4e3d81e204b212bc34504ad38ee509834914d11fbe02e87ee9c7301c412b4e37869e27ba545c349151538d61a489be9c670aac1334e199c121cb250fc79b0eda1bfa37ec74b0f661bf24a7c0e105060b92499c3491265238603a80e10506386236ec6dd0f3522be0fd82b304cd222e44588af143e042c48d488b91160424086894e91172384087888a9c630ab411e47438fe21d0a3f7c2ad0fdd38be33e86a89c5b15bc3dc86aa8fff20043ff47098e1202a23cfc80d0f3d38ae0ed83968d8f1a1c29a86c69b9706d41c14dc181be372a407c811101e3702387c70f10161baa714c3491201375e02d81b91bad1d1e40487469c4f07c42dc82368e731fe439c4e258e5a1bb63fc86ec9c4705340e44e2180aa02a470381349c3f030c1c146f790161bda70ecdcf059d386e6b287be9bb719746ed87be9c33012404a4e0f80e2015c0f88e0f04b21cdc3a4c80b0e91381670287389c2f076c1cc4dff80ae383a39ac70110121bd236fc7830dbb02a436f870a8daf1cd439e86d70dba1ba43c08dfe9c2b1c1405446db81521c0438286d70db61ba43be8dff9bfe01a2709c39d01520f8c3828e118ff21df2707c1f10461383603280030259380670080a89c17381c0544e039c0602a2704c7f90e29381e38a8e058ff21c12701c7071b1e04b2700c70905a21d5636e87549bff001c1f14dcb80ea060c6e5471190121c426fec0550076034c0a68dfb80ca37360548dcd0dd137e615c805d062208f2391c7e30e4537de1068af09bbf377c39a4df5833e04b26f9c8090e691c7e405871e9be30a3c1498079056a37be0fa82668ef320243bc4ded815237ae38f8de990161c0a6f3c72903953796079813c8e2f1c5c3f1873a9bc704b40328de18e22377e40486e88e571cac6eec80b0e1d376e40887f2844301e41104dd98dba1cf23ebc80d0fad375e189813c9bab1cf405486dd0e11088615a82628433086400f82209ba707c41174dd1859a373e054874f1b9b20243804dcb808e02526e4c05d05721fbe0f9823c8dc71b8c3f746e78cfa1b9c3624d67804200c410b476589a2134c2258d7686fb19f46b3437b86fa03041bd46e58dca1d926e3c67909ea1ad26e2c1fd03fe19ca6dbcdb70dcf1b9c4074dc3838a15ba6e0c67d0d8d36fe3fe8757901a1d5a373c6e70ff61aaa6dec6970cea0cc435a4dbb8cfa1aaa6dccd89006536de34486c68ebb20443ae4db58a461af26d9c129060d1e8640087a09b631a443664daf83b61602370c6e10ec20c1a6d6c3971b570b8c16d80c684bf0ad412f4da9856609826d3c6c30c82203c40887e89b4b1a9c2b687b98ffe20043dc4da388c211f26d0c01d005e0f4a6cfc4c9098204126cec0f70231366e07981189b3317043394d97823200b410e4d958166030c0f04d9380be0fbc34f83ec9b231dfc6c7c7e30e2d36361f78d8b8b82172c33940bf817202fc0194d8983ee07e433944cf8d3e133c02f844507dd361e02f844507d9361622780c69b07199c33684d08f5710c422c41e990121eaa0f1c1e9015e078a6c0c6750d221ad26bfc5ed0bce1a4c35a4d7d81c60e3c1764d7b90121e426bcc2b10c71135626a8669099d15ce0d881e10ae61af26bbc05f074a0fba6bac5310d7935ce15b82629ae31aa42cf8d6f8ffa1f0640687c09adb198c6b5c6031ad314a435e4d678d521b143fd8d659022203a6b1c46908d600ca6b0c1fb05660912127c22b049d) (ReplayFast.packedGroup 6 0xf6e3e187d887a30f4401083da9f47012c20c8fa1874e0f4a7cfc52108ce12527cec79f0f82167432b847c9f3719dc35e4f9988ce12627cbc6a309ad3e5623284969f27119424a4f91879216ca7c7c1db07293e3615a837e9f171dcc3c94f898ffa1aaa7c3c11709313e162c9859100653e0e273847d077210b27c0c4670a293a3e16c8e8e9eff18ac31481d90af93df631580c683b307640e980c69ef70b7c1cb4f7985be193a7bbc1f504c11ffe35387ff0fb13dd63ff86aa9b970ad46e54f7380ae1e047088dd91c2a00341184f7180e610f43de4f6f80ea037c0634f6d803a085a7b5c5230a353da61d283ec8feb1fd42dd4f678096025a1b5c34506d53d96026821c9ec71bdc3bd4f6187c63a540344f5f8cee08721b3c29b070e1c243b583669ebb00f41f18f5b9d2a397a7acc0fb1d6d3d5e2a98f5588da14527a9c1b301f605aa7a8c60308553d3e05980b10c6d3d3634d86cc9e970abc78882e89e9306cc09e4f47834a0c0c0964f4588da147c2a385149e8703d40d5817b02d53bee1d284c91df53d0606880430822021279fc1ad071a079a79ec5990ce5330e0718dc10306011c14380970246322629686790d79311e623814902ae330a623cc4702a2322279dc07503213ce629786bc9e6f153c2bc43b187620ebc3394f358f060f826f5c071054237aa6efcddf046138f61818e3d0e2e08ba799c46509253cc631486ca9e5f0abc071838d05c93b560708ed49e5b07b47328f2b9bbe08ba088c35502213ca621a87bc9e4f016c0dc80c69e4b1a6c2a786ce9e4700dc2088e5f1e4338fc0414f1f8de63c763cd845a9dab23841418049013214c476a4f1b837604f278cc38906f13c5e0dc82af07120c4c1bc4ed7853e07c403880571c2a1ce476b4f158562192c1744d7380b635ca789c2a31c293c462fd86bc9e1f0d140d0815c9e1b17f41484d85837a3612785c39d07c13c2624e813e9e0f16d41f74f05827e00bc1f64f039cfa0f5a771c44f1dc53c06191831b0ce5361615e8d849dff39c422a4efd9c4a072a77dc44b07d93b8e3648ee29df316a43394ef78c7a179a77ac41101053bce29684949de315ac0e54eef9b120872776c03107a93bae3de870b0dd21e0c0348ee9800e0f82773c6750d793b9625581349bcf1ef46f34ee3857a18e2770c47b02253b7e0b681209dbb05b408c4edb874a0fd276cc025042d3b5e117830106f13b5635e85ff04313b4e14486bc9da3362410f4ecf8dda01a2766c44d1aed3b2e364837e9d930e741f14ec787160cca762c69b0d951e9636482bd070119763d2865c9d170e141bc4e83874a0f5a740c1870d7939f61d583a90ce539d6024828908420262737c1a30f7939ae0328de11be9397634d854f0d95396e3dd856c9c9b047c297818e9c830cb409f4e27829a37d2707c6b30bd535ae02381831ad50cb63518326864b0c94335832c8e0b01743824e0d88863832702c0531d1537f60368e4c9b2f015c7354d8d80ae3812408c05f1b191b7e21c86de8daf016436b480d833237f2267c4cf09a1095e03882569017035c22a4809886a396a400c29b1cb90ffe03983fe8ff30a9474147f780b2389a3f9c06d1c811fc60268d968fcf066473a47e5886639f23f1c06d1d011f7614f8e0e80d3014c034406580a60192035c05300d50576037815c845f015c117408580da021212cc07104b1057e037815e82c701bc0b143e380b20f8a040c06d01010fee03983fa87c301641f043e780b20f9a1f2c05907c9058603781608467015c119423780ae08da118c057046108d602b8234826b015409a412f80aa04ba098c055026104ce02a8132825b015409643f980e60fe21fec07307f9020e036808284b701c412d47cf90021f3a3b0c8010ec11f0e40087c28f1f20343c747338ff21cca3dec8091cdd1b5640486d48f0b20243ee476f90121e123a2c76f0e891eee3de87ba8f4b1ef43d247a38f7a1e8a3edc7f10fb51f463f887d08f8b1fc43e246d990221b623eac8110fa91f2e40887ca8edb1db43f347b58eda1ed23cdc76d0f351dde3b687768f671ecc3f247b18fc61ec23d4c7e30f511cbe3f1872e802f202c00b477390161dca32ec7f70cb91b663f9865c802f1b6400b46d58daa005a761c34503420a841b34ec1856a099a6e9c0571ba537d607880551be93aee0cb8eba9c6301747184dc78d2a371a6d4c0791b51097e03c825e9b3b01346ce409d80ea027204cc075013108f602e823c880f01ec203424580ba0912120c05d048108fe02e823e84870174121426780f2099a130c07904c1098e03c826284cb01e413244958cf212521f7c05f07dd04f602d813c8287016c0a1414580b6051204bc075012d025603a8094813701d404d414180b6050209fc05b027d16ce33b85b2893719e424d44978cf2125a249c6790925126633c84988d6b19d435a416b80ee05aa1f8c05f07e10fce02f83f287db017c1f64e3380f238ca6c3c3ad1b0d358602e8d609d7f05640e54ebd835a379602d8de49d7701bc075816f02b93a2e2b58e8a9d7317fc35e4d6b81be01d404b80951ad6078275bc05b035a04f275ac60305193ace14d80d9070e0b32758c603084538f60d08057060638f2757c5b107a93ab6011802f07dd3aae0d8857503c13aa62ba81e287eb017c1fa4ea7891a048a3b5c7b30ed51e2e3b6878a9d4b)) (q (ReplayFast.packedGroup 6 0x1b3282bc29d019e385237ecdc5047905761a2826f20ae057400180110df9415e39287230e961bec12b800501011bf614b86fca077067c07881349d4301540d387089bbf0ed43394dbf853e08da69cc04f07a934de0c08fac9a6b069409a4cd7997a19ca0eec1dd0af932f6224894b876a101a0ecc1d910d9221e65e8cd7110e04344a54cd78212043c46e4cbd9156245c0858a1a994b017411f8029018d323e31388778d321b2a43ac46510e71a8c33948718cb20bfa437c5870b3921b6295857c90a71a741b786ce90a311b428a8fa709ad195632a87c50b3e194432c86a91b7e0bfa32ac75910060bfc32a86a8909f06bc7f5484d8d76212e0c7818d008e0262424c6a309991f662c387d90be521162c387bf0faa17ca41cc6090b1217ca41bc60301260a3a418c01d1d4120be025809c849f093c41c8858849f093c42548278582190a127c859049e0d24422424f90b20bd4419824f109219d40148075004e01e4346822b104e1804417829105f616a4339845f10d218242c487f4904f209c419482f906621e405c80b70c6a207442c824f109200a411e903b016a00ac03c86950d220fd41c186af1062213c41786091a3920c66528d391a6a34dc30484a310d920be03b8365068a34bc4378c8f0946335a413c8790bcd093e05b8029047a21644198879103a02e403d807500f217943008635051e0a441608207049e2144417887110ea08ac3a1cd1b1a5617bc699424f816e00a411e824f10e6214c418887704561824699424f909a1aa44018743069220dc422824f104d1f0e3e187ec90730d2441348359bbe01a2419c833107220d2611c07b00ee149428c4c1f997a308c2058c1e997b10342078cbc90670d2c41950559aca1b12829c6070da111f63d1847ca0a317e435e504f8a6210a2423c51f108d207640e833890670d24419484990f20d24424504d80ea01e4147828b0c02411281ec7c50eb121e603a807905be21e27e1c6bb051d20fe03a8077107d20e61aa88389a7f149c2798f929a1310f4680c6230f661c2267dcc5102e22fea426c6830cfe213267bc20b177f161c2cf484780f601dc2a58518907f14ac0ed818e903b40ec05b801b005219d411e881d1c9a0e3c1c581db109633ec41c882719ee085c4198bbf0416210c4238255107e210629286bc907f210403c85ff0bf220fc4248453059234fa5dfc079177d33de1c7807919ee3f0a67dce4d071e19d481e852f0d7a0d5467b8349106933de00d8029209a333e300821c977f333c67b834519f62efc1258d0899ef340464c830319ed40f603a8027003601e403b811f03221aec147834906aa20d2425d03d109540d627a867508ca1a5440884d2903f01ec03b8521209d207681a881d103d40d61a690349b671a3c6d9447f88c2137c23f4e4d80ea009c00d80771c9a062a667c07500f201dc6128ccf04de3342827c4670a35413603a807900ee0a2c148838f20971aec0c75049803600a410b45bf8b7e19ca7afcf5f052121e62fe828e909f213c1b28878a08f0a44822c01b00520872821c07b00ee410623685550a391b863708814900f0c1c3728806903b0d2440e503f806e397c71f87e2a07b0d2441b503b804e02d409e485590aa0d3c41c50398d2a1ad281bc0b701560ba281ac357107140ce15981fb047d40c66f0812ca05f0ab4814502d80960262101c201040619ca815c071052e1c22814c1f3047d0ea61d4846507a5409e2ba8560a04b16e41f2502381e21df2810c4070a463eba80fc07308761ef280ec2a50352385280dc151026533d62b2854299e733cc2b2856b19e933ce6ae856919e5406607082790131405e0da816aa02b038c809c1af018d105e20b86bca023038c807c1b1018d403622683f2a0170e341bc480f901e1fea804c5a3200f35bc35450058b0e1682781c0511e054006206840b180d312e625833a9eb7190c663c6e31005312e34a81af2001311e7ad83e0987f311c61f814902ae331c2f78cb2987f40140a88c3f0bde312a802cc790bde3232801cc0f02a22fd2800c1e709ee0ccc35a4fff889a1b2a7fec0df18193fee01b840d01051bf613786fc8e9b1db43a64e5781d6052472b4ff9809a047a7fbc6f501011bf604086fd1c713fd60cf80f102b93fce21e85ef01a2103404186f50ede0ff27f8ce3f01013fbe06b84310ef93b860228ee09fdb17bc3104feb80f20ad40634fe9857208f2089c47b0226397a1bdc55506f51c3e07480f117ed044e38781129fcf0e940258421013218041ec4fe5802e1baa3bec0550ef9395e0cf815d1cae04ba7f1c0511fc316c410e4fdf80a200ca7eec5951fb71a843394fd9816602c436486369faf0b74301808d051d3f5614b81ef04d609627e9c63f05a53f4625e8fcf836603ec0a24fcd896a3f2e22583f29f4f11147d34e0b8332382c0994fc9836a0ad41bc4fc7850e0bbe070809885cf0bbc05882e69f8b0e540c286bc9f870a341478fc1830e3b4a6dbc3651b6d3efe15783829af3113c6bc456f8f42136c29a8fbb06b61e7c1ca87b7037e15ba7dec5850b3d3eee23084db08fd3ee63e587be8f4311843d04fb78f82167a7dac7bb102d1e8626d86c708fe1e8440a4fb38a4e1af27d8c52709253ebe23685169f5b03d40b5411d8246007408e4fab8c161b127d4c46709253e9e1d683ee9f4b17f42f347d98b3a) (ReplayFast.packedGroup 6 0x145a85dc3b5074e42ea8bdc3d30b6545e60248096a2ef1a7436751758776368a8b9c3ad088a101a8b8c41b0d79212642484d4a2df1a6c339516da24e391e1ab8e4693ff0d34486493b927627fa8b5c0c3070144ae8b5912a9f0f14b41e58f869eeb19f47ba516b869e0d2452a51698692298a8b3c1b506fd3e0e2738f830d5923161a788c4a2cb0bcc17f516388de00ca550c34f1541458619e8b3aa2bf1a0c354515d805e008408f4f838a621ff43cf8f82a2b71a5426651598f461f1a3ffc67f0ffe20e249dc357069e24ea4ffc91f06a627fa8abc7fd0d5145563eb91538fd619028a8c6850c221b0a8a7c587221d2b46305861715a1223e087810d111d44c62749130a29b11c4339514b9f3a1ff28a4c0dd1cf5451e2c38e9ca28b008410e514385ba0a4a407c0c103cd1ee63dc86ac8d57203c355491b9266246a567cacf15a9450630586e6a27f08542d9513d8356077a705c1ab018d24a602a8e0a87b70f6c2cf490b9252242a89dc4db152144e64fc834d123944de05880af04ce00b40b551358d221b3a899c4e709b62b0a898c4db1195220e1a48882a25f06ac0f2512d83ea0872497c357069224ba499c357126524a61a78357069224a2516c9f3069a245a485c9ed121527de27384db145927b61a983471211246e4fb834d1235242e485834d13d944ae4fd834713dd22ce27384e9116544a60d581e0a24f24341a689eea0cf035c833415d853605726dbc6891b6d3abe0288eae9bd706846f54e0581ae3812892c0d721cd448e22490209ebf1adc7af507581ae41d282bc06d20ad3f4e06e8fd2a03b015c80e4ebf81a63afa67ac43519e90dae150836a9c7b0a9471e46df81ae1b7a79fc0e31e7d429e02090a6a243068c0b148758cf221d2812c44120493bd60688ef4a02b0abc80a50278362409a791c0d11e45095e15082569013036c404480181b220021ffc43907fd1fde15187f68fe700dc3f9510383fa440a871c05121c53fc62188ff0a19b038486650ab807e42aa728c2b11ca144760d6813ea0e303ec83847a5837a1e927a4c0fb1e911f8e06587e2a1a3170c8685119883a0a0488c911d0131447e2038467074e126288ec01f004209840628406a23716e436b5119816202cc1308031080d445e22782b7018d445622584b51ed1444e229856c90db076c436511183e608f223fc10d08fd443e106859e9093212475e510d86de4162885c2ad04854426016801d0439019e0338001001e311a883c0f3003a00bc882c3d7211e0f52881c30d048144060f98240a1ff1ef400783e0a1fb191466386aca1f7378472f4c4b8716312a87cc38f21a53ace1358eb2a1ef112415b86348daf3d8436b4dbf83e236fa87ac69b08da155426650f38aaa3eba878c04d024143be2938494a1db038c2bf50eb959e2b4c3048ad6959f18443058acea1d31a8c264832a99fb00dc67e50e78ad6116a872c1ed054a08ba871c27721c316c486fc1f50435437628f90db88ce145a86cc1b71f59435e2cb80329fe30e7c20583f89db3171c8314da983f636a267ec0cb1fe20192482ccfd04963b6247ec0fb1bad23d647a88fd11fe083448248fd8412082c48b48f591ea23f410788f6a1ab0b942fe82eca1a7038c0ef81e705ca0bb4295909e8ec303cc187813c8c6706e41c046318c62031431946c58c221b1440a87610f9e0c1432c85baa1a3199c330866d1b8a433e156823ea19b09e402580949f17104402180d108660e747c58f0b0ef638443b98795077a13a422a4f8b8822010c06884df09c60ef47c584549bd301bc078819f1bd12ba626f84e309ca2ba2865c39d086610440218f411bfa1be409390c99c220f82835c5b920d5431e2988192a18b14b424c50c382fa025a860c5ff0cee35a285fc6b30bd942f60cc80d90ef942ee10b85b2a17338e43a5902aa16f0c047e450b5834e12ac09750b39f3e0f4a858c1a7025942be1808336a15b1af432682e89db30924685401980323b62855c175019a020a752c6b30a0101160228ea49e2314a478850a98a5a119424c50a784ea0212852c8030d59423620f908c8dbb1b7422c50a383e2365a6ffc29f1bfd3cb61248f2ca143203c717509f8bfa1af284ec7390461426e05e80ad05d92fc62fe85ec96f32fc42078b78a1331a9c36c87faa12f1dfc7088d8f1c2a002c09750958cda199c26950938bda17ac2c785b2a1230a94742508f8a5a3e4a846c4210d79408e388812c974f0e841fc4b7f833e408a5b4c5210d792d9e5b38b8116ca05c45bf4b6796ce2da40b98ba696cf05d40b78b669ec300540028f60a11710241ec5089807a397c1df87730dd5421e16f839890af0d2442b50858dd21de41f04f5d9ec6020a732ce650dd208b43de4c978946325a690c39d1eb933f667e824d1a41420e123824917b9420664f8bc7029a338a83fc24b02ae317283ecb9f02962e1a677ccad029a33ba83dcbe3029e2e8209ac2370e2e04d283cc48d0d79205e72d8816a0ef09dc1724d078496092468350758dde1dfc1f080071cbd1b5e36b8230a0e719b43388204a0e306cc25e813e9d4b03440d181731dea3a9482d506f8a4a064a836c1ed20d70a9c1185069823e04642978492a0cf1154767cecf0f2941963ba8788a0c711341f750618b9e40a282fc0c30166079a82ec0b301621b2431d505b81d605cc0af50598d3a))) (q (q (ReplayFast.packedGroup 6 0x368408d52a38d221b2c15e9134a54314045aa529f9b4248e2317c6990c5e1b3294ec04f07a53df63148f7ca537100428a5299a52a1b34367839507264a5e1589010a52b0dcc1b880c6a527152c2be4be398fe2f8c0a48cb6a5230a4c14882d704cd450e0449142a51f03040618636885701d403d842aa51b01dc03d851aa51704e4269925d09a1346609c832a952f19a4335810482bb033c0ae48678a4a346230bca970c2e2a6240dc86709da206a944c71f0dd54a1e27588ca9a3348b428d8f57036e031a68bcd131a2e3462407c0b1101d35062c98d40876f11bc1db5283a50622ca942c29105260b641335283869249ca93ac5471f5d29c61a48a70a29b1a7c8a6517b835e49440f34d418bf245ea619c07b24e930c66188d41186609c46864c31a50609ac13a8c30a50730b41378d029a2f1b0468b5281815602dc17248c582d2231293fc2ab04c521ce2368872a17742ec2035279818a49e293ec35b06f949ee0d9813ea4f302cc1724ef580863bd293bc267056e3de27b6c02d1ed949d61d38032a4e729742738a58a4930d54924517b803e00c48bd4c55a4da31545ca814d189149c6074812ea4df0b7c149526d976e2e940a98c94976f051c0a48bb6a4d70b7c1468ec1072d49a62f78258a4cf17e492d526586560c9c0dc813ea4c71194281526197b2261a461c8c3069e229a724c2a11c912ba6574851a9c930d14724525f857a18ea92ec44b07dd496e33b884082cb05940c681ad020949662558b7e912b0d1444a4e419c820c9205fc52508ea05a405f9257a3b2146a05fc525245a145c2038169017d32060b38516900f19f44038dba97cf2f9c64051c38d4249143394d078072397a5eccbd9177a341c67c51bfa38646fa539ca19069229ca92ac32b24a703fc3395251816202bc1bf44b7a48e193a257c4af096e3622922c2f72489493e1878672a49b030c1f7524b897e12cc3395249869226e2923c0b1016618ea920c46d24592f669208bd8a48b0be40195243857608fa899d133119213b4558513389d6139c4664ab9a2662ae2920c24d048e2f2a91fc6a308e20be4339523d8a5e358c0198115092925fe1a4897ea3db299c1a48a10953b2a741a788b2997319c41934a9d953a2a3c2738a9297cf32e40a48be6a26344c48f64bd99a3e341c5ec523b85f639f2033c05900cd48e6027811ea09f024c82752378d2e48ca91ac0f701f219ca919c2f9064d48c60d88560a45f06bc1bf4f518a623d42916c5250a2948ae07e84d2918b11d428b48b5918a22d2914c52b0d79369e3058da6a44f0aac17452259572235c26f8ac2a4472ad427588d2a4430d54453521f89a63c6c26651a3869e468a90ec253243933f613a8cfc8dbb18fc36e521d87ee17da90dc0b1015e0e0290cc3a507e1485e2c385f2a42b182c7ad8dbaa427006c08f8f3aa2a71f048a952118a6621b2907c7870f2548364e8835514253dfe2958f7f0d95482e297849495c313845704e4981d63922904cdab0731435e34f86730b2b165486b50a5878612624d9c58713651aae33e86aa9eeb42942cf48158d8e3dd440a49d389c2139c4e942738c1609ca903ca1f08a948163b786f4a14b1f148524d6f9ade1ab285cc297217135c63418d709adf35bc5df51b78c5636ac8db80c6954f0eec5535055a0aa1fa2901c0a90f6214fa139c20b177e1f0c139496f89ea3e4a361c60b0d86386c5df496392c60d544b7496392c626a2900c4db22e947fe29891a887b714bc8d942738b0e190c136827307b617d28fec149196917d62c385f49127082c44951fb8b121a3430491f9845616ea8fbcdb1089e44d21a8c351234627ea1a8c34f06a147d61d883f4a3e70eec8cc51f1831a063c8f7c047023d47b655784e3119147ae55e84df119947a60598560a3cf181c2999184a3cb03fc0a051e38592190a8f0c3b9212543f622982c921f9477e30591b4a3bb114c55b51db8c161a2436151d9888e101a4f5c68313d5475e30386ca8ee31b543b883bea3ab06340c880df0131474e22991d18c1619028e7c01f00620f4a7edc6770b1e3f6a899c8d709d22b22362c6890d8922ce50388b314052ba6223856095cb473c89991c311ca2ba457251cf95622b2426e8abca39b04fc19251cb89da229a8e4c4531401471e2238449230947162818492a38713b427088caa38302ac05a81e71c9946fe46684e515793cee03b8f3a9fdf01cc7f751bd818a02cc17451bb85560982828c67720a146e61d38406a36f075c1cb51b59eb638ba8d9c46509ea124a8d8c44d07d946be6c48216a35b17fc6ba515b88ca456a8d5c047012946a62fd8ee6a2b713d48ad51a78d4246962cb8672a34319b433491a097c334b41258be0a3470d544e251a1847217624b7c20b12dd467e34f8672a33b1484233919b80a2013424c50bb8bf242ea7bcc5fd1ef1401e803886ea33321bc23ec47d0f8d465e11e85d8a13301441eb4d7185e642624eec3bb1f3926ce1058d70914326cc4ee81291141465606f8094a327042c45a491193420d644885191827a135a4b1c20d12c5463e29a86c2a31b1f2c3fd518b8b0a19fc6b851898d420caa8c3c0e305ca03040ef4885821a221248bc34f122d0d461a8899ea30b1a4436551838cfe1aa28c0c6070c9d377e1d98dde95e313742738af0a17700c401090baa2ff0d54481517d8cd2) (ReplayFast.packedGroup 6 0x44a472c0d708b639c472f41138cee19d433c833d03be2d4c58f816d209e035c0ab811307b22d3245dc6b90cca198c45d81e702ca078a270c4e108f122ee33b91090cea23948b084e18cea19e448f88bb09b6138451148bb923e19d451788ba923f19dc33a891f1176137457c820d1321247e33b86750cf2136c270898a91cb19dc23c891f163a2c8c58d856b11c928be26e8a2ea6bf287c22b535da06640bc1484afd85be19d457e4f5f806200847af535b8cf204740ef833d166a054c58f4fed85463fb29acc77d20fe464e00983e0929b22244a6810d1231223e447919312414d5e080816a843f0f5c018821e90770d1c1a4883aa6ab114c2b853538bfe14b41e4842a9e1b01d403c8f0ca4271494013881f242533ee138826f18b933263018d74989b33ec6264c29985233240b98c50a6a308741454c2b82e630aa5b7cb6f26a22dac1358b70a6a309bc1388bbaa50f147c28d51a582e2072a5e8c48f07ad2dbe5b78bb904ea2f428abc46d0a3944fe7d384289f3700c401782fa9d8b17f47734df78d324692200c4010a921452596c6011f352cae30083cf227d2bfe14880e1012d2bb62aa8ec4944f19e4451c8a3116f22dc0878880943321e44194a1781d2069c09749f782da3d724c7cb2d16562ca406b8d20931b497c327491f8cea19e448f8a16846707b4124823293172bb4106898c923f27dc51348e59bee263a45dc6770cf22b9c4c5820d143111e623c88e509d613b40ab81550cea19e457f833d123e22ec558491f88f223942758679123e0424501491f8cf224fa472c15702aa19d433c88e522ae2ae2472c91f11c9455e33a88bb15fb0cf457f48bb83b62bf223cc4790cea235a23cc8a70cf211e41a488ba88f34a1c23c847b26a6455c9a853538cee233a9a8c4d90cf244cc9a888d8a2af19f417e91569d2b3a5495e53518d723cda9a7c1db0af5376e6ed859c923f19d4275810d0216247a7aec0d1257a10347ae534d81ae4aaa9a5c1f525994d267be8e5c92a7157479848e58cea19e451188e50212254a6e7c0dd1b9d4d1e350832ea3f31a348fc53458356381a9a1c08905253ce633c8f38a68312d46c3432b8cf20c9c19581b924aa21d409f533f9f3a3e2299ec31b02793bb600f8eec917b180414948a991520d2445e533b8a5a0f242495297889e4a5a99cc69b0abe1b3a712c22b1c4907362b481cca66f014c06a829701514cd625986fca5fb4bf41268e6296d319e45b45065873e0fec83283bea667013c6cd53319a7e149c279932f809e124a996c64b21ed4cae07a80f90a2d4ca62978498a64f1ae40c64c2782ea05bc6134cb98cd232e288dc44122354c960658068a64718c431a844f0d9d4c8615b8266a63f4a54367531d97fa313e627817118a5331e663864493634c744f4820913614c76106820b133521a62f78868a5fb00ec97e507b8076397a65bd07b02b2053465b531b9eda046295bd31b02b24ada98dcbc7029e2e6a98cc243047e0c5c6e25317805a046298ac02b07a94c4e01b8080a62303c4097530f9b123d92986c0f102bd4c2e1018260a6131e6c22a53078332053442b5305809e0462731ce6305994c0e35285eca603170c33952ff8b6242fa97ec24d00c94bee39781cea5f30e8421c83e2a5ef00dc72f52f3803a4bca4e0c34913814bd60dd81429b9f0a746e78f90a5e700bc1ea523b806200bc91d4e198332386409652f180e20a5c1358dd0a5df07b411847778eee1bfa778c0db1de14bb60fd82b304794bae0d6818ca4f703ec93d52e9888a0eb41fa52e7801e00546cb52e588ca1342971c3a723b14b862fe828ca5bf147c2a58516a5bb03cc0a052db8576090a96cc1b902854b5e3cf847ea5ab148487952d38862115a10fc051043d20562708814a5a319b428b851b076a4762967c5251dcd4ab6338866b09a146d63059153177d0df61be92ad23694abe3059007242e102c32052ad86b64ab229dc53b015149f623884d28fb7161c3e287db255e167a8aac60b24fa0e5c16091b48be745542f952cd80a230ca965c55524810bf63e0879f0b460bf424052c9835605aa74dc0dd1d3539e60298e78a58f4b1c33186b90a2d4b1e32482b70892099c0188db59b6a101a410c07900ea0a2c41052c58b9e35da961c03901d605bc069928982be4a2472f51f5a2060fd48fa8031062e0902960c1a7094249c295fc43f1e154af621c83a107c14aee075819702bd159e2b3819d1d7d044e01c81129dcb069c77250db8a42436a95cc36f06714ade0a68c9e8dc3035403444ad8d0e1b84363446381d2118c2564e2585ea0c1242bc0d30392389472f483d90ae20f295ac4e71c594ace236855509ad209e3718826998f331c35452b180be017469484ab1a613f967f28068a55f17d4103825305194ab61608392a0eb080c1334fd38baa490a6b5c43320e91ade35b8d6a9f230a747e9436b83420daa0a3c14725593d460498f5093db17fc7c8434f869e27b2853c0cf214d49d628f9274918b14944624fa98a423ea2865c0f32239425e02a90ca9ccb015c7324e0d85523832684c0731a11380e02a8e0286cf066c1b3507f80aa425a213c24920fd109621386bb08494ab60cc9270a55700f472f52a98e761bbc03280050461311e0a690751b1e1f9c0098003188d2dfe0378b7ea54f0b7416b80c6a527147c94952a5809e)) (q (ReplayFast.packedGroup 6 0x1f86154843707da0fbc24e84c9097a16d46088c0f0d8206a43118cf50f621f82584c3491c7116fe2e285be960f1804849484d8112064a2fdc5fb10992c167be864e957344cc55c4b0389d613b45734afd897612c43394acb8982131c6e24a2399e22ed40a88c92934305440ab8159187526460698e2293170d244db4987930e09c41358c1a930f30541378c9a91cf223c47349038d46134244ec89d130e240c08688fe930f042408589a0913b227443e810f1135253e2928c80923f400464248bb9176321c2078c0c917710442058c0a8d7300f4330c0d71d9e263a270c14d02650b662268fd30baa00c41fa411382262bf20b2c43321cd044e33a82df067a253c13c807502ca044c33a867905c20b6416f891f131622ec5a38661164e1ae40f181e709c205b40be81af16aa2cc45a584ff068a127472b46b98c7a26442b1814900761ae45a980d7130e15e447290110866017c5a749918ac6052401d863d085e23945a94661968e01d4029805b1ae606b4217905f03be04fc0b6817d26922d4c598837f01ae03ac330498780a6158c2ba8b57086a26443748791130e102422c499196ae069c07480710e221ef493890b505420a7c15192b1169e2d2c5ac844d2029262e0c1887a923f262c35c85810cf2044c4a791ef05be2cd445d81651316158c35c82e116a615f472a8b270332054c069863d20f61bbc379872f0f36072c22e816d0812247a4c5c94f02ca044c33a867905be47bc45d84e10a0a2d524c3c6770cf24aac1e88b4c923f1ae4331863d1ece025c5a6802116a6247c4c78b50929f0b7c565894f05c20b7c13487f302da19d433c833d023a262c45d494f929e035c2fe8165007619d433c82e105be09a419e8acb1322020437c8e110dda01a41248b3f0c964d742e78b590b6a2d3c21b898707ca127427292a0932319d419e867902da4d6c08e88bb02ea052459a81ad164d262e0ba8173166a44f4598416593220b7c565894f1322288c13b8f5f0cee41140b2811305c20b6416f82690c7a2c1458184110cea262a581c0d70cea19e481f87e30dfe0cf47fc8b02960b035c33b86750cf201441ec8409207e1f8c37f833d24722c0e45d879b0292115c593842f1ae52be6065903e959719d419e8b0c929f0b7c4a7498b867a2d324a7c675067a2d4a48fc40723b2030c0b5851690f7011c09044798816263c2f787930f0e0fea0b2c2d905be059406980cb1666253c582416590f6044c33b867905b20b7c1348165167a2d7459c894f04ee014448f8b151ebe422c81f416590f6044c33c82df04d226444c58165166e2c3c48f87f302da05d48788b2082cb19d416f84790cee014410e81f3004a19e413b8f5f07b2102408982df04d218f448f8acb21e240fc58080391cbe1bcc3cd845702ca02949618b02959719dc33c8f5f07b2102435c867505be09a40b6818f0fe62c2c58481650f2a1ce4586864b1d060cd458c8b11145f0c043fb41658c7a202422b8b17085e06dc0b24a27809e0482511c2df131521ee43d899185be0a0c4c5c67522c121ee16f887b007a044c35c86790c7a262c58a8b07123e397c379879b10122c5c4c78b130a222c0c0c78197258643c4580498f88164b4a4c5c11305be09a433a9161007a19e448f8e5f0fe61bac0b681750dee43c47a08b22923f19e40a98ff9117521ee33a8479867a2cd20b2c67705c217f47478e9100ea411a089c67505be0cf457e811301ae2d4a089c023004e11e4747842f022603cc59380f51662067c0378afd0cee442459d803b01ce00b435c867905c20b6416f826910f62cd40a68165023a063c13c8b4706fe0de4314830116b20a8c701487b885e19e431e811d1986079c0b68b0d0ac602045a98f1d0dfd11e657e867722122cec01d811301e62c9c0118027005a197c332867905b209a40618479029a047459a816d202a060c1948b4b161a08f40658081167e1be412483030e72439223cc11301e603d4598867722122cec57e802d0d72198c16c8165037a145a0b2cb270cbe19941948b4b047a2cfc12481ed1c79044e0118027005a1ae432f86650cea198c17082d905be0cf445d898b10f604145938113018e05940da8329169608f45138303167d044e332866310f604144c58afd05be19d419e867722122cec0898b5301ae039c017801d005a19e416c83d708f121ee4c5867505be0cf433b9109167622ec07d887b035a247a43dcb310cee19e459a932702de221c43f820d10f5247e01180271d1e10bc16f8675067a2cc457e811316aa2d4c06b805301ce1ae432f82e105b2247c0f3498b95fa0b7c33a833d1176044c5aa8b5301ae014c0738023004e1ae432f82e105b205240a98b27166a03ec6b981ad166210bc82f891f83be15d40b68f7f032209e45a3837f0cc337ac5a54479885e19dc33a864b0bd211e433086e920f5198633a86770bd216d421787110ede1e1448f898b0cc211142e78b431fe22d02330c5b50cc2197c31e9197060204b405181a7034a188c35589878cee19d45658987041a28424c5c5b516c22d1469085cf16c5247e6f9871104923d1c119906d1bfe0c045ad8fc9169111e62da8b2f1652263c95585cf0dd22c946f9824920d9044e16f8113093a11e445dc675067a2c7a089cafd05c20b6416f85fd09b2039c017801d0046009c35c88bb0b0215e480881b1088e) (ReplayFast.packedGroup 6 0x2fdc0378e151c2206ec812849d0a064374280513d897a3da41f685030a020ebc845c52709311da68738053035a06ac0d881af17ea2fdc6088c050ed2300c5fe908b227a035c606513d85521b04037819501861c2c3fc876d093a12ac3118c090b6a0fca873c4431c1a30440dd90029c1b1104221843d181230449a08c0a931338346004769829a2fe40d78c05036230443608c030c0e01543b486d100c62622851c4ab07c91da60d78c05055206c460886c1088606ac5fb806f032a0304054870b0ed21db484586230b6a090c819830106d62ffa845c0c10c7a35f460090478c7e303281dc30125da2ffc1518071018208f40f98bfb04862d9440684410b9e3022494cb6501a630140ca80c100a624a4180911125da090c5fd8bff0b9e17246048c1308823dfe5a486ed20f524a65b280d3180a030c0608b011efe2fec1268c01180640fc60982a9207630242e7823f206647d45ff849d159601c46088443125140fe06180c10c96172431a503b832a0aa4220903b095630440db8bf70e1e01bc701503ba0fe24a40388fdf801e2ffc1f385b520653dfe5b280d3018207cc8309029181216d42e48c13088234847f18c069c4f389c5fb4f5fa5da01c45ff4f5984ee0ba2767c0f100de065406087049bef0c0411e412b83f62ffc03881f317f62fd476784ab182207ac2da8b011bee302c0958c0c9bef08e40fe82b9037a14346fb838282570e8402c803b1cfe1b7c3bd812b002d30562e481fb17fe07cc5fd849d006200a40128eaf181212ac2518c11181e113c6c286c9182a3c7681380e49d9f07ec5ff81f317f612740188029004a0a8c6098e8b1b0a30442558c090baa3abe22683f49d170a8c60982971802172460a414583720512743d2ed17fd3a162238c109caf143c5fb4e3d847a00b40a04e23855a40bc1218b4517f538060718d729b6b10c41cf83fa9af716d460682b317fe01c41568c010576304c02a829501ba10dc31f870b0e061db438f861f0c4617bc3608c0b182214445fb870f19030d140b147e1982618fc21b80dd0b6a0a54062849d0fc22fd402a81a500222ff41598bff20561ecc30f86230bde1b046058c81182100460d28055060604d470a8e210e72004411b41358016003409a4cf18572324e58e8bfc8fc30fa43f04c8187d21cec609849d09922fd48ec85b50a222fdc6408c0100e20a542048c931819320614a82ad055e2ff460281f106063202649c19f00aa1f72640c2370e2e40ea3eec63f22911cee5888c12817b2fd40d38c11033e2fdc2da849d03e2303c39d8c05055e300415e8c130d3e031405e80b71602134c1f48511181617bc3ee8bfb1b1200cc08088108e770a540d28303046e1cec6c7901b16c9257e2da829500a22d945fd900301ae41ec3748df312be2ffc1598bfd04924bba4afcbfb0b6a094c6408bfd055a3004145826b049a257a643cbf5063f0c7c6024c8581fa494a640c1ef053e09241184c3b981a10c42198435086e302c6048c1118260eb426491b0982b2d940718bf9181a03240588c1517fa30ec60d823e987703245b28c0d01c62fe460a8bfd016232046048c3b047d32060718bf916ca05340cc807100a6303406480b3015e311c255907b093a304437486f30dda1ef43cd8b49054630146098ee30d9218f47438560987700c405983ee98372c042188433086a302c6048c1115964ba260ac071029a066414f82491e5a20348488301086a10dc6018c051822304c3d2c3890f492ed60a68b63827a2fd25b0c29704d63a2c97e4b5d893a12ac5984b5b834e068c0ce8bf517ee3d645fc4b59965217246b04b57899230425aac4351af52d4e6018df917f52d462da864b0c712d3e0b6816a969b066c14d87bc969705ac5fb4b4980e20a8470a4b478b8e4ba25a2c2491687300c18a8bfc968339f47ef4b3d98060c545fa4b3b837604fa59ccc01049a037414e863f20660b3c1358bfe84db09b422d4b379ffa2d941268b3580761f7a599c38918052cc60a28bf4965f35f46014b27835e434a4cac38f18051f7e06b80688f0b09ac12382ce8e9b2c6c5fe81f301ba1e143c887df1c221ecc220805908b609b42da903320522ffc15c902b180a06945fa824107670c54601426d88821f9473f83e504da302c29b84171821096615182590e9a187a1bfc2ab05da0b9413b8b2717fa2fec86a866d0cd20ecc0618449088a111c6098c090bb2304479885b906fe3014360899504922d921d9c3b3160236d2594c31118052c9e15582ed2066177c19e8c02964b01c48514b2386022c865ff8b1f9f922fda58ecc0d16372c5c5b24b198b721104708873907c600548354b1781ba0a9c125911a8fbb091c13587dc962b10cc6064b1381ba3032588c43718192c3e14c80571b2e38740f581f104d2097c5ff48358002003441a478d97ea400c74245f796021af220bc1950866105c1f18e110f2a3a6c20491d90a2200bc5fb81a1033e30145fa831f0279105e580839b073a47646038523082d104e5858c0284db0e74603800f07360a7431f80dd0866016438587091cf61db43a5840904da187c2da85b917fa3abc5fd8fd5074740cc5ff426d87420e741d18015001e0374219805908261e343ea85f704da38041a390b8961b1b241c14b0b832a2c2c5fc8eb701f6050c5fb81a1180a0e2c62580b106f12c2e0cb8f4917ed)))) (q (q (q (ReplayFast.packedGroup 6 0x50a3b4c05904521c2c3c180bb0b6a1b6c85183e517ea127409f814305f203fc5a28fdb22122fea387c2ad05d20bb4223845d181639fc3bd87870e1e0ffc5ff470f84ee07ec13d92908e030a8c934445d8b6a11745fe82ad22160bb4174935d0c0217941988c0288bb16d42dc8c13089e0ac431a4137a0fe0f8205dcc0d026e10c4605843518223acc60480bb2682303a05dc0bb17fa303409b8435182206f460281bb17ea0c0c0d88bf9036e1c3c7598c090862302c114856b029e3d1c70c871b0e021e6c31e845d081245ca09bc13716c91c0605780c1070a0e1c1768c00845b12741f64137845a2fe4606822901762ff409b806f0002002c5fb81b3036a2fd4602814d21f63d1a09bc22d17f230341148eb3181202ec5fe80c30ed2304c2e38d77180e04dc152829f053230145ff8c01037a306c9968c11255622ec2b48efe826f030c7598c090ed2304c2e38d77180e3034114813701762ff402b81951c2a1c04376824b2556300460190dd0c96383a3b4cc0d045204dc7598c0901762ff402b819501861da41538e150e021bb412492ab1cbe2fec603803500060e942d883ed1d060f5424e908f0efa174e25e8bf4845b3034114813701762ff40ca81ad035606bc5b28bf517ee1c3c602806f054a0c0c3808e030496300c3b48c011ca2304a114c0d716c904de5b285b51d66302460680bb17fa015c0ca80c3026e0fbc7d3839b074a302c6038073200200f42e98e151cf61dd431e83bf1806166c85f413781762ff4152822d0452301460d8de1026d174e86e80bb17fa015c0ca803d2556174c374822b0e221ef4037800b17ee04b40d98bf4a063397c00383e29d6702ec5fe8eb317ea06e460282a5032a06cc5fb806f181a06b45fc80db0376304402b8b6516aa18f42198e151c2240c487385b9207e304a873c6d707c609241ce8bfb18064bfc603503f981a3acc5fa81ad17f2036c0d98bf700de065405d8bfd00ae06e460282a5037630445aa863d018603042da8639226a17aa818cc0d1d662fd40d68bf9037630442b4857f119a303c75990e717e93ace606843301762ff40ca8eb317f2036c81884ab182206f40db8c0517ee1c3c152830300de380c81dc14d16c940c66068eb317f210cc06d8ecf988e2d92759cc0d086602ec5fe81ab036206bc5b28bf71822301406b84ab0ff138f6704872d1de20d4c0e74e279826302c1d68ed8983706bc0dc8bf9029a2fd244ac29f2061174e86e80bb17fa015c0ca8dfb00de2fdc0d981b50f1a301219acfa7181504de0d781b9036a2fe47138bf481772d9444a80c1160202ec3b490dd1826300c18a82431c7a174c99a40bb817622540d68bf901a6014c0dd8c110372301419a819500ca1bb409b92ed17fe2d24494c435181904de1d988948177225406080bb016a2c0401d803d17f6301c0f9823f047a1a8418e81371681225619a8bf51836304c5b289290ed240ec44a4e0d9652301260ac5cf047d24a660d8c1317ea0cd40ca8b650ed222540698c15181e24a480d8de19b1e1bbc0354c1ba27a306c5b28bf5029a30546f08c0e983707cc0fd8bff066a2fe40d581af17ee30141a2903f13132ffc5fd8c01051609ac4ae489597f206bc60281b1182206ac5fb80c1112a08fc11e913d0b6a0c046098df508860aa438c8ecf0ed61ecc06a8988912b2fe40d78c0503562fdc19a81fb112a2ffa60acb65066a034c0a68c1b182644f40f981fb17f62ffc01d80650dd21bc43888755182a3acc6024c15832a06d460a870f025d306e5b2814d01a60cd40ca8e0d2076306c00080030076380c5fd829d054640c66008fd39c8a2ffa60dc14d066a40ec069819518360194005903098371da40298335032a034c81d8e6b1bf62fdc15481b5180924a65b2849d066a030460790dd0942128c6088c09036e06c416c8bf717f2304c0699061207639ac01d8bfa866b0cd45b2892917ea03043b48c131806452418a911092530304494830116ca0cd43b4814d18262fe48a481ab036207cc814870f18223f4c2da8c091dca12ac21f871b0f060f92494c0c1047a07cc19a8b650ed245246094335832a03045b28335205208fc819824317f645245ff8301168a304c03882a317ea300c1888929181a2fe460d80d703561c3c701433596ca014c0ca80af018216d42e485cf0b9a304c6048441066a2fd40dc81b3037606b46028bf718222fe415486c100de034c69087030e12301c3a487b30c4618f48b0823d25da07ac5ff825704d20b241748c00a2c302ec05a8b0104722d1418e813716822fea19ac5c91826173c6048441066a458460881bd0362465a19acb65015e030411e81f317f609346008c0323ea0bb42ef8334a3eb2d94601824d18020e3c1c4919792522fe28b0cc09095616d40ca830102661c6c3c190a2a27b03047394de196ca06540f98bfb0076452489e8c05035e06e40da81bd17f22fd43878c1101a612840328de1025d44f65b281f3229207ec5ff913d17f206ac44a8bf6a27b07ec5ff8b6503e645245fd803b01a6019437887551d673acc89e514997f6093489ed03f1801439e0d68bf902b22d923b4c76921bb303c8018159035a2fe23b4d0dd0ed22fe286ec0c1160205345fa8c0321ba2ff418a82431c7a08f42e684b31b89437606190e7029a2fd460186b3227a3024069819500a606e460282a90366) (ReplayFast.packedGroup 6 0x23f41148725182212d45b287370262400c60087191b1e0d046ec86ef17fa397c00282368e6f00bc1f68725182212d402b88fd02621c646c790031bb21bbc2ea871717f91c96114802f07de16d41f68471093a015c5fa88fd01ce2c040d384351c4201bc09a8bf717fa04042e845d596264aac9628c06868300b42ea82ad068118ce31980688e2f092c3708633800a08ba098c05717ea039c24e84b5200604c22eac05717ea039c01785d5055a0abc1558bfd180a2ffc1f683ef093a16d469a85d78e2e36fa2eac05717ea23f4073802f0046009c05d8b01018e03240718b6517f205340cc8e0300de2fdc081c101020620421a0cb111826175411f4163855a00b46fb40638602090202bc8fd01ce00bc07d8bf700de0d042eb806318260ac415e82b7057630046028bff17fa2c4c1a280570c66058c604913d18223abc6059121087637b20b1c34100c6304c15d8bfd0e6e0adc5ff82b118023c5c6e983010176050c1a0806318260aec5fe82b717fe07c447e801d0562300478b805701f62fdc15e8c05068a2c4c07e85d700de03fc073802d160226240b187250e461d2c0548257087e09a4608821b09963be239bc34100c6304c07d8bf7057a301415b8bff068a175c0738b190e6d18ce0318c1301fe03f458085be80c7175c1a080fb17ee01bc07f80fd11fa2c043198c01055a39cc03188bf1b16302245fcbfd00ae110487d870280c739cc39b83410c6630041568bfd00ae03ec5fb82af180a0aac5ff834503e2175c03788fd1b3e1c0c7568c090b7241ac5b28063117d3ab61a080c51d5939ce07d8bf7068218cc60082af180a0aac5ff83450bae039c58cc71f02c518ce3198bfd180603f407f802d062a437412046339e2e2c4c3198c110886175c02b80fb17ee01bc47e8e151c221c246ec80bb163230242dc906b1b1a005418083e7093a050a58cc341018a03fc07e802f16022042319cb111626175c02b80fb17ee01bc47e8e15068203140178633163230222ebc341018a02c407d8bf701fe03f40178023004e068c0cb81a118222fe46028d85202a0ae46098b6518022ff42eb8c09162e30322ebcb010992362c1fa434181f62fdc017834124a630242eb81a3182218ce26483ec8baf009c01180bb0682031c9348bf91ffa46846098e01180218fc21b8633019239cc60285d717fa03ec5fb806f1e0e2c3a934d1a118262c4407d8bf7032e3c1c3198027004602ec1a080c70192175c5fe88fd005a49a2783d25318120d040178f06a4a746846098633004e008c05d8341018e175c5fe88fd24a549a659290e6a4a703248fad11b16c946868d083411ce6301407f80fd160216fc92f51a18c66009c01180bb0682031c0648e73180a175c5fe805701f62fdc03780ff11fa00bc01686c91822068c8b08c0b0876407c384874f1bb2099c5ff8b251ba616d4180863506f218f41c28dab05a63002891cc011e2f092c5b24341868218ce2eb8bfd1ce630145b2824b18063c5c600434181f603fc1a08c090896111428e4341981a175c5fe90fb0c662ffc217805701f62fdc03788fd01ce448c609844f1822068c054872306824482891c1f1085e03ec5fb88fd20d616e439f8b250f06068c8918c110742465e2238c0a96170c4c58551238fca2d92739ce7301fe03f458085bf005e39cc87d80fb17ee01bc47e81a10bae2ff402b91230e121d2c073802d04ce2ffc0f88deb06b2095a8b0c4070a46145a891d161182210fc21d8c0918163abe8918eaea2c344f48a4cb15181144f62648eae9ce739cc87dc2291819439e1338bfe9b3f03f407d8443088210f46088c091816367c9744e73982603ec5fb81a10bae2ff402b806f11fa039c016826717fe0d1458880a90e46058a2ebc3b31ce517462e885d70ce5437658080bb02861a7c980507f805a08fa739c02d047923f647e8295005a08f447e8e7318260aa47064e7391fa0a540168e7291fb2ff414f8bff052a18ce01682668a8b0a5421a853301760c4c0a1849d097a30243198c0b257a1dfc3d885450d7e0e0a319cdd7005e02ec189814311fa0a5483f8c01071218cc891833ba30a0cea83fc29d2246304a7a3c1a916160c4c6024afd817604fa0ffc13f17e907f67a38b01159630440fe81ff15fa303c0fd803107de304c5ff8445181617bc81fc5651e8a2b1a7a3c03107e13bfe0ce8b549d6717bc5ff4e7b85ee46848d34e5185623df406382ed089e214a1d1c1a50dda01541148b4917fe1ba43bc800b00261ef41528bfd16ca40cc2da85d50fca302216cc1a500aa08a40a68e191c461ba437687790e221384096849d0016004c7078c1305b2302421987e5169216d41d14e238452397a70cc1a500aa08a40008007000600ec0968bfb0e36382481787830b6a1f9460485d51826383e21b82a91c29306e60281a9033630445fc80e31835378602b8bff00e2301437486ed0f7a40746088c03183730140d28bf503422fdc07d819b17f202ec1c7813f0a8e079a370c24b0dc128be1148c0b117610c422a476981a6056472f46db8db606a40ce8c0517f22ccc15780bb1602434a36dc22908820164151807101521ef43858d8f0dd21e0c3b486db0b722ff4817910b17f60c0401d80691c462fd425591931dc91b6e03882a308821da402c82290e123764385878301761b6c85183e517ea12747118bfd145e)) (q (ReplayFast.packedGroup 6 0x128c607849d026a304401180270bae08dc6098337089e0e043648d8502622d4407240178206302402b8bf507ce2ff402a88fd01ce0c0c2eb83371c2a1c0c70186ed0e7204c41ef801700c318cc5b2401787ce2ff402b8bf500aa039c112801700c22d92098c05717ea23f402a8e150e7238441f38bfd020604c4604423787ce2ff40818c0900ae2fd402a88fd0b720d9c11b45d7826a30440318bf702c6175c60083e717fa015c5fa805511fa385439c870518260adc5ff8f171ba51c160818b1d1811175e1f38bfd0206302402b8bf500aa23f415882ab18262ffc2dc80711baa36fa1f3c13518220f9c1598bff0576304c03888fd055a3004589805717ea015415c8c05034a1c2c3c5806317ee040c604851107fe302a1f3c3e70206302402b8bf501ce00b483f85b507ca1dfc6c7823d060234d470643e7981a04d4608806317ee040c604805717ea23f401683e7024e2d942888c0b06521b7a1f3cb6500ae2fd487d88fd01ce00b41b38705034a301401682328703113c364902686cf04d4608806317ee058e0398234826b00b409a8bfd02c60ae46fb813517fa015c5fa81a70206302425588fd01ce43ec710833b80e208b2194c5b5047d058e60281031812039c02b8bf502c63b9438d87831c1204d45fe81a70956015447e90fb1c422d247ef4163826a2ff4180805717ea069c01682411af608f209ac05717ea04d41818163180904d60818c090652304c2dc805717ea069c25588fd01ce43ec09a8e2082c7058c600810318120ca460985b906ce14cc05d830118060e2419d838086cf040c604805717ea039c15582af17fe301418185d71dc90ca60b18c0100ae2fd40d38103181212ac47e80e701760ac487d83371c420ca4180830317f2402c6024337805a01c48734329a1f6015c5fa81a70206302425588fd01ce40ec3be416396ca2c4c02b8bf5034e040c60484ab11fa00b412581630b72304c194807126422ffa194c05717ea23f40d38c030206302425580e70efa38840a6900306020c0c5fc8c0507160cda0b1cf7325ce0f9a031c16306ce304c0318bfd00ae2fd40cf806f0206302447e80e70046009c05d82b121f60ca406380e316ca2fe4606814d0866300c92c8e0318220c0418187a518090ca61b38c1300ae2fd40cf806f0206302402a88fd085e1124227870b181630443c183a109560f820b1cc011626015c5fa819f11fa01bc02a83290e161ed40318bfd02c6300c1818c0506021c641b38c1301762c3460883830206302402b8bf50956067c05d86bf0a860de41c58bf90ad23032194c05717ea018c5fe8163060630141808c010e320d9c6098103181202ec21f8b0d1821058e0818c09162a30040b18c0516260d9c609805717ea067c0378103181223f40738023004e388424e84ab09463044607844f1b0a1b2478e41638e322c4c016832902c6439a38ccb1306ce304c0318bfd00ae2fd40818c09057a0adc6028bff06062c540b1436780c62ff40818c090e6e0d9c0318bfd00ae2fd41578c05060643ec38c4367a1f6040c604806317fa0d9c39bcb1d18010d9e02b8bf500c62ff438c8c03060630141b380bb1e311c9673f8c0a8e33040c604844100ae2fd40cf88fd00de015438587830e1237640318bfd0b7204c21b3c103181211040318bfd0b72015c5fa819f00de015447e830121f608de384870b1bb21e0c098c237002a0f8a031c02d0262018c58990cf1801018e0988329005a0d9c15982b9055a2ffc6028c0100c6058a1b3c13120fd0ca60819148826300b409882b904672ca411e4131a1f630142e185c90262040c6048c130882015c0ad8a9717ea067c03788fd01ce00bc00e8023004e00b45808e21093a128c6078233180238c417c91c30652358c7524233980a17246098131020630242208163045b22bc5ff41638206302402b8bf500de067c07388fd1c42128c60784ab18220154384876b0e061c7c78783451d8605b41b383851d522fe2098c1031812304c220805717ea067c037805511fa039c180816318022c4c976870317fe1c7c640410380ae2fd40178b010262069c0cf8c1117ee112c081413180ae2fd4098872517fa300c1818c0516ca1c6411985b5060223f405d8737045a1cee78c8c00845b015c5fa813118060c0c6028b65046616d447e80e7005e2c4c125873b089a22fc1c58bf9029a4aa46c7822c917f08cc47e87190b6a2d9402b8bf502620c0c6028737060202ec1bc473b91fa2c4c38c82330b6a2d941258b2517fe015c5fa81310606301418088bf161e1cec0378385163d22fe8238c128e772c4c58782d3001a42743a94737855e0ad46008bff1626092c59247258b9e08ca38cc2330b8e1cea116c22d025d08ce017823307dd11ae31e863f1dc6304a1a0c03d0cc208d62888c0a846704c4180805717ea23f4073802f005a0314059842f089611141228c11181630345fe81a700e608a41818c05180608cc3be83f118962d940a68bf8846700bc24e83f08263015c5fa88fd01ce00bc098842f089611146088c0b181a069c03982291c4212741f881310896304402b8bf5085e069c606822901ce23f42228c0b00e638842508c0f093a380c02a87091bb216d45b2814d18062fe42e786b317fa140c2808dbf046a08cc2bb846b17fe092c5fd849921c63002098cc0d005e0fbc2da83ed00ae) (ReplayFast.packedGroup 6 0x9dc5ff86db03e21172254c2d9085e01745b285d317fa26545fc80d3181a12a4609844f08921c3c6088c0b1c2201cc80e876b96663012254cb65054e1c941248bfb180609dc1c48bff18361b6c36f84a88e4b2d94114911a8e1f2d9422487251819174e16c82df0d764d742e48c130ba630322fbd2ed0fde0a422e9c0c516ca1c3c60886db17fe4bb459784798efe2fe216cc05d018a3c541748c1316ca3034114863d24f210bc02980170176174c5fe847917f6300c1c7838917f2301416c819b25da2ed47bf8bfe8ba72d9421782a718060e3c1c48bf9180a066c36f8c0b088e304440486c10f321ecc31144799cda40ba12bc0c5160242b421780c516ca014c00b80bb04d217dc32690d504f60a145ff8bfb00e207bc6018d7d07122fe40c98c0501a6066c15087090e96095c5a5445d84b230442f7919685b71fd4602405d981a0b6c38a8c1300ba2ff42dc8c090b6a3e9c605843d00e6017c1538b6500a6005c05d8b01045211741558e9121aa0b94176844b04ee18f46088bfb0d7a09240f6803b08f2303c2e98e151bf61ce411790d3060218c65da8bf88ba706745fc857720bd11e62b28f1f0fbd117611482db0e2a304c02e8bfd0b7230242da8fa7181610f403982a716ca2ffc0f885ef06d2301c1d28d7707e2497493c8c1104d21c0481f874b181e3a842e943698bde10f401e88bb073e419423c859b1ded0b6e02e8bfd0b6a0da431e864b05b60b7c6098c0d054e16e4604822901762c445b2805311fa3e9c2258c0b182201cc5998c050d8206a4385876d1fda49fc5ff436980ba2ff42da83691e2a0ba460980c5055e0aac2dc8bff181235dc60385eb07de3e9c6d8839b1816303421e822921d611e21b4c05d17fa0b5c2da85eb06d230242dc845d18262ccc89a863086d316d42f5805d17fa303405d8fa711fa112c1b4844d18250da66088c0b086201cc114838516ca014c30382a7230a2ccc60286c103521c243b58369045626644cb48fd80be031c01583ee80bb30342da903317fe02ec02e8c1305460ab465288fd18122d9421782290db630442238c0b074217bc5b2902f17f600ec156823f03d6442c0298b01130a2d145fa8c031bd2395c98c405d855a329405c910b00ba192c728863091fb0ab45b285d5181922fe6e2823e8feb0e345fc470596ae2fd2319c26b059d17c614e8e1489533a146054343886606640a784a30686003c9ac4343829e0d0a252c01715f90d0e0cc84a3026d04c62198ec880c330245fe829900b208a4217801701762c6c6098449089e302c6088073074204c438487bd1c2a37643748e1107c22d7418080608263005c05d81a717ea04c45b292bd0f021e0c6ec86f30e0a18ca18fcc130892302c2278c11074201cc0f58059045210bc00b80bb044607cc0fd8bfb17fe0a5c13588bf0e12385485c874b1c223f541f083e30be22d7425484a509561fd45fa8343063d22fe5ad81a70352321a2eac5d5089a07f60fe8c148bab1e3405d8ca4826702ec2258133055a1e3465241339f9a112c5808c01117e0fd424e84c915962fd480185d50dd21c44120823f06020ae409981a5180922fe114803107360e941d68c07181610c4819924317fe304c31f8478906b053459e478d8f1a442a3d2cf1b18211e360718bf9181a1dfe60182d986020c541888bf505b2301239dc03b01921da40348bf9049a038c600473789b2005c8018dd718051c6612582991626005c05d86ed0e7201ac38b90030e0b0c0409e4661874a2c4c22d863f1db2304a2ebc24b05322c4c02985b5106a1ef421b83e78b8e304a19acc07007a092c235866106690f7e5fa81a50f190d9e6078df92202301418a8bf52006128c0d29358866f04fc09e84b3097e493a11bd01717ed015e0cd8056846b0aec2e48ca484670e9476c41358c060ba2098c01701763c22081c2ad0465018e0ce901e80af0e1c0e74023861a300a00bc10318122c54606801706ce2fe200bc3df026208dc6098337026a304487d801707ce2ff40818c0900ae2fd402a88fd0046009c94b8b6518023bac03187810f0637643798717024a01aa031c103181204d4608801700c62fdc95e823487bf08dc60983e717fa04d46088023004e0d9c5fc929722450d9e87d80170206302402b8ecf17e908de87d80170206302402b8bf5181a08dc7678bf8846f0d9c09881351822008c11b8c01002e015c5fa83e717fa43ec47e8103181216e40088c05004e40441c680e316ca111c93c82ed204a0924605863d0f022fec3d982771d66187a1b3c10318120f9c5fe90fb11fa47d211bc10318120f9c6494131802e0f9c5fe81031812015c5fa88fd21f604c460985b9002230141578cf1180104c600b83e717fa015c5fa88fd01ce0af415b8c0517fe06941818e96802f43ec0818c0900ae2fd42518c0f093a0f9c5fe81351822018c5fb8023004e005c0cc81a517f230142ba838116ca304c0988c0d162e3004808838d20bd04c62ba80b1018a409c1b88169225d005e1f38bfd0206302400b8c0502620abc15e8c01163a304a098c36700ae2fd41f38bfd0262300c0948301002e301402a88fd01763854376823707be3c5c39d43df87ce2ff40318bf700ae2fd402a88fd005a2c946cb8bff03da097c7e48bfb1c8a09a41c28dd1180108de115822580d62d92098c017180a040c604805717ea))) (q (q (ReplayFast.packedGroup 6 0x4f41878c0282cb30344948c110032008c5fe829916262d9412581fd02ca0f7c602805b1812017c21b84311826302c03d8d8482cb059402d8c09222a12d46038c0d16ca00f4052805b181200640118bfd049610c43ef8c0b0dd2175c97441fd80b6302400b80bb027e13240b2c929182104961808017017604945b14061802e02ec24e812703fd016e60683dd0032008c5fe829916ca092c58980bb162e01842198c130dae16d40b28bff00f20adc063805b17ea07f440c821b80a61ef470a8e791dd61ba439c800500d604a411741fd834a086c602416580462ff45b2801904960a642198b130dae16d458b8c1307ba01840b28c05057a07f410d8bf51e4e01dc5fb81a318221b2492f421b9602067c0d38bf718223b8c323850b0d7907f60118bfd03e201c42198b6500320a641258b1300a6005c05d87bd1c2a3bac3748739093a01ac117812903fd05960118bfd03e201c42198b6500320a641258b1300a6005c05d81651c2a3bac39c849d08ba08ba0b2c43316ca00640118bfd0532092c00b80bb034a2fd40b2822f0e7e37cc37486e1000e04fc24e8f3482cb06941ff402380322c4c5b2805300460a5415d82b30572304c5ff8c0500e2303421b863f03fa30240b28bfb03e61d3410d85b50c46187c36085ef1822302c7f184171c26301a10dcb6500322c4c01182950576304c1598bff0572301460681fd181205945fd82c1086e01c460183670d6617a42f585f90c9d07f6606802305662ffc15d8c13018a00645898b65258a173c6038fa706d2302a0b2c07100a600ec126826b03de01a437486f10e8e1d547ea8e39004a0b341ae860d0f79008e0118c0c80bb0594601402380322d945808023181210cc02e85b50b9217342e18c13053a18fc0fe821b049a2fec601874d1bf2444418a8623180a0c345fa86c10ce6069460886df0a1a302a10dcb1316ca1f7c01a8007007a00ec3f28c0717f61e042d881f30eaa086c13482ce83fb18fc2198b6516261ba437987790f3609b202ec023181200641608b65017640a45fd803b049a1f7c3788755167208fc18f8ca4804b0a5c31940238b9e07f42e780bb089a329200ccb6518020064606802317fa0ab42e785d480473034600801900be02ec11a8023086e10c46098c0b056201ec063402384ae08d40118bff053e01c45b28c03181a08a4600801900be017402980bb1c2a1ce46df8301004a304c1588715103a031a012cc0100ba008c5ff829f181a08a45b2805304ae01c470a87391b7e0c0411a801900be005c05d8025181601ec06382af05b3301412cc30316c50096600805d00462ffc14f8c0d04522d94029825700e2385439c8dbf0e121d2c385876d03e200942f782af0c4a096c1b28c0484af08d40118bff03e2300c600801900be017405d80a518360abc1c480c70e2a0bb4172807b182618f41348c0b0bde096211ac02317fe07c414f8b65180630341148c010032017402980c5085e112c222844d1822302c609802502cb3d1c0d38bf4804b17bc038870b0e121db43a5861f0e0218f413482e880472d940118c0304922fec60682291802006402f805301763a4412b816508961114226863d071e0e246088c0b18262fe46028073054e066c5aa4023981a08a4600801900be017405d8c03004a3a44011842f089611142268bfb1822302c60981ed00e641b41538dd905b2365a012cc03181a08a4600801900be01745b2805301762ffc038829f1bfe1ce46ec8235004a031c217844b0e12304416ccf471d422fd2012cbff00f620ac0128c0a846b2ffc038822916ca014c15882af1826301460d8e0e804b171c60985ef1059008e6068c010032017c5b280bb1d22095c87184450c7a301c35c8c0a8033008c604805d16ca02ec6068229086600646058e7f1c221e540128bff00f23a447468bfd046a0b6431e864b08ae304c80082a70e4a438c1248bfa846b016c5fa8b65046a1b7c152876a846b06640d282da804b302402e8b65181a00646058e7f0f023764012823517fa0a7c6df837f0dbe0ffe180841317e908d6604805d16ca303400c8c0b1cfe1dec3c38023017608d41ff8c12804b00646058c09181a008c05d802517fa08d474688691825009602e8b651cfe1dec3a481f1053e1b7c38a8c031826306c38082af1cb100666048c0d08662d94114802300ba014c00b80bb00f63a345fe8019004a0b645ff82ed0e2a300c1578c13180a306c5a48e110e720f943fb849d08bb0c041818b3085b302ec84d8e90804b008c05d807b1d1a2ff4604805d05b2304c15880c7004a016c5fa90e706ff10cc5b2822900a6300c1c48c0518360c0c5a487391b7d0b662198b6504520174029801701760a9c392824917f6300c1c7838917f230140cd825717fe37845a48e110e720f8c3fb800706022ed472f425785563d6200cc023017601ec7468bfd181a30245b2864b18260a9c392824917f6095c16f80191b55095e3258c13181a193458086bd16ca0a9c392824917f605945ff86db0a1230420b2c2ab20ed008e604805d16ca2c04062842f04ae1aec16c84a90e2a0bb46098c0d0c7a11745fe90d126ba17dc2e685db02ca302c2238c110db62ffc1bf80230ce505965b28229017639fc708879508b6263c22b8563180e10241e8848b0a5e303c0f2816517f11176134842f16ca0a9c392824917f6) (ReplayFast.packedGroup 6 0x545fa81a5003203240588b6500a61ef470a86e91c22303402d805f1802301c11a824d17f641848148c090b6a04c202fc01517ea06945b28053003203243de86e9015a02ac00b8b0100b630040728c03061a0c5c02e8b3717f501760f98b4080b700645b280e308f10046180801517ea30140d2801901922d94029801121223cb41258bfb1802008e00587bd1c061ba40018e5e8017006400a8bf501922d94038800b17fe04b48718d8f180e1bbc9554011860200545fa8c05034a006406480b316ca05345fc8ffd01c6300412580110046301c7b48c09043600040068f2b0dc1008e01e82351cf21ba40068df3045d00465b28019002a2fd40a68bf92006088c60281a50192005c05d849d0d461fe4008832f17ee16d4338816b0a4a008c25a885080472d9400c80e31802092c00a8bf5019230247cb81630435005600c80c916ca014c00b80bb094a127400a80e317f2008c3bc8c3b00b62ed40ac88351806303c5fe8313097a3014604819b054a43fa02dc05d17fa016c61d8023003200540718bf901922d94029805f04922fec6018313180a066c15287bd00e23f4a02fc05f070a01745fe80231be6016c1808dd317fe07a400c801501c62fe460684a5093a03245b28e4517f63cb48728c3b01460a9c6028c1324a21b2435f8c1100cf15a42a1405f80ba2ff40118df300b60c046e98bff094a1a8c00c801501c62fe460680b116ca2c0444b82dd23764c2c0f584b3045e303c0518e0480bb0ecc02dc015094a00645b2805d17fa1e3434f805a80bb006400a80e317f2129402e8c09099230440ce8c0d086a12f4607856b16ca43b401180c900a6260c5238865044e1ef202ec0230ef2006400a80e317f23034252849d01922d9400b8433204a4af41f28c13181616d49968bff053e019c0ce87a480b7008c3bc8019002a129424e80b116ca2c043c685b50dfa13146048c3b07c9008e00c8015094a2d94580802317fa1e3434f805b181e12cc6e28e3100462d0a02dc4a500322d9400a802317fa1e3434f86e901c62fe406480ad0156005c58081590e764aac5fd8c070fde07cc18e8b4080471e9c3c886e9003200540718bf9181a129424e80c916ca008c1248bfb1806016c60781590ad61da495584ef006a301c23b90e30b622ffc741829f181210cc0338b0b1835016e00c801501c62fe460684a5019202cc00b80bb160212f425984bf09720cdc6048d89182210cc7f1856908aa301c204894b145d008e00c801501c62fe460684a5093a03245b2805b181e12f425c8c09182210cc0ce8023054a300c2a28c0480b705640354015894a005460484c9182212f46078b651802016c5fe801901921c643ca8c0d086a159422a845b0cc2400431f8e26802b129424e805d0dd21de4600805b17fa0a645b28019049637cc00b8c0d01ca10cc1f08015045e0c0475b405d802e02ec09e8b651802016c5fe824b094a127400c80c9015a02ac00b8b0106021a8c02e8c11098612e4607873b00d22fec01e81fd1b122d04603405d85322d941258019087e008c0ce8bf91ffa1f7c38b80071e6a1cfa011c01901922d9402980231819016e00b80bb076604f2011ceeb00021f7a00cc05b181207c400c844b00ba304200cc05b18122d9400c802317fa092c0f881ff17ea069460280bb033e2fdc03b805f034e30446c28c13181a18fc7f58bff017a0a6458981650dd21bc46f987551bfe0b3c3c285b504d22fec6b383f483ff02f42524165817a303402d8c0916ca00640118bfd049608d47b48c06817b016c604805f16ca00640118bfd04962c4c05d81ff180a3fac5ff81650b6a37fc6f986e9017a12f4607873700d502f65b2801900462ff41258c0d0176016c604805f03fe30147f58bff02ca16d46ff8df30dd208d460381f117ea067c0d38bf7182201dc26084b5018e257c05e416583fe30140f88c0d00b630245b2801900462ff40b28bf5034e30446bb833482cb30340b2805b1812008c5fe801916262d9425e84c9181e30442b28fa70e32302c3ca84550cc240020ffc1f100b630240d281a90e0907c6606816500b6302402f801900462ff414c8b6504962c4c00b80bb03e22ffc0ff8c07007a08d473c86e900e600346f98c0b045e11141808feb05b107fe02d8c09074a07c45ff8079181a016c604805f003202ec0ff83ef1fd6031c1f68c05056e1f820ffcc0d02ca016c6048b650032008c5fe824b162611342228c13181618fc039825707e216d40ff8b0f1809095e5b2805300322c4c0118bfd0532016c60484451816092c2258c11203e1d3c606844d182618fc169838503e22ffc05d849d04ae301412c86bf1f19096624e801900462ff414c8b1316ca014c0b2805b1812111460580730e161ed41258c0d089a304c31f8e1d04d2112c60880c503e22ffc5808cf5181e12c425d930a84af00640118bfd05322c4c5b2805302ca016c6048445181601cc38587b50496112c608901f0e9e30342268c130c7e0b4c1c286c11002150c5fc856320bd07c6606816500b6302400c802317fa0a645b2824b1626014c05d807103e22c948158e150b6a1d2c3d986ed046a301c1d28fa720c60fbc6058c13018a17bc31f8dcf04b618841c2835f1dae301211ac03d0fbd08a60cc8bf883ff059400c802317fa0a645b2824b1626005c05d8d8d060209620fec0170176)) (q (ReplayFast.packedGroup 6 0x92c66c41f38bfa17ea0f8c4530c8107b63e0875710e2167a0b2c3bb0b39058e1e590c48267180c149412b86de3c92092c02f00420462081c1030216043448e410392a2042451040bd80f6111c80740bb83c2038c1c940ad97c602b46218157174102b60a8814b1711029e6ca856081430b7c1c94061996e288a02fc6010b6501761b282f502521394403405b8a5e471201ac1bd0ac10096301904e804710d40d487bc80330af4809401781b217c200ac43501a210340af87270e461e2c37d83f9000e020a008c0db1e5100360258c3280172ae463f4005801a0c040118bfd002a2fd4002801900161fbc5fd8e8b1d0d002e008800a801b004400c80e500462ff4002801517ea006402d8c05001a2ffc7458bfb03e6040a006c05b180a008c5fe800d002a2fd45b2801117f2053400c80c9002e07ec0128bf71cd600d401d8bfb04ee085a02dc019181a008c5fe800d002a2fd45b2801117f2053400280a7014603241548e191826019437483a32045009680b825f0a4a2132011cc03002a2fd45b2801117f2053400c80c900462fec01d8005054a301414c8c010712003400b8333060239ac5fb906f202d008e0028299112900360028b65001a2ff414c82a7054a0a7c1248c01182630145ff8bfb18060e24325827705cd00360088bf9000a029c5b2800d180a0a6c6008c0d0efe017a006c005014e0032008c0050032038c600829b180a0a5c5ff829d18260a645ac8bfc8017039400c4005800a2c546048c0d086e10c47134005802200145fe800b001b2ca400a8bf5003203240588b65047a090c6e48bfb049a300407185cf181a2fe4604812b188d002e0028bfd002200545fa8b65001605346018bf906223b1a005c01517ea002c114800b02ca1bc43aa86e90ef200545fa81a7182200440028bfd0676016c60080191ffa003418c83210046302402e8bfb045a006406480250c7a18fc7ec8c1280bb00647fe80b1015a02ac00b8b0103e6017460383290261008e00c8ffd002a2fd40d38c11033e2fdc5b28b010266143c2e8400d8032002c00a8bf5033e2fdc008800517fa0cec02d8c01019202c45b28017017600345ff8b6116a5003680b81d71f91002e0028bfd067600545fa801901922d940298dfb000600ec7018bfb060202f2002c011002a2fd45b28017001600145fd80230dde1cbc601800d070a0e2c5fc8199132220340b6806f046d00365b280bb000a2fec0f68019019202c4008800b00461ba46f9822f060200340b18c0116c22ffc118801517ea02847e48e65033e2fda006c01517ea00145fd81ed0016008c3748df3045e300c008801901922d94029814d024a2fe43de838b0019008e0028bfb16ca00ec0058019019201a2002c00b002a2fd400c80ad16ca005c011814d17f23ff40f886e9046a301c002873f0e7237643c1806100e201cc5ff934b181501865b28019002a2fd40a68bf91ffa08d460390030192014c70a8ea100c2304488a8c091dd21f7a002c00b003200545fa8b65004605345fc8ffd03e21ba4002801118060e2c80190af045d00165b280050fbd07c60088b65002a2fd40118c03029a2fe41c5800b003203240298017160237cc00687bd024a067c1178dd317ee07ac5ff901704be05fc13f86bc801b01c4037800d17fe2fdc85b822e8047002c008801517ea00640648b6502c63004011838503fa1bbc37881f10e5e1d545fc82cd03320d644c841fd801605920f8c38b1805008e0b18c010016004400a8bf5003202c45b280bb0142008c0d3819918222fe47fe81650dd237cc0f88c09162e3b2c60941f1803200545fa819917f23ff40d38c11033e2fdc0058011016602b40558b65002e2c0428781f1180e0d0431f83e708d507c602883a5006607ac6c48231098e16d476d41658032032411240238016008c00c40a1802a2fd400c80c916ca01c403780a117fe2fdc85b873c82c7002c008801517ea00640648b6501c62fe40cc873d18060c041c4805b00e201bc590405b802a2fd400c80e317f20664011c0c916ca014c730400b802200545fa8019019202cc5b28053049609246008bfb1806038c1c48c0d17f205340cc800b0f7a38543748e112556008c60380070006380c3be822b093a1f947b48c08801700545fa801901c62fe40cc8b65029a01c40378b230015008e00c80c91cbe2d92008c01517ea00640648b6500a630140d2805b1802038c5fc814d00222ff41818f2d00462fea008c05b18020044602805f96ca1fbc5fd803b003200545fa80e317f2053460681a50192014c9768bff16921bb4711405b80222d9402d824d0496058c5fd81f317f9016e00c80c916ca014c00a8bf5180a069402d8e150e721ef4374805f17fa0c0c38b405f80222d9402f803b17f602f60f98019016208f202fc011002a2fd460281a516ca014c00c80c900b61ef437480b1002e02ec6fd8bb517f2444402f8bfa80b70044602801517ea006405880ad002e01c40398001001a2ffc605805b17f607d49668c0702c602f43748df302ca44445fe4165860608ba0b1c01901622d94125823d17f902f600c80c916ca005c05d823500ca3ff4318405b802200545fa8c0516ca093402d8bfd060620a202dcf5f00233014008805b17f9017e59b801880b7016c0378bf700e6302c0388bff160240cc60185c30d420c34289867280b7) (ReplayFast.packedGroup 6 0x297c5908a350d062c344eec9dd1f11044e664865f022604cc41b81f51687099c99082b50d99295671b8a5496832ccc5984b3d869225a259cc4f71e6d2cde1a489e296670d2c1a4899e966326d41aa89ee93ff0d244ff4b2f92562ca61ab89ee964f180c04982908ba720f415d837325324a9c2e94ab1a3ba2ac2592c53310ed2c8e41e869910ee0b3c36782bd03b12c8652f8a67146a297434185fa963f0d2450149cd869627324e2c34b068e271258ec34b138d2a561a38a949637295c58cc34914012c5e52f8b1586922822589c5a70ce52c462a58578906b152c365482b906a20aa587c5010d363ebc7a48850961b147c2a584d90af12c2e0d5817b03bd2c061e183ca95fb0e345934adf81e604fa565cc85027d0ab61568b7495930e741de4ac38a6611e2557d11303e214cc8eb46c584561b1254bcc67170e092462e4a398592331a517c10b1879288e26f8da2944314847cc4a1fa3fa31ea50ecb9d048e2e6a4f8c15702a231024edc2491941275e5b78c3102a20a624eac0990315274e3008f38933304a464a4133812604ca4cbc19d0395265624792388b1b1a4c35a458b8b1616324c8c24d179d262615a8664930f295c2298a64930b14bc24d497b86ee4ce216cc2d9252a3d324afc9d313b613744ea4955881a1f8a4a6c94d1899254e2f78d4292a301dc705494d985205d40b78c24810b021422c494b8692281209bd359001e04da031c56900c5110622083e4926b17bc3a7492d8c162b7a3b3c431081a1154042ca1f01090dae0d0836b068a1d9c38f8160925319cc491c47508e600ca153cc1f054e30842088cc0923b10dc31f845a85d7038c1c682ea922743c451385b291fb107c7b348e78092087246bc48f023922c62248406915b1d347b18f40912f01e488b489580de39ba031c43101b6018c734488f836a4d5a446cb3b065d1fd63fa8d8290e30d5471448698206223408788b08fbb10dc3ee486799f60012432c071052e385241ac49d237e2b2427188d6905b1d8474992bc905746fc5614829824a447a40cc27f0bb1203699d866d13d9201e4538a0709d2280a3bfc69b074a1dfc1f7464588a6191200dc01b26291e9606887a4900316248fc47f997160544622414f829e2df23fbc88f11ce25540848a24824300bc01081208feb497484a47e193c2248c0878a388f7301442d88e828f4b10343d247a788ca3ec23d2c4311bf91e36176828a854b11b415243ab861e134a152c3ab0a290a8615282a11a350eae23683ab1f5d1e2e236855525aa1a6c3928f530f0b45cc26b46658cd6199433890748f0344e41a4835712691dfe2ae8ffe828b03f40a242b38566146a3bbc77713e20d34489477786ae0d2449640cd832e0332173c19705cd08c607982308ee310fc851434381b60d0a270c19909c11a1e343918e8edb01c499b476b886e3a6a05fc02d017d05760d0815c8ec310e45d3474f881636d23a6c4331e151d2e29690a48803147c200473f81964bda39ec2df25c11cee01b93248e73052c9604737893e4afa395c16f25751c9e2fe926e83bb14a40ee47258a423e020ffc18303fd1c6634d89528e2f1194998470f8bfa49aa384c46d10cd1c1617c92548dfb17f494240bf803a02fa370c1591c091b6e0a58bb687cf0f9c91246d785ee469a214cd8708511ae606f8f668cc3037c8614649809a36e2066c0cd2349191e08c811d009e3ea2320c19f262118ce13793128c63012c1d3841907a9189615b8f768c4706a43608d008c43045c08a85948c3f0ae4121442d8b0a137421645fb8776139c99f45f789da1ee46e145f1a2961ab22ebc6e303e10cee27a833b1b8d17562fe8f388b1b16142c687708ba7075c1cc45d18d1a38922e6c129095915860fa93208aa3156479843298bfa0b7c194926e885b10b46d145458a4646a2053c1b1014d12b61b282f50959081611c82048a8713e409f80f301fe43ba289cf5b0d51142e2958dae8953361c75844a58252137c62444798a564d3a235c58523f111761dd9175085b45642ce41f983f216a47b244179c8204f2209c557129d0ffe305915310dd0fd682a864087cf0f9c27284eb155d0f9e46484dd11950f7e89891eb15610f2e29684928767013c5e842998532261c60c43ab9ea6133a1d1c58f233d0dfe07181e686d3134c079921e86cf267c1a489b486bf08ac094830886bb33ac651814d17950d062d685e685770aec367433b88ca3e4c249804f07aa00bc1d583a5099a134c0dd813d0ec221d219bc43308ad0cd602183bd0eee020a199c10d13ad0ca610c821d0bfa394a190c4b924f50c7e1a4897a863329941a48a0e862f1b24227925e862b10cc62343118332072a186c6490d790b9e0a992c285b712e497a42d9a52a4ce47be42d38b924b6a167c6990aa20b3631686ca85770e541c992970d990ace0b581b70a290ab65f5840d17d10a9e60f8cba853f013c8ae83d6853301f44c38c9904ea32ba13fc3b107d909de504826d9402097e1dd8a0284b7253412d810b021e22b212dc8df0212287212cc0df0135095e8ed8e1b10dd08de291842c84634b747279339027908be0aa8ef10e563b82116c43b07f108a63ef84332109089e02680490321089605580b503c9088e07c9162843717f45b441ff81be07f6023809683f707ec0fe8bb3049233a20fec24d048e2ec20fdccdb175e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b42e98651029a179c6de8d81106608647cf823106ce2c1458a818f256e0634348c1d703a20e2c8fb862f018d121e95b818d831a338c0a88c90831f08241058a08831b4adc5d7414d812614bc2e9818d091e1adc508818f029a1444212414d812644ac2f684f50d6e14bc508818f24f6063472685d30ca219e408b8691090e3b441b381150e4a1b4c20180331b8a2c6456a8b1506ba2a4c0a68b7317a609c45de414d829a092466e4a93983a32741388cb09423024c89585ed0d6e14bc2e986510cf2022c85f83991e960e5235bc18d0bda44ac049852f0ba619e4348848f0d7a075c0e886b7103e10948e386b3152506362e980930a5e19e435e8a11218e0634210841d0932143c3924a11812644ac2f6852f1e76075c50886910d6615645494b05869625ca2e9c5ed0d2244ac0498b05012644ac2f68b0f1c9a1a4429786790d7a42fc1cc8b1b0ab2174c3024b1b94220b7430240e581ca273a58cd13514220e240724b0f812617b4348912b161e2c166de846716092c3e58e912b0bda1a44049852f161e07fc0e881d70cf21af42478487103e2c7c54991c716362c64590840d081630d2590cd4d082230da58fc1ff0d220e2c1c7930f1b6220f41458604963b44ac2f680930a5e2c3c0ff81170cf21af489a838b071a3604243860501264a8c348867920ea3bbc14542ad855a2de4205841116ed2c6661c8d55081e353a587c5ed2256024c2338b0e962b22e41a488a6961f1a4429786790d7a4ca458a819300960f547e38b0e962b4ca49798eed0a5e3cec33c81d7162a064450886910ab225444e78a930c5e0cc491d82fb1e7928463488a11238e1c9258ac63102fa146a166c69b0aba0b32588c39725720e62587c39706de48ea4c2c49924c62612586c3490ca52c162978679092a124c08b923b07a91b4e38382210da52b5659e8972903319b4338881895830bcc55ec357124922160878884954f156436842d98e320b6254dc35712792a5654a835715330d644cf4a9590e2243244bc0e1013520f641e889692a320f44a84a93907a4a62494c83d1251248e41e89228c9320f43244621907a188215dc83d057502f641e80bc844720f411141d9907a07622cac83d0b292a4641e90d6951f20f46d642d9907a0b62006c83d00192a3641e92cc803320f400c4a67907a2c1252ac83d2385288e41e8f84942320f498f49fb907a4a9a4e7c83d2529272e41e92968e1320f438449c9907a30ca4e3c83d2479271641e9244930720f48db4949907a4822427c83d109d251641e8e9090db20f48084859907a4052428c83d1d1d1f2e41e8f6e8f8720f46c2459d907a36aa063c83d018d00ce41e803289d320f46b1446b92920d5c508410f821e042c453446186ae27ea049c0930f8510b6505827786ae2512089c3bb1279024e0498b1f08d6044c2928ec5012609dc8ff878509d210b41a591ff0b3a271c4e789c908c2136c8f9459da3fe272c4c18aa7158e2af41059005119a1f1c3d18a2289d315542ce4277812611ac08985251d8a2712089c09313fe09dc235811309d109de13b87c393fe024a13bd12b08d6149413b846d0d3615546478853118a253c09e885084ef024c599846b2256024c3c28ae509f614941e885fd0d7a2d7c1a482768f0b152c436446b88d617b4291865109d32ccc049447d8692281a235c093163e13a423585ed01261e142aa85590ab62c543e58d8109b211f43e1885f0d22174c58e447d88fa2b0423091f315a911f623e8abd08c247cc56347cb87a20cc459b83df09fa050c58c83bb0f9632fc46a812915811e162f6846b0f0a024c2ce89fe8f970d2423e8a068b3b11b489a837310a61a44462859d25951e16216846b0bda13a43c280928f870d3449e478590a644d48c283d107be13f496c8d810bce0e2c2e3878507762c623c2ccbf1ab635746ac8cf31ccd167609e878489d311ac2f680930a9613a4436834d127d13a63e584d9162a2c6428f8b3912961a442a586cf06b6214c8ba879d0eba2cdc17a83491b66229a235c09309d211ac2f680930b3a152c2aa8347151e2a34549913b08f9167623585ed012646143038859068e2a3c5468a9307762a642c3859d0f8607c242cc7cb09b213dc1a38a8f151a2a441dd846123322a62413c6030d791f2e28f8b1089d30d1c54d446b952a024a216cb150127024c274854509d2024c895897314b2297c52b89ef041a10b452e83bb12e6168c3df87c70f961e8c9008a5b0aaa214c2358a348f6f08344b941658cae0592235d185191e181c2358a6089d3024c52c8a5f14ca13a452b852313de1944329c355136919463018ee689d310b452e847d09d222e223ec3bb1f3a1edc3f5911323ce07c2216c51f16722c4452d84d908c247cc5314093812610b44f78355136a044c1ab892a885b297c049912b14ce296452b847d14b20eec533854b0a3e323c4298a61085a296c5878f3688fb297493981dd877617ec328865308fa1672049ca6714be299452a8b0d012628d41b78853221a14cc2a585550c0e29749398a5b0d0238b435381bf1006209c1cb40938a46296442c868313de1aa41aa87fd136a1f0430183570d7a24ac04981dd14ba3e0c32b910f12e5077641e865f0cc6152c20081dd263d2c3652a8a6714ca296452f83d114ae0eec58688530a96155452e927309f6114c6ad4b0d94ce) (ReplayFast.packedGroup 6 0x37925bcc4930d7616ca5bbc5f90b2616ca5bac8d5118e114c46649e1929a09244f04405880a031a568c05107a92b3e5688ace96e72fb45bd841117e52da6697815119452d967188fe9072d26464c89083178e092c68649919a46264467f4b3d809e0f5a50fcb3d0496287a59ecc73029232b210fc5b1043d09c667c8c2f04e2346a4a9c95304962cf24a9cd3d12a6351a5b1c7ef1b920e4a13fc5cb04fd2d8605880c103c12d7e0f080c105d117be5e18bc90bde2ee2422c845177d2d7601c803700092b468758ad096b7034c0e743f58c160fd25acc5ff19112b6696c92f50d9d2b465688ad88657031470f423984720caa5abc35b20a647e25aac74104a12b3e5678ad6960f288c4e288748a37119c58383a70a3529567ee859514a92c160998b27055641d20b4cb0521e6100c0b480328caf024c50944fb89f634ba17ec657090105960b282fc96a701e403a829093ab161c80389d5177d2d46965917321e92d36300925a96973c344289343018d2d16335932113121b3259ecbdf17ca17bc5e94b398b0e376a591c3c914412c1e233925721b5238e477845311b521a68e48a0685c317f405882e10cca0a32081c8690206238a2afc60903e106362af818c910b043c442890c949f024c55d49d5840e0ee4527491d82863f3c96e92ea9213050c7e792dd015e06b44ea4847908e24222a6c51f0a9923b62c788ec863b19ac18e40dd81ba24723bfc77f243118ce065863280cf10d403341cd81b6073218ac0d306290bae15782ea817f00bc05f4acd81262b320a2c31b02891d2e234874a891b0614246811c96070a4c719829095e3014c7f2433b8d2a0cea54cc5db160d1f7614e87dc94a7034484b40d981b22d32008c19d0021019e0ce8066802b068c00a41cd833a0732527cb27243a3d424ddc6691031212e6ad8d490c7e357a159c2b3080e030c7d6884a87b3013c1ec4939805e0fa44dd4167815e059a484c54b16450bbe14182ee91ff48ac339434b953223fc1a58908922f0d5c8bf46818d021a0c527435386a6245c49c467f8d0619fc5294a898bfa2a2439e4a51880e147216cc71905b202bc0eb894893c34c746138c2b199525ce5788972935719fc52848dd960623720eec1dd13560d544f04b2f882611b44629190965300bc4ddc46f243d268e4dd89f30696268a2a6c1d50a99188e221862294a31a043418a5096430d245304b1f95120a3258ec0df051d2c6e1598f9e95c3180c64449a795c2269c1a589f88ba719e42e94a9d8d4a2a7202ec6a500b926ee1a4835513752c660798b3a961f48d408d488d8d3a2234429462b86ea18ac82c457d878e15f2582c5551ea927d64918514934b26941a589f495cf0d541a489bc95c30d544e04ac3818202bc17449ad81623d9a2bec58f079e26b22a6c54d0af92afe5498118956302c404b4a938d464a2a544d179051d23b62c887f483cb02cc06181e491bb23b427388dc92bb147c35e484ba1b6111c159416783a214940b3884a882711b420942b388ce148415980f50a3525664ac834906aa25724b3d2411ea6455a4acc96706962562532c0af23d1297e33c867293fb19e4233867293bb233c01949ad8cf213a452a497395c22b9a18ec671063a135a4a5c3a523611256297866d0c421252473c28d11ce0a3a495c1390231233e99784949197214c227910c902b0d2454447b78536008a1a9c35306ae27f23d3c70524c91b9e2378a908d572ac45514647811e0f5226ec4531551133e02e91ec85eb13cc3d3405d80ba191c1a68b2f00bb137417a805c88fb11f452e42f584362d020eec34b1359017602e928309ba44ac492892b03ba0d94373860706960d247bc899e83bb1374895805d124a24ac341809314be296452e82f513ba0d6c35588150a66296c2928faf02ce372c7df81dd14ae20dc59842f594ba29640df92b50a6614d452d85251f5e11b4267924080bb44ac26e8973124a24ac17a805d094f136428542f58d06076c1ad83651ef6297c3db8a6280bb36ec3fd875d0d061aac299847909e6299417a8307119e017446988cb114e161c2538d7080bb01744a548cf919e017455f4a659172296c6d989ff85e627ba4b9d12b09ba2494495897303b614ac4ff84d90b0127fe9088db692e7076c049897306b627767bd8b3092e72b0c90886aa9257024c71d44cf8a0a3d2426a84cf07d23e9a3dbc9b5136625ca26ed1ed22da2494049912b09ba0d245098a0f06ca1edc26c8a932396281a3dbc36513b9137649284dd14be27bc341892b08ce4ca41dc87b7201124ae08387b70ca913768f68093225613744ff83491426283c4f18365125627768a08a0c9257136454988b289bb2d04895809314be29645328a3513de29a434483571c5e24ac3fe89dd09b213749398a5b0a8e11e24eec7d713ba3e7452b83b91ea20fdc531860b242d2b0e26c927314d22a4e56190a0905320a48ec4a1191f20d5c4b4493784060992230c3b1102105361aa89ac81271184599814d08c2024c2ea89fe88c32cbc0a680930baa2cc21a7c34f08c20d4c1a7492593c61f561a48a34869f0d3c049814d0baa0d421a7c34f126d1b4e492835713c505360a6834d16511ade99186cc829b0534323c9ff125517d63df87d50be9174e2328a908abb4cac3234105820a058c0194231835a050a0c6c55d018d053689580930a5e)) (q (ReplayFast.packedGroup 6 0x8142f545718ae217aa2afc4b70cee157c30088408c1b2a2c506455f896e499c02082c1134e483490a8415882a283225bc04100c212dc2c78a9505ba017c7b3855f0ae3180414880790b1e017c35085139656144a2afca950c0212dc2c7805f00820b747b3829105ae473c13344b780821a9454a82df0bd50c960d6832480830184020858f0d4212dc5a08601051a0a4c02f904d011e144c28dc6a1239e0f4c1d288af26421762185ce171c560c2c2338fda896f018402086a10b1e2a54300828d0526017c826804b096e144e1e389c513f912de8e789ac86fb245c510420585ee081215bc6e7006619c41f484d684431a841108da904ca098c38389370402031473d9347098a2062020c211008201843528b410c020a34149830706de443442988cb072e0adc1a5c1b10f950c1e1a585eb0c020a4c183870f003e12dc04b434b8c0219dc7d942d188ca3e4c46782d0860f2d846ca894285a3049455f40418082084635282ba83b348cc59d83248083076435280410bd618041468d410e1e026e5b0826680831a9451b86a50bd61a940ec80610a0a350413280410c5608fc4c88a1080830e1431e809b0081033e2aa8852808304742cd8c31113a00146328c7918f601040f78297019e0b443a987510e661d2458482108577499c2f541d98ae2071e2fc867712b907061b7869d0575018603081c1169a0772030cad50382071c297837d0d4a076426c8fa91f3e146c0bd83391e9201841a488b883b3071c0e081d906960df44e986830d4e20143dd88030dc60d544d38349137e26dc4dc855f0a26444c8e986070a6621dc4e141d9838244ac0e3834b06fa0bcc34186a503b620fc19c83951c2e142c1ad82af09b213cc353835513a61fec8de875d03b20c1c29990a10f0a22822b8c6a50bd5120e30085931446023c94841c7838e2d340e041c786fa0d540e3834b03820df44d3857109b2257c5a8837d06961a0c4d386a9090638d22b8c6831c6a2f4c3538803100a1b8c3dd8571131649245738699155d15c634186a70907262c40186e32492474c90641c786fa0d540e0912b0f0a0df4241912b069248340e389be89070d2c4e0837c882b0d5471a437d94021a0c1a581c106fa105450786a90ffa1e3c3008869156d0df61a5868306fa283c4348a39133d0df60e0912b141a076c3c2837c882b180433b922886fb283c1acd15514250d2e93381c1921624bc0e08d4106b20d2c4b482df0bb609043528a7e86b3242c49781c106ae176c6a082410d4a21c416f8a7f11f107061ac83570382283a1acc9470383070436941c78d4a182c19c837c838307041a4835506ae071c480834d8cee25b20e3c1c106ae24f40e0868306ae2a5435487fd0f1e180455b84531281070634186a910061b8c4858385141a22941a681c117a6071c48789151232114c0f891d309ce36943038b251241071e506890b070a1a0c35488a5069a07045e986a9125e0d6435288b31416163c0e383b900be267a0e3c8050f761ff43cf878f090605dc0bc81c7142a47242b841c790d210520e0ca0d100a1eec40186e31046209447b88fb12d60d6427381f10c8a4d54306860f038e07046e8434d921a0d641a68677133a25b6300895c914b24bc501487f914a0d3443f48fb91f625b2497c6a512162a54497873d25da284416f8a7e925f2a9c55e8aa715361a0c35487fd0f1e2a543008aa714fa24bc1ab894708a62ade3528ab6954f278c53e8a1112162a5435286830d521ff43c78aa7140218043528a0f10d22ade66382c1052601f48f08414954f1cf416f92ed14ff0ce45ec48fb86ae23ea53ec677152a18047d94917824a0aca488c87d09d6245c488487d94fa0d5c1aa887c94fb226c1ac887e810b03440424a6d88e21a6c915916e94832bfc0fe80b104cd26b694889ad04cd235646a84eb156d026e04d9247179d28ee55d84eb11b128de2fc85ea84933474682824917ad208603a8991104126f62e09094904330c4410478d8592343205bc07900ea02ac05b878c92f316741868aa692ef24145e6824717b517d62fa8bbe8c5f362479e4227844e47522afc55f0c5e25dc5e989bd21fa29b24bbc9bf21fa29ba317c62f14f925d634d92cb0aaa2cba317cbd314fd0bbe02482ee8baf17f45a545138d06457c28988031372175c4db45fb92ee25e42fd89748ba30dc4317455f948228ec51b855f147d16262c48b570ba12f4e8af918d23f52f4696c8143035a3dea5e7c8970c9d144e164851297870dcc0b540e581ca0e5a517c22b025228ba5dec46d22dd2ee622486ca965f45cc5974bb19e362ec25dbc70704421b325dac505157231525d8cdd70d9d088e019822301e613422ddc86718b505a68218168855b16142dd42a791760ab40a482a695bb123c5d84245818a0912496c92d15b92ece14c814916dd250e31d864e822724fc08989429763048459e482b89b23ccc41549239846248c28b4ba7818a45aa2cfcfb90b3d18e605880b30c7124a6010803100f624a257fcaff05190a962a382a497430fc492e92ac95d32ba428b44058826101438443b18762134a4a9c9530e852e1e5c384d08b2b1a7c2ca85d896cf123c95249e193c22d9a5c5d081049233ba48fc69f1b320da2444c22b11111b9e8a686e7006522ee45d891f19050afe1f582be97132e0c1238b84857f0afc0634b878186) (ReplayFast.packedGroup 6 0x4422400c0f31cfa19223fdc4bd02811fe6028804b16051f6e82285508b7b16142de47a78ea6483c7f8478f9dda3f8a3b3c5c720191d4e218840b101510fe3888779095610fc8c990b48e0f00f472f934d01a633b2113ced3044d1b6e38386db0ea6091c4bb84a317391d4e5e084a317351b6e482824d0496325a213c157084e054461e414f98aa26840a786db02aa2e620a7c9a1029e2e02383c7070946326c4ed8b9e8ea331e45ea814919651d2644488808e672f9c3fc815702962e8a15cc093159a0ae4556470f86fe03043874715a5da442c145470f81c60bb2383c9771a15187e30f92db1b610a9e1538a43130224f45518aa9145e2a92373c22b025230f234bc6970d69076634e836f03b2214a36ec52515d1183e334860e872b34a421f8d30817702ec1ca45938c02164c10985b28da72c7458f46cd8a461942316c6a30c591a8633a8cc8879b14d42b68fb522a10c961928394878b0f141e689c48b131a842c44655841a082c4cf4645800a219c13a8c76864b0c9431345d78bae2244106889a8c5b0be468c4627a46e4732311d27b15d1183e33686710f4d125e77983d5092d18363e5828e8bf72aa41dd8ab28be3080c57f45d7841e224a2c4d18901e649922c0c07900ea0a3a200c529251a100406345718ab24a6a2afc0bd177115762ac862d10ed1546324851b80624512289c20722c9059610c816489db0ce4050405d8b36017215dc2bb16050d3e1a78a9e89af0eec24044a782ca242a241c51b10fd0ae62cd82b8880b00ac20244798a4a248a234c2011689119e2348b00820b1d2c0824399888e20a21b9c51f0b010c7e1548622860f036c77f42d98c52260a129c2df1511093e1b7888c83bb0abc57e41678a4215747cf416588f20594129816706de232c31581dd1ef607442eb41dd82ca094c0b388cb221a0dbc419898303a2192c1cb416782ca094c35281670bfa0b7c43c914304720dcc533416782ca094c0b386070c4e0c1c12789ab03ba2564354831f100628344d287d11001093e313824f0d4a0ce416c416782ca094c0b3837310661a9423386990aa20e62233c16504a60c1c233831f12b1119e0b3837310661a9423385590733273c2ce81d70731119e4ac8aed135628340ee89a50d5226cc40187fb133a1f443ae8588879f45f4365416790661a9411c86cd0cbe059c2928978878f1b8c53d8a8703e229aa129c25308f10d2e26b8a2c84a72a540b2872704a60dbc42988cb0c560d2c7bd425394222a5439e8253078e0f3c1068f790c0e17d448d43cf8a260f1e0208165152a0b7c51685fd078e181c3138a0d0fb6200c354918313d50f1e7bc8a94863f08348c58ae682cb0f3c0208165063e20544bf820d0692183454085871eea13b4460431f82ca0f3c4bf83c7079e0c7c0b2820d0692183446085870caa3dd40838d3f09ca29e21e3c60f063e05941e78a71069229dc1dd84a70be10c7e0b283cf008220520b2c4790c1e0f1c2ea831f0c1e0f1c1e784831c5e1ff43e0867d02ca157c2b841659c5e1ff433e8165069217ec8a38a74863f0f1c30785d5078e183c1e784830e7a0b7c02086a511ba0c7c45784668c1f391c1e74571869217ea2afc349041a2efc53741658f82059228dc3571105144e02084d786920d5c49844b79b96412a1e7ca13079e11e60209302879f0f1c1e7847914190e6619c839889070b7c715835b2422428223cce2f100617f416f91810fb5119e2828990879f010450443c7a41a0c1c1e3895906aa38bc3fe87c1069208345df89be878f0c1c4cf89591c5e1ff43e08cf714190c1e02089a282cb0eec0b242b98776293a11dc29d0db908e619c839280c3090c15c839280bf3e6c6ef405b80ee01ec28c40418d4a0184020805b060e163c02f85db016e08ec59583c7138a1a842c7833d047215f211dc05b0b1e0c1c02f86010bb6010403091cf0d422c0c025851b07a62bfc14683a501120bb438a823b0bb10816439846d04090c762e7831c861727244fa430780820d42108c0d10ecd016e108805a8577011c52042058636135a02dc90b00830184352804109b2016c2858ab9103646fc29782ba80b7010426c86a500b6081455c405b80c2016c02086770d4a04ac54a86011f660f9a02dc04109b20184352805b060e499c285830b0c02424c55c83cf078e15c403a8279138e00b4241430b8082136402d83070d4a499c285806124fe44cc297881b237e20ac7c983cf078e04544e38a230c1d0c1e02d8a9505ba1a9416f860121263d9c03085710082016c54a82df0582235491191df14750ace23283c7152608861e783c7160d081658d8f9f1f520e9c159405b80b60814297804109b201843528221103646fc15dc82b1f260f3c1e38115160d088618582ba840b016c03086a5152a1804146830700f2163c35085131531016e02086a5040a016c3008293051a010435292231476088446a91550d72424a110cd4124ed016e02086a500b6081655c84d91c5611e41ad8533214228ea02dc9110083018433b86a5008212dc2af836f0d3a4434158864524ce274c99190370b1e0884102857d08ce211c067805a8c8b0184020855f221a214c29982b1096e19dc35286451682180416f82dd2126473c6d0929f252201d4740818d16761ab45da880511522dd472d46458a56076c09585010b01120e24180330c1f))) (q (q (ReplayFast.packedGroup 6 0x3844376873f0ed20d740a98d2f18d203cc56f849d0e9a018e4ca8d26802301646968435019234cc11a8d1f01c633ac5e580111a560e84206845500c61e543c982970f0e1862008cd33046a347c5e580e319d6016469680af00220c1c40487950f221bb414b81e90e7e186c033835d02a612744424307846a347c0718ceb033a2f2c69684350c26185414b87af0a810a5e0578e110dda11043b8873f093a328c0a9888480232f2c01b8ceb033a01b46968435019202bc0088e150dd21e44708873f0ed211540a98d2f081231a42dc804f091e3e8211ac06d00b234b421a80c9015e2cfc160829d01ba1e543c987910dda1bdc3de8023112a1db40d38d2519aa2f2c1088ca3006e34ac07d8889082204f493d8d27064611b46c48a8c801f189469480591a6234b407080df1a3e33ac0078d2b00e608d4699829d0c7e0c1a11acd2b0742037c67580e11a3e2f2c02c8d2d1a62181c14b82351a4d0a5e21a803d0ea6102c83387950f26018c12687750f0e0a5c1df85f50e9d08d6695807301be33ac0ce80e11a3e2f2c02c8d2d016602c42e28d1b052e1b7c11a83068b8b012c69580e1179634b42e2876d04fa43823b6cbcb17b22cd467c45c59a5a10d406480b301621ba437987790f3639fc22d82358b6a18f431a400f81c2347c69684350192003c37486f30ef21e6c11a845501ba0e6c20488b11a65003e06f8ceb033a038468f80591a5a10d40648b3f001e115422d80dd081218f469985c51a3621943b68e110469171665e88b121ee1714494476d81660e7431cd1b91a4d08d669680e11a3e037469984350192116c31e80df19d606745e587e50b6a43dc31c8d1b0d7e1db43d88540801f037c6758bcb00b234b421a80c90f2a1e447088235002223ec44a800f06ba33541f088c9893a49ea11ac0e11a3e02cc14e82971a66346c11a840700624c8211ac0e11a3e0a5c68d829d1a662f2c11a8d2c8c4b34b46988435120223dc69583ad119230bc0708bcb1a3e0a7414b88d51a66346c3ca88b10dda08d604684190c4a349c5ec8234919334c448088f71a5634b421a88c90df21bfc376879b11aa347c0718ceb17961cfc482815318d123266988901179623dc69580a31a5a10d4064890d1a3e038c67588c918d2054c0ba8efd0e7d24361d6829d11aa34cc3ca88b10dda102439d82c30fc523260518d2d086a032405989050dd21bcc0f4879b119124166758037015e243439f48f79a5a10d405788f70f2a1e4c37687750f0e1bdc4828d1f01c2038c6178ceb1796103485580370e7e31a4486c76906ba34bc25e8ade920b0a7414b8bcb1a6634b41198d27007a102c11a839f0e9e0efc12685f491ef34b40648455081a102c6178d2701c2347c14e88f6920334b4698843510c230bc07080df1796347c48080dd11aa34cc69582330ea6349a480cbcb00a633ac696843501921e4447d889502b20d7466a90711a5d235669680c908aa102446a48fb80a61e543c886ed0022000472f48d59a5a032459f845b01ba18f469985c7197a4ba45de863890c334b46988435019202cc0368861194601540d387bd0e161e443da88c988aa1044693853f093a3da2430c06d1a5a34c421a80c9016602c4055886119d638045e58d1f00a600dc1088d2b075a235444a802319aa3494464806920ce1bcc208879b1a4e037447bc2331a65232607d8bcb006e347c69680c901562f6447b873f0dd61bcc37b879b1192222247bc0fb167e3d2493d86a3097a1314697864911bb055c63448d59a5a03243c88455119303742088d33117308cc6934211979600dc68f8d2d086a02c4206821120ce09a413788a117b121860368d2d1a6210d4430849d11720044460c053179522e669680c90f22115420688639b0e34aa430cd31033a01b469684350192480c0df886110c612f42bf48b3913634aa457c9890a1a16fc82e48a9a1be346a452c2331a5122867bb8d1a913705c42888cd491272be4853826904de33e4448c6251a3522361ae815309722c6463445b9979633ac39f835d02a631a456f849d097a16e46944889810605b480b488595be31a2190ccd50642328a441c4b919450b2e6758bcb06ba054c6f28c6881ab1e4439480d50ad6073c1659124910310cc06b84550f2a3844376903090ff37c41c945618d660f7c4c841338266158441b432d938a0cb243bc53116590bf62d087a305f911a6457862b08d2232c4298b43176e0cbc0dd81f51ef61f2c39348358cee19ca40bc4cd09aa11c475b46db9a76352c1258bf2821f1b6c486810f14051b6e442893f02122322343c5b107a1100628f8578857b1b6c4c841b58a96180c29486630cbe145c41a86cf036a0af4200808d226e4a4c071828e8a6b14d440b8686845b0e7c207822d240a020a322c48507ad16ee5d986450b7521c600f931680e301c478946198c320fea005c505001516e678583e51aa616e46934867951e075c0634847a2d2283241fc677235920ce35a86930bcd0cee297833a905728141a48a5a844b4704112421596d62dc41238b6c842708541098032905303a4858482396ba397a40dcaad14860d9452b464b81a601aa1dac81b074e0ed4325850920a1192e2fc85b31046084c36893210c962d342fc912b0da63dea412cb211415206e40d84069047359c85d881ba3b21124368481981be45e240ac6730b52) (ReplayFast.packedGroup 6 0x2c43e58c2f0e7e1ba438881371946190466a888f03ae15548b34137801e035618d80fd1e35015e24e80b3016202ac6928001185e015c675886d1796347c14d80d51a5e04140d081a519aa328c2648d29026e1cfc3748779257a087a09bc1571e8631a2082cbcb006e01b400780c91cf22f640fb8fe281ab349405580b30162015c675886d1a3e0a6c0008c2f179600dc029806d093a003c06484b5097234a465181a5026e1c2c73c81490f062f6463492bd03ee03dc5468d2a80af34945e5819b000230bc036849d1a5a03240298037007634bc2b58159006a1da437486ef0e221ef43978361019a3afc80d8cd502da3d4c65140019a5a032407080df1796347c6758387033600ec69786e1006a000406a403b896a0d3c69440358ad605647448768801f34b4064800f020a34bc5e581c3185e038406f8d1f19d615ac0ac81c91a4e00d414b803b00ae1da469286ef070e066c97d4297967e10dc21984311a6634a469584c1098e106466b4057806a070c61781c91a4e012c0828d2f1796037c67581591a5a15ac0708d1f001e032459f803b0ed22394379863d0c7e1e6c69984551dc610241d485be807700d424e81c91a4e070c61780df19d62f2c0078d2d01562cfc01c803b18d233e402b8d33052e34a418a8ca30996130c4004297839222e202bc003000e000401a849d020a34bc5e581c3185e037c67581591a5a15ac0708d1f001e0a7406e90bd0f2a328c70884c907c234a201ac1c91a4e04146978bcb038630bc06f8ceb02b234b42b580e11a3e014c00780c9015e02ac59f82971a5210cc01a8d33053a18fc06e834311ca1e446518001007200ec06c87bd028631a467c8d25032e03cc1918cd51cfa143c32440359a5a0a5c6948433038630bc0828d2f1796037c675815901c2347c00780570ed2192c00080d5006a349206ac15900a6066c06c80d480af34b40e18c2f020a34bc5e580df19d605642b580e11a3e003c06486ef0e5e00d402b8d24806b02cc364837300690a5e0e48d2701663da20e4c1051a5e2f2c0e18c2f01be33ac0ac8d2d0ad6038468f800f07f21c1c37786f30e5e1e6c06e87531a6634ac46a80a516b60e141c38d250d92486c8748d8683872f2c0828d2f001e34b405783911a4e070c5b481571f1631a469484c915bd070e0e480ab0166003c05881c319d621b468f8bcb052e2be21c8c1c9015602cc00780b1038633ac4368d1f17960e441f28af8896310c46954391839202ac059800f0162070c675886d179604146978d2d015e2cfc5b4815718d22b7c07984cb098639f432484608393003c6968409039109fe59f86bc83872f2c01b81051a5e003c696856b0ed2056437586ef0de61bdc397879b019a33540e1840d043d070e69680c90106115421888b2820b070c6178d2d04fe34a400780b3016202ac59f8bcb00ce33ac436839108c212c469381050b6234ac0499027093a20b2258c207015602cc0588ceb10da347c6968037073a12bc37c86ff1c221dd43cd874d02620efc3b5868b055a3ee47de44af815602cc058886d1a3e1f8c134826f1141118668f8cf90eda38fc8534105874e01442d890990766024c32283d5204e144425c84af02090e46204800f038630bc69681c9881a34ac20892e31a4d019e6178bcb006e06fc03383070df21c84396878903910d1e66a821f8a2234aa0e4cd2d0192087c2068d2b0a2233540b8819703920d1c0b0421f8192020c3b088b2838709fc0078d2d0192038406f8bcb060e0fe4693804b03861db472f803918d2123c343808d043d070e696800f04fe34a406f830707f2349c21980c90dd21bc437987550f36118422b845b0812070a1a7c49d09720c5465141c38ac61de406f8ceb01c2347c696843300b2032405980af01560c641c88d25096234cc4a481c31a5618c42d880410bc249820e1c29d0ef2016497c8f710b6a070c7c88617069e16c45ec44b1816646e43648d2b14ca127495e44618ef2003c13f80df060e0fe46938ceb01c2347c5e58d2d1a5210cc02c8b3f0c7a18fc69983911a4a3b8c2da85bf1cfe12147d18d2a87230d6c1c380d9072221721fcc0e11a3e2f2c6968d290866032405980b1007a348472f85b50dd21bcc376879b07f218f431f86351a650fe669680df19d6038468f843300b2032459f898f1a56144466a806f032e036400b88651a4a34cc4578d1a860f33ac4468bca84ff003c0598b3f096a09fc7e5400f9a5a02cc59f8d31001e159469782c51a520c1c3b383f31376362a183c4bb09621182162c0af016202cc6968d310ad233ac3e58c2f07f234ac18382c487cb09a413a826f19f2346c02890e0858b02bc05880b31a5a15a467587cb185e038c68f8297015e02c40598d2d0ad233ac3e58c2f179600dc02980e31a3e10d406487e30df21bfc70886ed0f361cec3b684570c7a0b146fe85370e9a0f9469385b50b62179a1fccd2d0ad233ac0718d1f015e02c405987cb185e2f2c21a83a1081a16e44aa86f50ede0fe22dcc0b1052f09a413a826f114233e2007cd310c4a34a40078c2f052e33ac0718011042234aa008cbcb006e038c68f80111a5a10d4064830708aa419c3c98bd90dee1f8c134826f11210c1e69680b30812104431c4297979608d60088d2d086a0324033879508aa102420684111a56349c1d388b080cf00dc0df8d2d015e)) (q (ReplayFast.packedGroup 6 0x1274694839502e2003e0318d25006e01b46988053000208b47858d2b0ef6384437b8b491c2a020468d829b055209a468f8d33258e0ba2001c66f0cd606fc0ac8d2f060e34c40ce815318d20d7407980d300a6000459f8047000606e40d98cd5001e4b743fd8035012e367458789ed22b6133a01ac3951a5212740378d250182011c03a816d00220804019839b07c2384470a829b1a3e09e413040119a52346c6f58b4900264322007c1b3008e03cc17b8479023100361a2806f02c20dac391853a8007011c03a866f0cd60c1c1ae8b3f05962b2c18d82f7065a127425e8d251a6e0e6c694839519aa01bc1f08e111692385468d82a9264234ca000c001001e19c46968003001a335428b86bb0a460044617817102e633ac63480e31a3e00d4026804f17b233e41498d2704ea10444b04035801e000c0068cd5002230bc0b98c6901ee000486d8ede80230004007800d21b63354001816d01be33ac0b78c6901ee21ea006c00302da003c0579356800734b40008d31086a003c0648003185e01b40068ceb01c62f2c68f8053006e00442b282c51a5e34a401a803b194602a49868cd50b72015c0408d250f6e1bd2054c03700a601b439087230dda1bec054873b0586020202bc0e31a3e2f2c007888f0b7205ec3f9814918d100ee07e84bd223900d600082c51a5234c469685651a5e003c0d181a7035233546518d2506363f42008c00d19d6038c0018c2f000234c401a80a310c2084469480111a5500d60648d2d000234c421a8003185e00346758bcb01c6347c01a803b1a4e003c29f849d00ae328c0a28d250536041201ac0370f5e1eb43d886ed0dee1e5c39d80810592116a006c003185e34b40008d31086a003c06480af037e15a40ce80351a4a0034651803b1a4e015c29f87b50e620d740e54057800234c4059849d0956040201dc411240e3bd201ac0011a6206746968569037e000c617800f019202bc01a81cb17960d742b380fd027e34bc25e82351a5100d60008d31033a34b42b484350e521cc40f4879b0a82202435f86c10c7a3d3c69940039a5a00046988435001e032405780e101be2f2c68f8ceb00a615a40ce8003001a34941c3829b039a1ca40f488950a7e232466a400d81fa4cf2001cd2d000234c406f8ceb0ad2038468f8bcb019202cc651835d06221cb439487310dda10fc3cd87071a5203746938d770b8e34ca000c00f1a5a00040018ceb01aa00346938bcb00ae1c1c01e86e90dd61c7437b803b19aa00d477a8857026e30ba01ac035185e000c675803b19aa05bc6348047001e03dc06c811880770034693800300ae2f2c38386e90ede00ec6964035801a349c001805717961c1c374876f19d634b444d803481b3036466a816d001a349c0078001000633ac06a8d2d1796015c383803d1e461ba442b8c2f0e3a04de0708d1f070e34940a2815f01e2328a06cc16d001a349c0078001000633ac06a866b0ce234b406480b1167e2f2c02b80530e0e3c8c3768c2f01c2022468f930b0a22346c695843110c900360068bca81ab066c0cc8d25028a328a006c00319d6000469680b301aa328c0068d2f01b204067b48d2881b3128c18a406785ce3352006c00319d60354651819900a6003c69680c9222a34a4219806701c2012c68f81370dda219468d820101b201cc0378d2b19aa040400640d9801e000c67591151a52019c0708d1f00a6035465181991a5a10cc064804b026e1bb44328d1b01b226246924137801e34b43b681f71fc103660018ceb222a34a403380e11a3e34b421980d51946066402b805300020e1c06c86e90e521db45ad85b10ac6024c53240d58002003c07e8b3a80af000c000800f0cde19ac0578b3f15960d72001c001001e19bc33580af167e2f2c0018d2700ae2b2c6518b69029215d473b8c6880af000c69380ab016602c44368d1f015e1f2c6178bcb1a5a015c204840d25c634aa02bc73f0dd61bdc00780b115f2429c13480d4800702ac05980b110da347c05787cb185e2f2c007866b0ce234b40648b3f0822000c66a80571e462be40b9826904ea31a467c80f7009a1924768839b0b36422202bc00319aa02bc05880b30f9630bc696841100da2f2c02980ab10da347c000800f0cde19ac59f8acb19462da40cf87dd1a660e04692829b00ae09a413a80d584de33e468d81f704c1015e696841100da014c3ee8d33001e19ac057866f167e2b2c651803714a61e946948b471a55000e05780b101661f2c6178d2d082202ac4368d1f179616e43f186f50ede00ea000cd2d093a000c693800117964d3437487790e221dbc3a68d290992328c3208cd50077144401acff11a5500060018d27001e34b45e580351a5210cc01d80fd09723c6c697831b1f1634940008c2e807712740018d271a5a2f2c01a8d290e9a1dec37b803d073a08a405980af016202ac1ae87cb10da30bc5ec8411095d00d625a84c916d1000e6968003086e10cc4528d32800712740078d2d00ae000c69784b5097234a46518035179600ec6b58ceb1b1e15d43208cd5111e075c2aa917a806b003c5e5814918d203dc4ca400380ae003c26c8bcb000605645b4815719d60c6c75e8c688007015c0078bcb0006035465140039a5a04dc675856b0192066471e813719d6066424e8d2d019213843f3830100060dec1c28034826f127400780b3015e) (ReplayFast.packedGroup 6 0x432c0a1813f24f631a4180802d004e335401f800f02e6005469480591796055c4158d2f0192140428185270aea34c40d180d906463494031800c81b348cc1c6819103bd03260d6813f005e00740a186af0c4e1c1479f85a70a860f5a00ac00319d600dc8658c69185e49ec66a8173035a04fc07380351a4e3bec6c38d31002a34aa01bc00319d606b401b8de518d2032425e8d2f02ae2f2a064cc2f000633ac0d680371bca31a401f8f4919aa05cc02b813d004e003c24e80d11a5201640648f5d1a5503260018ceb035a3794634803f1e9233540b9813d01ce00b400080c91a4a06846f58d1b00c70aac03140c9835a04f401382af071a21645d3869b0abd020e15884491ae500de61780351a4e015c01b808302da31a401f849d01a201b40018ceb167e2f2c02981571a5e12f425984b91a5234c41ca8f5d1a5601ec1d380c903ba349419681a9054201443de82711fed03260b68c2f18d200fc351800319d606b40008b3f05562514101844901920e3479f8e5d245d032669281a900c5020e634862d0602000c67581ad0002077c1c2838d1a4a105c96482f719aa05cc7248e331a3500de316849d000633ac02b80351a4e30bc59f804f0152020c03c807b1a3634ac76e8bcb006e03447fd8ff30df234cc7088233257a34a2054cbcb006e013c24e83a7074a34ac69489f71b35020e02781dd065902061d2803b097a0fc40a1807f8c1e362a02bc05702da30bc5e580371a3e01fc67c8bd91d4638fc3ef407f80ae00d4693807f1a560e9c02885b104320f54896883680ff015c0b68c2f006a349c5e580371a3e034420684311ff6011437c863d0c7e384469985b10466179c69485b51cfd015e01a8d27179630bc02b863d00fe0204651814918d22d9c56e84090b621182040c00319d600040d681e1010231a408784f30a86050c88e85ed0bd600b4013857c810303cc4ca407f80fe2f2a02bc0351a4e2f2c02b807f9a5e2da40ab933318d1015e00080351a4e2f2c0018ceb167e015c5ec83190b622b746348149194606b40f08577213e086202bc00319d600047558d31086a2f2c68f8c2f006e03443ef88f90de21bcc3aa879b08ae116c2b1807f03c60e1416a404581a24d7c0414035985e10441dc800319d62cfc01a804503ba015a022c00319d6003c5e58053082203440368b3f03ba349404082691e821bfc37b879b1016115c2b1863d0e1e01147038195035a1c0c6518b690542052413d8c69091a1af2022c2d7000633ac1348f410dea34940078b3f03a227ec05482a1055209ec69986bd1f8a272c0bf8c691a62011466a40a99a4a034403680010f7a008c0d281a11a62328c66a84470e1249ea040c00319d62cfc0ee8d25001e2f2c029841101a201b4000808102da3bd437a86ff0ede1e6c22b863d01b102060018ceb167e0774692800f1796014c20880d100da00048c380810f261e443cd87870dee3bd405480c901b30ba414a82ab05621ef40118d1b1a6606846988935068d03260ea80d100da2cfc2ce80c91a660aa401185491a6103264e5830d0aee1002054c00319d62cfc0ee8d251796014c0368e07268a06540d68ac319aa1c2c5b48173055231a4699848d0619020640584570ac618f45af40579a4a01dc03c807b19aa346c212834510b500d65e58c2f1a3e015c3ba8bcb1a3e30bc02b8411077200d403d842510bd015e20886f90f2a1f8c853876b04d209bc67c88911a6500d668f8bcb00a6104402183b900da000c6758e110dda1cec5ec824d006a31a40268057010234a405490cb098a12f483440a980a62cfc6518b6901521f746998ed90ece0e6c23784bb077e166c2a840a9834e049c69884b510550206634800319d60e7421983e315921d341df868b08ee12742c2811b21963edc0bd8ca30f9a33540cf87dd0559015e6348053005e039c07980f5194633540cf87dd1a663b64694839d08660f8c3a683bf0d16162c2cf82ac806b000c6758b3f02ae05246978ca3006a34a401d84bd223a00bc07f8d8b07e100d61ce874d077e12742cd91092239004688e8ca2801f10dc21a8d33139634c2001cbcb037e054c0ac835d18d234bc0798003001e12f43fd813f0b12030c1f9400f837e0564697830702a631a41ae80f301a634a401a8cd5001e004408e8477091e349c1ce8119008e30bc0b88335082234b2008c1b902da0304698819d01e6034c00881411972253a008cd2519aa0e540298b3f093a12cc25f90750021003e01a81bf02b234bc183800302a631a41ae80f3167e04fc259924b001e30bc03a80471522288c8f7915b0bd1003e66a83951a5205c4079813f093a003a01ac1bf02b234bc183839502a631a41ae80f3036634dc6178b4f1a5249ec24e80f3001f26546938f0b0ef61bdc77a8d2c800706fc0ac8d2f060e34c40ce815318d20d7407980d300a6000459f86710cd619bc0018c2f00da00dc01a830106360bdc69289951a4e015c69483950102003c66a80771ea649ec0b68405093a018c3248d2d04e222b2007cd31033a034c0b8800e8103030414a8acb1c2a12747088f0a801f056c69280371a62014c0078063001b346c150800c80c701b4130932104d234cc04082a90e69015e25e927b19aa05c41168862806b000c61781bf02b234bc1838d31033a054c634835d01e6034c1658e431e924b743fd80c119aa)))) (q (q (q (ReplayFast.packedGroup 6 0xd40bd81d303b6335406c8ca324ea432a06cc0f1033e2f2c065805300da000c69680d90e2203240978433086212744318d2881b32f2c00186e90e7d03260cf80030e221c743de8df51fea0a541b1830106f23492054c73f01963c8201bc49d006d01a606d80030e7e1bac37786f70e5e3fec0668346802f000400b829b1a661f0c69240558002102420881fd185d00d601a8003000201546938069179602a467584fd093a34b49a686e90ef21c443a68d29097a328c3208cd502f644a2054c0a9006a0472054cbcb01520154693800302da34b40648f23185d03260b681bf000206040c48cd5019201bc0cb831901b6000c0008bcb00a600f49a688570dd21bbc1c2872f039611443de8295058e0bb468f40c983e63b9a054c069006a1412034cd2f006a2ae481c8d2f006a0f7a02ac055006a48e202ac0551a52000c07980f519463354034849d0c82363c5e580031ad634b2034c03501e6328c02a8d2900d213f46974069894620aa02ac04f006a2cfc74183a507a610240348cd500aa289c01680f701e6328c054858f229a48d43498ae509f502a61d280031f4e0fc41f78ecd1a561274062842f0c821c4c3c383fd04ce1d0a051c74311a501a601a804f1d060e941e985ff00ee03d4511891300ab00d40278e83074a0f4c2ff8b3f1ae900d600188cd00aa34a405483a51a5a2f2c01a8d2f00d2328c00180010ad615946758d31089606c41f6849d014633543208d8f0dde1cfc617818303c102a601a8fa8813f000c9a686f30f361bbc3d484ef0ea612744314069806a34bc69680551a5201a46988565013d01a677d8fa880ab01a424e80351a5e34b421983dd0006000440f8055194613542ab8553018e0a541a18ceb1796035c5bf8cd5014705ec86c4055806a3ea4027881f00d234bc6968001013e15ac2b28ceb1a6206c402a8ebd0aa630bc0f380a9018e0db4196409f80062332034c03500c734bc4158037893e128c6988b19194500d66968003006e102401a8b74806f34b42478d2708ee000c4668bcb007a4d3437486eb0e221dcc56483bd078234a4009839f0b3634ac0498d872682236424e84bd1a6214e40978ca2806b123c69380030002104461781ff008e026484388c28007000c69640158a0a14bc4c2400d823a046407c849280072f2c00a8035001a000c6758001006e07842bb85291a5e07f446e4037806a00340018ceb035e06b40648ca303c605241c98cc318d1005601a80151a5210cc006800319d6000403185630192077c01b8bcb013e01a40008035000633ac03180c903be00dc04f80a3070a2cfc00682690d7a3b4c1438d1f17b2398c3b640c9802a34a40018ceb035a328c0d88d31095600d45e58b69029231a408e84f3105500de0318563006a00546948433001a000c67581d51796035c01b80699b8209648ca8c6908120074025814908aa349c6518795073a04fc708849d07c100de59f800d1796035c1c280151a5210cc02c8ed30d7a33e41408287006d018e0018ceb000200d40f081ad1946003459f8bcb029231a40ff88271b8100d600a8d2908660164006800319d6000459f816d030605f40c38c6919aa03ac5e5814902ae328c69781ad006a079c03180571a4e0e7403480c907c212740a1860f064a126427f40c98ef6020638f815e80d3061c03481ad00721af479f8081093a12fc259822917b201242d78ed31da10206462813e80d306b472a84b905b603fc0ec862280c7000c6758001035a079c0d181a11a62349472a84b905b60dbc07f862280af0e145e580d7167e1af402580011cea108467c902d1f8e0a0401bcd1f17b24bc468d4035801a000c675818318d22f2c0ab8d2f01ae05f466a8187002a34a4219805900022cfc2ba8d310d7a068c01a8d27009639d42108fc701321db468f82810dda219468d4035801a000c675817d19aa060c6348bcb02ae34bc2ba8d310346158c0a48ca3035a00e400a80eb00de34a401a80370f4e34aa01bc00319d600340c38b3f0d7a2f2c06b818318d205f466a80eb02da0054694843300b2107488c82271a362f646f581dd1a4900d61ce80d7086601a473c906715e21bcc14a840b1ec21e6c3e58d2b08b611243098d32802b00340018ceb167e2f2c00a803518d207fc6e08603006e01560238e4a806f2da48b88dc1008e060c0ff8ea71d6100d65e5800319d605240ab8ca31a5e06b425e927b167e050c3078d871e0a112c28e4015801a000c6758b3f002a31a40a48157194634bc0d68080802b42340ff400d967e00d4693800d194600540618bcb16d20524634848f006e0e9459e8d9307de163c91a8994806f00d4693800d1946000c6758015035606c469880c3185e34a425580371a560e9c810882a806f10344164015801a00545b48bca802b015c0068ca300aa30bc068800319d6000459f8bcb029231a40ee8d25002a077c1bf8b0b02da06142ba8cd50d7a34c40788036802b2cfc0018ceb006a349c02b800d19462f2c0a48c6903ba123c02780151f1e048a00ac057000633ac0068ca3167e000401a8d271796052463481dd1a4a069402a8c2f01a207840b6817b1f8a335407880151a6200de21a8deb1a360aac13d8262802b03440368001222a34a42198deb1a360aac41e80bd1a6634ac15487351ff5003602b80351a4e30bc068800319d6000459f81ad006e) (ReplayFast.packedGroup 6 0x3c2a009c023000e31a40018045185e004c6c38d291a5a0024068817502e633ac66a8bcb10461ba40338ca3087e0332033c0fb2239011602580010832025c81683a707a6274c3184023808a008c698404580ce0114617841d083609fa033c06700424762033d2e31a4e14340038c6900ce33540758045185e34bc0018001167e025c0b68ee10e1a1c740358ceb030e02fc968815f033e06846518d251e023ada035c00718d234bc0338cd501d6065c1178d2c80cf0334011cd2d07ee2f2c06b802280cb33540b98008808b001c6348179001100fe0038c6902ea0022011cd2f1a56001c6348bcb0072000c6968565086a397c47286e90ef200fc0118d2708f61cdc04f8d28807f07a43bc84350aca34ac22284491a5234cc24f84410c2214f2011cd2f1a5a15945e584350006001c63480391cbe1bcc3cd845508121ba4388873919461bbc3d488e50c7a01ec02980011f3e008c0638295112a335407d83d1239e02145468d290082127c2784023800e31a40d681b300ce33aa00cce951cbd00260048d1f179601ac00c8051000616c43f9826904de22a2004c0f104d22f2c035801900a2001c634806501d6335403b80e91946002407380451a5a034401f8003000202a439f840d0dda34ac4e4851103ea34c468d8435004633ac04182eb1a6634940d480708033011400c80f19796000c3f9401984d201f40008019244e09c2042c409063202141e88d8708a6014424e804109e102161d390b280cb2f2c69680d1000e31a401f807d0006208c03287f280d734b40018d271e462f2a034c03709f9011631e8d2d000e31a401f80691a561034218804480d301ac697863d1a5a001c634803f000601a46988565086a03c2034c06b1a5e34b40428ceb0ad601a45e54085979601ec001873f0a22021466a40f191ca2f2a06ec43308220112035c63d1a5a001c634803f00062f2c7918d270e7e02a437486f3081a1c743cd8d2b00f6004c6c38d2900d634c42888cd50e560214675406b8006202421f8ceb1946447407d806a81b3001c6348003093a12f450b8ca280332f2c67c80031a3e2f6467e4013893a001c634800300264d0425e8d311946069c0809270802734b45e580d11a5210cc0038c69007e12740018d6b1cbe1c8c374877907c2004c06c8ca3097234c40118ceb003233540d1905a8047001c63481750ad201a200cc49d1a520344001800718d200fc72f84330dd21de41f0801301b2328c0d984b91a6212cc02c806d00f600047a480dd0892031c00c82950046349206ecd290866000c0038c69007e034472f86e900b201b469980dd1a4a0aa401140dd8006001c634803f01a2397c379879b0dda2cfc0ee8f011a3e169c06e9057012614e446c40d9800635ac6c78641216a3354066c5111a6102160038c6902e603ac37486eb0e3a1bdc0af800718d205cc00081a3034234c46928447109e2164078406b81a2001c6348cd502e603ac01f800317961fcc72f80658dd6377408840379a5a00dc1d28d871a56018c1f6844b1a6201cc8d88d33085e48642da8bcb01ae001c634803900a6158c0018001167e1ee4066831f0f5634943ca87930dda1bdc0328bd9010a01ac6174085800e31a404290ab04d23cbc67540cd806e1ee469683a51b0e34ac03191b11a6648641f682cf018a000459f863d0c7e347c03580cd07a201042ee892c819b14a409a842880d70e940258fe71ad20f4a031c409081a0f4c0258c2e801f0e941f6844b1a62030c90c8b3f1a5e20ac250800f194501560038c69000606ec0d881b7194633ac66a816f062100de69385631a5a000c5e58863006b4d347388752801f172c2e08aca800f001c02a80d91f520472003c0350a3e34b40038d2901b2000c000800f0f2a1bb401b8d2b00c603dc6174063883207f2007c0071a52003c0318433006a158c5e580d708aa102494e406381b2048201bc0551a5e384401b92bc801f003c694805500c5003e2448055006a151c424857e800f2f2c6968007185e0e9402a80d9006a003c2068d2b088a0a941f6400f80061cfc379879b0dde1cbc37586f7019600d42b18455086a10dc2188d311a6634ac288807b1126335468f80cd001e33aa003c0d9000600048d581fd083210246968d2b08622f2c06b81230f2a1e4c376878720f6397c0358cf9000e238413e83fb0466254a091c0d91a5a00040fe80350ac6035c07c41019b1e1bbc07bc73f1795015606c8035167e040409180551a4e013c24783a5144e3a0c94e80f70a5217fc214913f0b1e453202acd2d02022f2c02a8435086234c49a08d2a824700d400080d903fa14a48d58101024613cc24784a88247036408e4101806a2f2c2b180031a5234b421980d700aa349c24781010812220422a85b50f2a1bb439f907b185e33e421085290b623b9c2f4410180aa349c06b80d9006a158c00180011ece4a7461783a70e7e34ac379840d2611015606c80350ac6000c02a934d1ce2202a06cc0350ac6000c0b680d9185e060c0c08ceb19aa065c0808d271a5a036c0e5811b8e5a1bb4082d34d179504065e580d9185e060c675818119aa065c01a8563000605b469680db03961cb43768001167e41ec67c8e75245103e620484190962115206cc03502da158c5e580d919d634b4034c0cb00061cfc03486ef1a621cbc4cb40f19a3618cc68f40d982da)) (q (ReplayFast.packedGroup 6 0x1c437b8295053a349468d8d1f071a0b94134827912aa30ba00cc0191a5a000c69780231a62159446640239a5a008c4158019002e0e940098ceb001234ac0038003000206c426088c703c2482c0314023905600645e58d2d01ae00246958017046634cc21e800718d200e40098ceb0006000420480231a5e397c379879b0ed6115468f85651a6206c422589450145008e5e58d2d01ae0024695843d000e31a40298017002633ac03980030002445425e8d311946036407481a71c123fbc7078071052a0a746928d1b1a3e0e3442782e5004a079200cc01704660e940048003167e006490c803707da003c2e585c1090a031433988eb0cca1d0a00cc0091e89005e00b8d29001234ac0038c69000634b45e5803901ae006200bc01319d6005c0d680010046078424e801319d6005c0d68b3f0286183c004927b250d008e24e801319d6005c0d6800718d2000c0b68bcb007200d488e801100ce03fc0a18cd5004615d46988d2d0346035c9444023802633ac000802303cd00d6697849d002633ac00b81ad000e2cfc0a1860f0d2e482c1f3402383b21b7200bcbcb002e001c6348039001234ac69480031a5a035c72f86e90ede1d8200bcca31a5a10240048d2b002633ac206840b185e349c02586b90cc205b40c38cd5002e035c5e54017833e001c63480e9002e02043894017833e001c63480e9001234ac694843900b2004c6758073000642d469881b1179600e472f805701921ba2009c0030002004c0ce8d2d007e036c2b48c2f002e349c01184091ece05b40e580450e59008e46080131a5a15a406d80091a5610ec0ce8073000e31a4001802302ee379a011c023194600d4022c6ed1a5a036c0038c690006341c5e54035807e30bc00b8d27009601d40098d2d0ad2036c0ce8533001234ac0038c690006000439687950396073c3d5816d02de0b1c04a88fd19aa347c13c828301f60c2c839851480470a540098d2d0ad2036c0ce80030002008c68f80450c7a015469980351c121cb46f181ce806b001c63480e9002e349c00980030069015601f8c2f002e349c0258b3f0546346c8469018808b001c63480e9002e349c01f8c2f002634b42b480db001234ac21d819d000611643ca87990f2e38243d9872f028e04b485a81cb039e12741808d2902da0e141b08f6924324334692844d174e16d469987430d7e1872011c00718d203a400b8d27002634b42b480db001234ac21d819d00e6000c11d8d33004611643ca8e09006b051c85a849d129634a2011c00718d203a400b8d27002634b42b480db033a000c16381cf04661cb46948e092169005e0098d2d0ad20024695800300d1004e0048d2b002610c46964013806a34cc00b8d250336004c6978d31001234ac039800718d200045e5803901a61da401186ef05421cbc41e80550ad634b2011c053004500d600b8d250552066c0098d2f001234ac039800718d22f2c029803901a6008e6e68768802f004c6978d31001234ac0038c6900060004696803f01b615ac61780750f8634cc5e58039006a1da44728d270dd21bcc31f804b0e8e1e6c68f80f90132406417782691a3633e40f787008027000c0038c691a622f2c01c80d31cbe1bcc3cd86e90e3a1c443768045001234ac0118d29087201640398d2d007e30bc0258013194603a40cc812d0f7a005c0db81bd19aa34941b18eba802734c4022803f185e012c03a8d2d002620ac0118d29001234ac21c83a10006001c6348bcb0072034c72f86e90ef20f8c34586f30f361bb402c84d900e6000459f81bb002e065c06a819b19aa349407d8fcf0f860c8c6998e7d0b6e00cc0f586d501da03bc32e8462802f01d40048d2b08720e843bc83e300b201cc00087bd052a005c0638d1f089e34cc03886131a3601b422b4045801234ac0118d2908720e8469380450f2601941f1805900e634b406d898f00d61c0c0cb8199064101ae31e85b5052a184c699844f0c6901a601a8bca80cb1dec022c0091a5634b43c38ff08027008c69480091a56001c634849d09724af40098ca28047001c25a911508960fb41d78023211600da011c0231f9a34b402284b50a05011600185df16e9008e25a844b07da001c3a58068802736440a34009979634b40098d2700460024675800718d2000c9a686e90e3a14443958cd4804700246758d2d01b6001c63480031a6206742b48e9f0006004c08d8d26801334b4022806b0006004c6938bcb269a1bcc3cd86e90ef21bb406b8053008a00246178023000204c40328ca3223a019c0d68143003a33540378077034606846988d25088e02f41ba902680ef10cc03d80011c2a0a5406384491a6601c4309829d1a360cdc68f806d88124062032c433008a004400180131a4e2f2c9a686e90e221bb406b8053000242d46988511017a335414a806f033e3852008c00718d2039c0748010808b004c6938003008a1ba40824045893a004c69380230ef21c443a68d29096a03646984009808a127403e806d0046001c634800300022f2c065800902e633540328445075a12d425e89511a62328c14a80e9034e1df42218ed91a6501965e5849d0026349c011800718d2000c69488230dd21de43888f0b014a0e549388882808b001c634806500ce328c2888d31000e31a407480131a4e000c696804500d7361c6944045886642d4255871b0f06) (ReplayFast.packedGroup 6 0x47bc06c40d58712035416680e481ab0e2406b8ff901a903a6074852501f236f434a85dd067603b41cb80f71c9a3b9c3028287032603cc236836881e70b042ee83eb0b8e27ec0db80f281f3177419d80ed00ca3fe406c40f78a4a47c2074c5dd01ed019607685dd067600046de867500ca03ec1cb80e9058203e478d82d30fde03dc07940fb81d2375a07cc0011b7a3d2403280ed0d2a177419d867505820e24074813d1e362ec494785d9098a03dc07987db1daa062a07bc20d162d03ce58a80f3162e03dc0aa815903da2d5207bc3d119be339c6708ce50d820ae2079c3d11a2e0ae468a406581da1a542ee8dbd0cea19b42c1866f0b82170c48f921f0a16442458a8b17041a443c04f87c90e8a0d2407882c104a2054c0ac8a5d130e0192078c99102aa02f2076c5dd067600046de8675071e07440ed80ed1d6e379407591090b86264405e8b15162e04340ab820d0d562f12076c9bd000236f41c5881d03ae07441c786950bba19d423684d30ce6210405f83eb0b8e173c30280c701da097417d40ef97922f1431f8bba81db0afc2ec40eb9d6e03a607e914c815302a44c840dd905636f434a80e90cea179c209884108da0372074c83f0bcd039e50583190bba2c5c07380e90a16177419d83d1100e21a412f8d5a81d32804073ca0d0bba19d4664865704e6267a069c82b01a616d42f3846d107e16d434a85e71b7a19d4209884101bb169441a80bf243e04f47cd8ba081b3053c58a40d787160e240c9818b1b963f0a06ac293096e0a2a069c5251d8a2d0200cced91ef1000e07987f52469000656a858d1b7a018400080031b7a00644f140ad86ca27ba050d1091ff100060688dbd0b1a0004001406b87e20fcc01882448007163406b8ac51b7a40e46c0858d01a60354056800315a61ad43338669149220ac035836514c101ae36387a110262acc3ab851316f1000e06a835501aa0d24001858d12f9000e06a858d1b7a000c06b80d500d6035406c820d01a645943ac87c5177e16346c080dd01ce138c47980d501b2083406981ed102645943ad87a30eb21f145df80e71f7602b42c686c706b602847d489d8814319d40508d7e81cf163481c8af481bb344488480d318fe013405686b50cd241a206cc0ad01ae034c2c68d8120722bdc5798afb1f5215bc57540ad815a03542c68ae6815b19d406c80dd015a45741ec8cc9023902b606e80d701b2034c2c68d81207236f43668831028202b446f88f311de15bc47440dd81b236f406b80d32072178406e86cd1b4205041ef80ad16ea322a06ecb4d0d9a4a9206cc0d901b7148459640d981b216346c088330bfa028416f898c81b3163406b85e70baa365484340d78a1603542c6827681ab163450540d38b1a03540698a0a81ab035c069858d0cea096c06a8cc915cd035606b80d30b1a035456d810d11b5035606b80d30b1a096c28580d52072036406d88df11e223bc47184db1aad036e0868aef14e6114c2718d5681b317841ef83d111a2043457585fb1aa1035e0838f9e81ab034c35a81070cd2163481c8a2b01aa2b8c905835712ad035681c858d01a628ac08688e881a7034c2c68dbd00030184000822b15a9034e6de89e301a336f43ea40699b7a177c16f80691321033658a84e51055032e065907d17b9032e4f88a1e815302f421380a902962872064ccb502922f7205eca97171209341258c58801300245d68247175502a6213907c814b0f742de40a388ca0da204fcce3175e055c6284099a11e1e3c7ca400d87922c8c406804d001902162958f3681071c644bd862b018d0036006849a81033b04197407f97e633140a4806480fb440438a403f81fa00fa03dc5230ae101e634f82b680ef1a8c102407380f22082038c46f076101be29181688087010c06e406d8662371a035c34914b901a68808d610e79005600a81e280cf08342d1903d05fd019663e86b31915018e10687c11f790186885806080b344ac02c929303b62a5202cc54b0a3e2cb402c878500c6019c28a8065018611240b592930da200b400e8661071a3b04884828a80cb1e1403280678a3e06d441340658a3e152c02c80630a2a101c017854d02d5018e334847517861b3a02cc54b0a3e4b7c28c83cf08e635b445840578c1614d202acd81071644d2029c853121501161098a94807f0c3c0a0403b808221aa01cc677074500de4d8896512b6083c4b8403592c6264c4ef8209146500462eb8010804b119c4ee4023821604244f340198456000200bc2df0bfa0dbc46588530d3a18ac7bd81b108d21832009cf4925ea479428b4011913e22ac1048898801f15845ec4009975233341258cd0800f20fc0494003869228fa000cd2d001234ac0008d271796000c9a686e90ede3fc2000c017000212740078017074a000424e83ed236248640098ceb167e0044003803b00fe08c2003c017089634c45e58d2d01ae34cc21785b500a6002469580730006328c0d380071a3e18fc14e831f1a12380c69286bf06020caa003c017089634c465181a71796035c69980c3018a014c0098ceb001234ac039800718d2000c00c86e90dda1c4470788291a4a0c0480540199796035c0038c690006341a000c00718d22f2c0298017002633ac0048d2b00e6000c00082331a6610f469680d71056006488a84bd1a62328c06c80e9034e1c4c7048fef1c1e))) (q (q (ReplayFast.packedGroup 6 0x142ee8b1680cf48d408c40059b7a000c34980a50bba01940338099013e043c0328003014a0264349820d00ce07b43a0825105920b046de85dd013e047449c8b830432442484c8b8d0146180c05480dd171e00144568b92815336f434985dd00ce026404f811d041a07b43a082510b8e2e5c31f8b928147019c6de86930bba026404f811d127208345c1909901622e3204fc20d013e041c05187f103da171c3a08251058203ba04fc4651272423c7ca849707724bcc02885a3243e2f143e485c70e8a2f2431f82508133177c18c4067841a36f400086931272177433a8b15015e02a4232908f1f2a026497983b9243e0fac2e785c11022025417880eb00ce054c04f40a9841a36f40878ac1015102f610680b10b46019c3e3865b05e61e8c2408a4481630d5c08940af841a24e4083811d014611941f5881105e202a617f87590f8a453c49940a580ca1dda04ac14f071e02a203ec0bd1ac20904121807d1d6a007c5584063800a08640318c5918ca318c4a68c5f18c23e2c3a4406391ea26c41158c4e80130d94362400380ca20ac00181070012025403185b100a2086419485e6812b00240838049012a16c428d9104812b041c031cf95021d008e4518023124e04344834009812a041c34a80011b7a0024060806305820e2407082df05ae09e4052825b0206222c99186b70c121fdc12486850c861fb43f487cf1aca47ec7d5833f0fc102964b788fd1f29018e00481070d2a36f4031810f12de3e5447e80af027a03f4069406381821a540048095020e36f405880a904b6229c45b822b05e61a3405287cd0fa6018c3728887060a18044768b2d06b616cc1cb841f0d71029634a81070162096c6de80950152229c45b868d05e608ac052839706b60c143af8063110e178408191fb1115029634a8009020e02c412d80c101be02942f3860111da03e459640a58bfa178407980a5110d03060048095020e36f406a899101da227406080e701ae07ea076cf95211e20ba06bc0d71139039e8ca801d1d6d035e0aa922081ab041c44b908f021d03160a7887c80132a5400487270bce180406292910bce36f401685931e3604f40618d7722b6043a062c001020e0e3c0a784828013002445e87270bcd002604a8107001202a443e40c181524882004cdbd012a002408380c1005a0992060c0d51629002604a8695000236f406080c50012039c08386951322034c44e8b6f0692055c45340d388e200bc00e80d31f2900267a48b151322055c0048b6f1d32085206aceb701e207ea062c67101fa3e6c06b921e8183041c34a80b1113a30c414c814b244102c623287651f29025608380011b7a358488182412202090c885801f005a00c405880c1018a025409e807d206a22742dd8b14800701946de80031ac2090488082432216007c0588095019701f454a40b9933626741b289a8812b025475a8096800720ac34a80651b7a19d400180b9019603dc07680fb243e134c07e80d481f7238423880dd9b7a00040738dbd0d2a037433a84d5162a053c06f857281ef032c6de80010d2a037405e838f01ee487c33680d9017a36f409e80c101f60b7c54a40fb81c2179c1748b2d0c0203e647e85b281ef0384000838f00ea36f434a80dd003a11c404a84cd05be0b5c0c68d79162a2b3c62b8b9702b23232065cdbd0d2a2ca433a80cb01f600b42cc80f6819736f4000869501ba032c07c838f0cea03ec238927d01ee13347a485a70b4a278435e85091ed622ec49e40fb88da487a07ccdbd000220741c7869501ba2ca433a80e90bc216a407b8213158604f406c40f788e223fa074c21905be179a065cdbd0d2a037433a80bd019603b407980f709aa133433880e881ef1a540768dbd01ba03e407d8f6d01ed03ee34a85a91b7a2ca433a904d051e0e5c10982b5037a29b41c140f99b7a442407bcf1b01b103ce34a8dbd0cea15cc40b40ed8b5e3e9410c40e98cea1a546de800101aa11c4073ceb71bae0e5a06ac815243d032e06e80bd015e032c09e847101fa2052065c0bd000a134c338846501aa2c54065824b171a2e3c5ca8f8b172503562d88f02817320ac34a80651b7a02e4092811d07de49742328b86817320ac06a80b881af493409e40d59b7a3d247d384c50992147205cc82b00ca02e400180011b7a03540a7838b071e1ccc05e80cb04962df418180d700924654366881881af3e9c5c88b8d000a103c2128a4281ab01940018dbd114e0d5c3a440b98d2a00046de86751aee0e9405c80c30896035406b813d09a211943dc80bd01cb0e3c06c40d788e2134407e8b13220d0356438804f0445000e415869500ca19d406a80e5074a035c001930481af00046de80d681cb000434a8dbd01ba035e5c28c73162a05640a88c53187a0e3c75b80bd0b62441a06ac82b0d2a01946de80d5162a035c06ec0a30239035e34a80011b7a19d46358b8518e631c4636815902a23e2c6298c3d000a0e3c40b8eb701be02f42b985af221103567d38b1501aa0fbc92e80c301ae04746f292e481af31ac5c28c7318e231bc63a85650f4d03560178125170a31cc0ac815118a63adc61e40d394be169c24b40bf841a0eec17f87590eb61f1417e406580ca177c069882480cb034c41580e701ba01943508b0c80cb02fc2ee867500ca181442040658bba03b407480650002393419d8dbd01aa) (ReplayFast.packedGroup 6 0x177456a8dbd0cea003c88482190282008c14482ef0db62dd44208819029d008e58a8003093a36f400985dd001e44240a0802d000a003400883d107be008c5d28b73172a04a4525810d13c9003e001849d000a36f400791e51f9e05040a192f5005e030c528400f8002004456a800d00061274007838f01b200b6001849d001a004400983df0bba001456a8dbd023a028401a8183031247bc0238ee7005a3f1c5b28990806b00dc01a8b14806f004400985dd0142000c24e800d07be047400283d10d262b546de867525da170c91a8b17007a047c32a801f05160b5c11e40358002004400985dd0142000c24e8dbd25ba001400683d107be2b54007838f171602645b98a4280270044006800515aa000c0008dbd00261ac401a803714e62c5423f879d0eba291c562868f05e60d7a01bc013063200dc6de800100062b54002800d0022004c3588035093a0f7c58a82f30d1e1274094804304560c243af876325ae1f448fd8ab4808713745598cc5021a4b7464540379b7a00040018005001a004400986b101a200d624e83df140e282c4f188a702520c6424e91c9079a331456c8a1280472b54000814f071e287a00cc20d2369004e2f08011000a0f44008800515aa000c24e8dbd00263f3c96e8141046201945e8802d003a00bc216809d021e09041f880628027000c24e800d00220f7c56a8dbd0032229c0099101221203a47fc8a1f00462e92009c8a700061274006801107be2b546de80690026327c011c12913c50066001849d001a00441ef863d15aa36f433a80232202442410c851b01d23fe400c86db162a027c0a78a1f02da3f045bd8bef00862fb2011c003093a003400883df15aa36f4034849d07be2c5458b8655193e04a40a640119f52004401185ad1e71008e6de8037000a008c97680350022006c776824116ca177c79c86050516023c0c184e9241500de0088037000a177400d849525e63bb400086b11b7a0bec4fe4037806a00446de8003093a14bc48e8ad524320af479c864d068100d601a80110b5e3ce201acfa90a36001456840118022059a011d10b1c62177477640118a420042006c00d0a4e15e4285800d0a4e00460028399163500362858003093a36f4006823125ea15fa006c10f1b7a000c56a8005001a177458a811d162e02f44f184a5140500360028003093a36f40068d8707e601ac90c83f10166008404b8b15023a1274153400d885a000408e800515aa36f40068b15021e053c1c7881900fa0962006c11d000a36f400691cf04822c54000800515aa1a1c04a400d8002047456a8dbd162a0044000811d15aa000c6de9101029e0034373838f148a137c04f401181960252006c02304b608ac0948cad1952329c60b8f8b1955001600690c1006a000400888a71b7a000c24e800d0a5202bc0a7838f15aa1b3405486750026001201ac6cd001a02a40008529006a04744068dbd000612740578011114e2b5433a8013090e0e3c002cf1113c604a40028c9a806b36f4001849d001a14a405786cd015200444538ad503b6121c8608013831e267a006c003093a00046de801325ea00444538a0709c61b3456a800d029e0e2c1c787330a463b9c50685ff043200dc04a80c925da1d4401a8055246202e4227844704d630fc2f74055903a1a4430f403596c2029c12185c91b61003600685310a5a0472006c035107e003408e4035806a1b3410c8003093a36f400992f50022281c4538ad5024a21c405280b0806b00445038003093a36f400992f50069004e0018011114e281c271849d1b7a148c00980a3107e47fc5068055006b001c3668011114e000c6de8035133a266c2e689a8806b1b3410c80030022229c2718ad51b7a030424389b1006a082c09484ad13e5030636680010022229c56a8dbd071e37044c892ed13ad015600086cd043200444538ad5000636f40a78037012a0e2c1c7805501924bb439987510172095416489f8814700042918dbd000612740098011114e281c27186cd15aa059c08e814f1dce46a41c58b611b2a01542ff8637043200dc051889d0416221a058c4e3090e23d44d881c5133100463668a950a160042057c23125ea15ea054d0c10431028e6328d170fed004636680110152028c56a8003093a0f7c05780b10182043c63240c18412227463d824d172902c605480110d9a000c24e80011b7a0e3c05885df1586050c06240b181521b3400080a3002202bc56a8dbd221602c404a8b14816336f4001849d0286151456140af800612740008dbd1eda05040728003093a08642ee8dbd22023db40a080af15a900fe8f2803f0ce502be1ef809f962a043c50f8b9480231b3458a800115aa028c41f8dbd000602a4298849d123a027c0088219021a29cc2718c9f24da47fc094838f135e1e345264011841208341998010813f086424e809f07be3192054c0a3023a20fc05785310006127456a83df053e1944054803c815f04747fc8f6d10ee4422054c20906cd029656a8003093a00046de838f16c2365411e83ed0579028e29686511619027e10689a2807b34540008003093a36f496e8c9f02da2b541c28bc7007a4c1c671838b071e060c0bd8d13132234346168cd325da0574681409982522e2c5d2406582822f4400e8908806f08646248c65025200da001cad500ca000c893400586320b244cf40038006)) (q (ReplayFast.packedGroup 6 0xfc1a8869d0c5619c445f82f906de443416c813f013e2b52021c5f90076071c001803315ca19c433b85db0d3a18ac45f803f007a0d4456a82e3132100fe824807314324a0201ec62b018e299c465927880770ddc2ad91768073264456a40378066071c00184fe806b01348d740338bf23ce454a40158cee0082006c015006600345a040338d5a00cc54e80350a9e1ab426c808500a500d671780330d5a00d427588b4806b38bc5128e2f154200ce01991330d5900ce717812b14761ab2018c0ad1425002e087800a805f261c52e402d841a2b52015d1c9141d00961dd820d017e196432d85a122b2135a010c5231d71007e2e8855d018d007602f840680371e8c8ba4015819a1ab2009c523104d004634d800d08ca19e400889751f0e2c146c4806e80232b843c5400f8bfa0b7c3699086801b003c10380db0022003435184650cf221d46c480130e2e0144026919b00923e5499486bb002a17b416f8df111ce026c7bd401589b2160c49d8f7506a5004e232867901b61a8c777800f81b600445f88013001a119433c8fdd001e036c008801505220a3400e8ae10036191c994401d85be17b200acb530026003443a85c308ca19e436b80db002200542e9801d05563b04351832f064e04ec87c8020803b0044149808f0122007200ac6a302720202009c0db002217a2007c00f0bfa036c00885ec801f004c012801f001e00ac016800d10ea036c2cc83eb08ca19e45a98033022a03d4351801508ca14b41e58423096a4582016c01f001a21d401286790b2e41e43fa402b803e1a8c232867920f2134a012c00d003e1a8c33c907900e1003e5a9800d0d46119424784d312060e9492e84650cf221d452a8621001d005600a82ba803f007c08b813916a6036c008800d08ca19e452a85e8803f24ac009c01f0025006e253893a8027011c58140118022180400984f5001a119443a80390b562d4c1594011803625bc00984f508ca233c006802500221a8c33c8e7d1d8a4c3c05b89c704062c9c69c4025801e046200dc01309ea003435184650cf21aec296852f092221d473e801b0dae1fe424b401b8b3218bc00ac01f0be1004e27a800d08ca46cc1ed83cb1f2a1aec43a887103f20aea006c0150c023ce4006801306f9005600a8013001a0be417b846509ea00ac8348f94802b004c00a80248027003417c82f70036004a012c2f7003a081c10e802b09b200c42354021867a3dec2f6401b8a5a180c215802f215200cc08c83ad1ea1004e00682f905ee19bc2968603085600bc0198403076d003600982f705f2003403a8033074a008400982f705f2003403a80330442146c1e185ed05c2175404b40158baa17b2006c6a3001a119400982f705f2005401983a509a60c3c012802d1b8e17b200ac02d05ee0be40068015003500b617b86010b622c0a012c2f70dfa16c417b86fd0026087200ac4650a5a180c0129353208a2c0a006c6790916004c27a800d091e064c17b8015005a1af2018c34b1ade246a016c2f7199d005658186030039004e00682f7005e013c028804b0ff200ac35d84f503260072006c02d05ee0034017802b09ea1c5c3378b2b0bfa1fe401886fd009a005416f80128063011c043808f002a2d843328252805b0bdc006802d005f1194301809102c60134581402d801a0bdc01584f50cde2cac2f6402b88ca233c35d852f0ff23e546ce82ba801b0be417b802b0066003469f812503b644aa006c00d005a078c3008ae1101e00bc19d833c805f371c006802d0bfa00ac82f860108ca19e401780310c6e178c17b82f900660fa418e859480630be417b866f0d461b2c36786351e0201e2017c02d0c020bdc332800d0056417c0d887cb10da4d42016c00d1e72078a006cae105ee00340168f3916c2199410e8afe805b17f4006802c80270bdc35184650cf23ce44738b6120e900360158ae105f219bc30089d3044216cc40c8013071e2d8400640138cde180401582f9044216cc57089d310320bdc036867910fe038c16f8573002601e42f5402b816a00ac017860113a6381c2c0402f8056089443c802d80da17b2015c02b15c234fc17a8527165a34e2010c6a308ca13d41d58dc6803b129c235401382760c6c18780ba801f00bc0078b3d25e60ecc33c81390d4649f429682d108e20be46c5400f8cee007409c86a311ae23b40334003801e1c6434e8013000646e42aa89672565000e009800f00420ed401a8003006200b433b85a9247e0112010c02d0bb6004c2fc86770042193c2d4831700ed0086001800f005a25ec38c885121763db401090408063004c34e92b30bc2000c38c862b12f600c400181c1225500d62c883b680630c4c433833c805b003c2f0804123d9008e11f902916ed0086965816a8027000c2ed871907de00c401085f90efe16442d98217165a005c4bd88510106193c9908fc30112242a007c0030106003c045808d1529003e2fc82370cee000c2d383c510e50036332828e800b16741a84003800602ac2fc8677000a0dbc886885310f220fc78a8573072d0016001883f1215000e00185e110f2412401d400390762152000c0130d26003c2e18dbd00020b4c01685df000a00342ee801107a2000c24e83df0cea024c58a8319162e00fc0a7807f07160e3c355873310960eec40d400f805a004c2ef8005001a000c24e801107be) (q (ReplayFast.packedGroup 5 0x45b2001d1ed0006017400687fd0f82166c049865715ae00b45df4005800a000c8f6805d001a1ff43e0884710de19f440186e30fae2d044ea8a0104da4abc2ea8318800b000c8f688470b0e19f474e8ad48007211c8b691ed00162d0458b88772256001400183191c7638bc40186e323a200bc1a4800f8056281a005cb1723da071c18c800f141a0d341a88a95000a002a007cb17038e0c641a48a63069a0d548f691a3152a00140ed915513a1002e0ed8358800f2f846a24005800e0044002821b1529001600880050aaa14cc0058059001e005c02e868112e611f471681bf1ef61b247bc401180164c0a007ca95000f484c002855b0ab2002c352800713f62c440eb89cf018e007c11c862b0bc9001e005800702c9001600780130016214c02e80110cd2197c33d869b0d32033435387fd06961f5c292922d213e0fdc1a480048023003c009801110a6017400586cf0d96181c1a58525003a308c00a401d8c0e01642ae84491eae18a433f80cd0d4e200c1a483c6802b149402e800b00b2273c0eb8089109a041c1a48a5d147a29ac34182f30d521ff440187570dc60bfc0f882070e4e2a1a008c523104e016c008400f8026214c02e800b1086003c29188270023198c32f807b0a2e1b3c36589cf05ba3f5c0999136801f214c02e800b13d21a0c02c8a070696004450d84e70d4e00540078a28802b1ff43cf8a1b09ce1afc15c8da280232834009885300ba002c33c821b0e4a004450783f7019a1ffc51886990aba0072009c00b10a601744d1400b8cee004c00585af1081002e00580590d4a1414005811d0026081c02c86770d4a00540108023004e2a540018c7f0672003434e88530ffa201429985070b521d5c3dd867308fa2c54178856d0bee0bfc3c08453121d009e005810e804701648994021965a2a52009c67700420102005c00b16b20102007c0cf12e9002e8ce8521165a16bc2d88f3926362882002ca87150620e4542400380062d3410d85e1038e04740054003969a000c10d81c7071600141988313023a2ed458a4003969a3dec300800305be071c6ca8b610c9e176c31d40058bc20ce2001c003000a178427640058cee004c5a6821b06e2000c2f080050672003a002cec11bde3502001c0170bc200dc0018035000a3db42ed862b2052093c1a84005838e000c315803315ca176c01a802700761a7433b800506a2214c01185a70ce6141c8284023804600e2002c5f9007a02cc00240278052009c824823f049e4a0403940358cee071c00185db0d3a18ac33888bf007600cc57285f9007e00f405980050d3a071c00185db008619dc3388035007600cc572862b117e) (ReplayFast.packedGroup 4 0x22da00049678002800344ac0018001000a00343008603141a2aac58b8ad5000e13e455a80091629001e00186bb001a3b1418c8601162e0014301800b15aa28341068aab00022b1c22986b31a1e0a145b18006801b001420a4009821a0092002c6bb0006003400283191d8a2cca002c00d0d7600140498b2d16650016006800b0d76000c0028b17124a2cb42ee89cd001a2b540048010800b00340058b370c7a0034009860315aa0d2450980310d120fd4002800e80272ccc006c003001a0c642ef80030002002c006831915aa1aec76285e104321acc030864d17b1003635d800d165a2cc2008c6bb165a4832006c00d012629a2006c9ef001a2c5c35d8b2d0ca500360058a3515aa003430586030caa2efc3e087eb23c626d2006cad513fe1a2435d8003001a280400980110a66369c20582568027161c30580010fb217cc13684f910d100461fb85150e4a117c1368b38801b1a242c3860b0d7608348a788450d861efc1fb85330db2117c28a400b95aa2d043008b170126000c35d8ec50c06001442383190006000426c800b0692284c0078a0707fe015c136806d1055002e18c89ef14d200bc00c40058006000426c84f709f220ac4238587000a453c1a487c714b2006c52b40058006000426c8a0108ba280a001c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31415 : (runProg 6 (evenMask 217) (s31415,get4 s31415 0) p31415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h90 h93 h100 h104 h109 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1899 109),Z6890,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 Z2816 126)⟩,⟨⟨Z268,(R Z4736 u76 76),Z268,Z268⟩,⟨Z1112,(R Z5571 u93 93),Z1112,Z1112⟩,⟨(R (R Z2161 u46 46) u58 58),Z7141,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u100 100),Z7503,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3382⟩,⟨⟨Z683,(R (R (R Z5127 u36 36) u84 84) u100 100),Z683,Z683⟩,⟨Z1604,(R Z6733 u68 68),Z1604,Z1604⟩,(R (R Z2506 u104 104) u128 128),Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5379 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,Z6911,Z1969,Z1969⟩,Z2849⟩,⟨⟨(R u7 Z308 7),(R Z4783 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5616,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z7216,Z2196,Z2196⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z491 u90 90),(R Z4951 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,Z6138,Z1385,Z1385⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7581,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3445⟩,⟨⟨(R u7 Z719 7),(R Z5198 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R Z6754 u28 28) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2585 u54 54) u58 58),Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4288 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5427 u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z7042,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4825 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5677 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2226,(R Z7278 u104 104),Z2226,Z2226⟩,Z3231⟩,⟨⟨(R Z543 u76 76),(R (R Z4995 u36 36) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1455 30),Z6418,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2425 u45 45),Z7639,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3509⟩,⟨⟨Z762,(R Z5232 u93 93),Z762,Z762⟩,⟨(R Z1738 u36 36),(R Z6799 u68 68),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u116 Z2642 116),Z3776⟩⟩,⟨⟨⟨Z155,(R (R Z4477 u36 36) u100 100),Z155,Z155⟩,⟨(R Z1072 u117 117),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z7088,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4864 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5755,Z1224,Z1224⟩,⟨Z2248,Z7403,Z2248,Z2248⟩,Z3333⟩,⟨⟨(R Z623 u45 45),(R Z5062 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1558,Z6626,Z1558,Z1558⟩,Z2452,Z3575⟩,⟨⟨(R Z806 u76 76),(R (R Z5313 u90 90) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1787 u36 36),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u116 Z2703 116),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z875,(R (R (R Z5357 u36 36) u90 90) u100 100),Z875,Z875⟩,⟨Z1924,Z6894,Z1924,Z1924⟩,Z2826⟩,⟨⟨Z287,(R Z4746 u76 76),Z287,Z287⟩,⟨Z1121,(R Z5576 u93 93),Z1121,Z1121⟩,⟨Z2171,Z7159,Z2171,Z2171⟩,(R u57 Z3031 57)⟩,⟨⟨Z452,(R (R Z4938 u90 90) u93 93),Z452,Z452⟩,⟨(R Z1365 u28 28),Z6050,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2323 109),Z7513,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3388⟩,⟨⟨Z696,(R (R (R Z5137 u36 36) u84 84) u100 100),Z696,Z696⟩,⟨Z1637,(R (R Z6738 u28 28) u68 68),Z1637,Z1637⟩,(R u57 Z2518 57),Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4131 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5384 u90 90),Z924,Z924⟩,⟨(R Z1974 u104 104),Z6932,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2859⟩,⟨⟨(R u7 Z317 7),(R (R Z4792 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2206,Z7220,Z2206,Z2206⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z503,(R Z4966 u93 93),Z503,Z503⟩,⟨Z1390,Z6202,Z1390,Z1390⟩,⟨(R u126 Z2388 126),(R Z7590 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z5207 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z6765 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2590 116),Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4304 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R (R Z5449 u36 36) u100 100),Z973,Z973⟩,⟨(R u71 Z2019 71),Z7049,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2908⟩,⟨⟨Z334,(R (R (R Z4839 u36 36) u76 76) u100 100),Z334,Z334⟩,⟨Z1195,(R (R Z5691 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2233,Z7293,Z2233,Z2233⟩,Z3257⟩,⟨⟨Z548,(R (R Z5000 u36 36) u100 100),Z548,Z548⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6490,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u109 Z2429 109),Z7708,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3519⟩,⟨⟨Z779,(R (R Z5249 u36 36) u100 100),Z779,Z779⟩,⟨Z1755,(R Z6805 u68 68),Z1755,Z1755⟩,(R u116 Z2646 116),Z3783⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4500 u36 36) u100 100) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1076,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z7097 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),(R Z4871 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1231 u84 84),Z5772,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2255,Z7412,Z2255,Z2255⟩,Z3351⟩,⟨⟨(R u109 Z632 109),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1578,(R Z6716 u68 68),Z1578,Z1578⟩,Z2463,Z3610⟩,⟨⟨(R Z810 u76 76),(R Z5321 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1805,(R Z6857 u68 68),Z1805,Z1805⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,(R (R (R Z5361 u36 36) u90 90) u100 100),Z889,Z889⟩,⟨Z1937,Z6898,Z1937,Z1937⟩,Z2830⟩,⟨⟨Z292,(R (R Z4751 u76 76) u84 84),Z292,Z292⟩,⟨(R Z1127 u94 94),(R (R Z5589 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,Z7188,Z2180,Z2180⟩,(R u121 Z3045 121)⟩,⟨⟨Z461,(R Z4942 u90 90),Z461,Z461⟩,⟨Z1372,Z6074,Z1372,Z1372⟩,⟨(R u109 Z2336 109),(R Z7527 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3422⟩,⟨⟨(R Z703 u94 94),(R Z5176 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1653 u94 94),(R Z6742 u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2541 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4184 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5403 u90 90),Z940,Z940⟩,⟨(R u7 Z1981 7),Z6978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2872 u117 117)⟩,⟨⟨(R u71 Z321 71),(R (R Z4796 u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5665 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,(R Z7228 u28 28),Z2217,Z2217⟩,(R u116 Z3106 116)⟩,⟨⟨Z517,(R Z4973 u93 93),Z517,Z517⟩,⟨Z1427,(R Z6254 u28 28),Z1427,Z1427⟩,⟨(R u126 Z2394 126),(R Z7594 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3475⟩,⟨⟨(R u71 Z740 71),Z5216,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z6780 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2602 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4360,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5476,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2038,Z7068,Z2038,Z2038⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R (R Z5699 u36 36) u100 100),Z1206,Z1206⟩,⟨Z2238,Z7309,Z2238,Z2238⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z555,Z5018,Z555,Z555⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6546 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2435,(R Z7744 u28 28),Z2435,Z2435⟩,Z3546⟩,⟨⟨Z787,(R (R Z5257 u36 36) u100 100),Z787,Z787⟩,⟨(R Z1759 u100 100),(R Z6818 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2655,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4700,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5541 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2125 121),(R Z7102 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),(R Z4895 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5796,Z1235,Z1235⟩,⟨(R Z2267 u36 36),(R Z7449 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3357⟩,⟨⟨Z654,(R Z5096 u84 84),Z654,Z654⟩,⟨Z1588,(R Z6720 u68 68),Z1588,Z1588⟩,(R (R Z2480 u46 46) u64 64),Z3632⟩,⟨⟨(R u1 Z823 1),(R (R Z5331 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R (R Z6869 u68 68) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2738,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5375 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,Z6905,Z1957,Z1957⟩,Z2838⟩,⟨⟨Z296,(R (R Z4762 u76 76) u84 84),Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z7203,Z2187,Z2187⟩,(R u121 Z3055 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4947 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1378,Z6098,Z1378,Z1378⟩,⟨(R (R u109 Z2345 109) u125 125),Z7563,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R Z5191 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6749 u68 68),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2556 u117 117),Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4260 u90 90) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5421 u93 93),Z958,Z958⟩,⟨(R u7 Z1990 7),(R (R Z6996 u28 28) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2876⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5670 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z7261,Z2222,Z2222⟩,(R u126 Z3205 126)⟩,⟨⟨Z535,Z4985,Z535,Z535⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6330 u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2411,Z7604,Z2411,Z2411⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R Z5228 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z6794 u68 68),Z1712,Z1712⟩,Z2632,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1046,Z1046⟩,⟨Z2054,Z7082,Z2054,Z2054⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,(R (R Z5706 u36 36) u100 100),Z1212,Z1212⟩,⟨Z2242,Z7398,Z2242,Z2242⟩,Z3319⟩,⟨⟨Z564,(R (R Z5057 u84 84) u90 90),Z564,Z564⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6566 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u109 Z2441 109),Z7799,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3568⟩,⟨⟨Z799,Z5272,Z799,Z799⟩,⟨Z1763,(R (R Z6829 u28 28) u68 68),Z1763,Z1763⟩,Z2665,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4720 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5558 u93 93),Z1105,Z1105⟩,⟨Z2140,Z7114,Z2140,Z2140⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5841,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z7491 u28 28),Z2280,Z2280⟩,Z3375⟩,⟨⟨(R u30 Z669 30),(R (R Z5108 u84 84) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1600 u93 93),(R (R Z6726 u68 68) u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2501 u104 104) u128 128),Z3642⟩,⟨⟨(R u65 Z847 65),(R (R Z5337 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u45 45),Z6886,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z2809 126),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1902 109),(R Z6891 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z2818 126)⟩,⟨⟨Z269,(R (R Z4737 u76 76) u93 93),Z269,Z269⟩,⟨Z1114,(R Z5572 u93 93),Z1114,Z1114⟩,⟨(R (R Z2162 u46 46) u58 58),Z7146,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),Z4927,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6038,Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u100 100),Z7508,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3384⟩,⟨⟨Z689,(R (R (R Z5131 u36 36) u84 84) u100 100),Z689,Z689⟩,⟨(R Z1605 u93 93),(R Z6734 u68 68),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2507,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4125 u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5380 u90 90),Z917,Z917⟩,⟨(R Z1971 u104 104),(R Z6912 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2850⟩,⟨⟨(R u7 Z314 7),(R (R Z4784 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5653 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z7217 u28 28),Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4952 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1386,(R Z6150 u104 104),Z1386,Z1386⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7584,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3446⟩,⟨⟨(R u7 Z720 7),(R Z5202 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z6755 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4292 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5443 u36 36) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),(R Z7043 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4826 u36 36) u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1183,(R (R Z5678 u36 36) u100 100),Z1183,Z1183⟩,⟨Z2228,Z7279,Z2228,Z2228⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z544 u76 76),(R (R Z4996 u36 36) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1458,Z6426,Z1458,Z1458⟩,⟨Z2426,(R Z7691 u28 28),Z2426,Z2426⟩,Z3512⟩,⟨⟨Z768,(R Z5234 u93 93),Z768,Z768⟩,⟨Z1743,(R Z6800 u68 68),Z1743,Z1743⟩,(R u116 Z2643 116),Z3778⟩⟩,⟨⟨⟨Z158,(R (R Z4485 u36 36) u100 100),Z158,Z158⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R Z7090 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),(R Z4865 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z5756,Z1228,Z1228⟩,⟨Z2249,Z7407,Z2249,Z2249⟩,Z3335⟩,⟨⟨(R Z625 u45 45),(R Z5072 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1564,Z6650,Z1564,Z1564⟩,Z2454,Z3577⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5315 u36 36) u90 90) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1788 u36 36),(R (R Z6844 u28 28) u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 (R Z2713 u100 100) 116),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R (R Z5358 u36 36) u90 90) u100 100),Z877,Z877⟩,⟨Z1925,Z6895,Z1925,Z1925⟩,Z2827⟩,⟨⟨Z288,(R (R Z4747 u76 76) u117 117),Z288,Z288⟩,⟨(R Z1123 u94 94),(R (R Z5583 u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,(R Z7163 u104 104),Z2173,Z2173⟩,(R u57 Z3032 57)⟩,⟨⟨Z453,(R Z4939 u90 90),Z453,Z453⟩,⟨Z1368,Z6054,Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z7515,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3390⟩,⟨⟨(R Z699 u94 94),(R Z5150 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1638,(R Z6739 u68 68),Z1638,Z1638⟩,(R u57 Z2521 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5385 u90 90),Z926,Z926⟩,⟨Z1975,Z6933,Z1975,Z1975⟩,Z2860⟩,⟨⟨(R u71 Z318 71),(R (R Z4793 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z7222 u104 104),Z2207,Z2207⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z506,(R (R (R Z4967 u36 36) u93 93) u100 100),Z506,Z506⟩,⟨Z1391,Z6206,Z1391,Z1391⟩,⟨(R u126 Z2390 126),(R Z7591 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470⟩,⟨⟨(R u71 Z733 71),(R Z5208 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z6766 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4316 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5454,Z976,Z976⟩,⟨(R u71 Z2021 71),Z7052,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4840 u36 36) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,(R (R Z5696 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2234,Z7294,Z2234,Z2234⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z550,Z5015,Z550,Z550⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6534 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u109 Z2430 109),(R Z7723 u104 104),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3524⟩,⟨⟨Z780,(R (R Z5251 u36 36) u100 100),Z780,Z780⟩,⟨Z1756,(R (R Z6808 u28 28) u68 68),Z1756,Z1756⟩,(R u116 Z2647 116),Z3784⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4508 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1077,(R Z5536 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7099,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4872 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,Z5774,Z1232,Z1232⟩,⟨Z2258,(R Z7413 u28 28),Z2258,Z2258⟩,Z3352⟩,⟨⟨(R Z646 u93 93),(R (R Z5077 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1579,(R Z6717 u68 68),Z1579,Z1579⟩,Z2472,Z3611⟩,⟨⟨Z811,(R Z5322 u90 90),Z811,Z811⟩,⟨Z1808,(R (R Z6858 u68 68) u104 104),Z1808,Z1808⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R (R Z5362 u36 36) u90 90) u100 100),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),Z6900,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2832⟩,⟨⟨Z293,(R (R (R Z4752 u76 76) u84 84) u90 90),Z293,Z293⟩,⟨(R Z1128 u94 94),(R (R Z5591 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2183,(R Z7192 u28 28),Z2183,Z2183⟩,(R u121 Z3046 121)⟩,⟨⟨Z462,(R Z4943 u90 90),Z462,Z462⟩,⟨Z1373,Z6078,Z1373,Z1373⟩,⟨(R u109 Z2339 109),Z7535,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3424⟩,⟨⟨(R Z704 u94 94),(R Z5182 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6743 u68 68) u104 104),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2542 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z5407 u90 90),Z941,Z941⟩,⟨(R u7 Z1984 7),Z6988,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2873 u117 117)⟩,⟨⟨(R u71 Z322 71),(R (R Z4797 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5667 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2219,Z7234,Z2219,Z2219⟩,(R u116 Z3117 116)⟩,⟨⟨Z518,(R (R Z4975 u93 93) u117 117),Z518,Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6294,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z7596 u28 28),Z2401,Z2401⟩,Z3491⟩,⟨⟨(R u71 Z742 71),Z5221,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z6782 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2611,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5494,Z1023,Z1023⟩,⟨Z2044,Z7069,Z2044,Z2044⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1207,(R (R Z5701 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2239,Z7316,Z2239,Z2239⟩,(R Z3263 u125 125)⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z6550 u28 28) u104 104),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u109 Z2438 109),(R Z7747 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3547⟩,⟨⟨Z788,Z5268,Z788,Z788⟩,⟨(R Z1760 u100 100),(R (R Z6819 u28 28) u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2657,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4704,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5544 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7103,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4897 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5802,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2269,Z7464,Z2269,Z2269⟩,Z3359⟩,⟨⟨Z657,(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),Z657,Z657⟩,⟨Z1589,(R (R Z6721 u28 28) u68 68),Z1589,Z1589⟩,Z2484,Z3633⟩,⟨⟨(R u65 Z840 65),(R (R Z5334 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R (R Z6874 u68 68) u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2740 u54 54) u61 61),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4004 u36 36) u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5376 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,Z6906,Z1959,Z1959⟩,Z2843⟩,⟨⟨Z297,(R (R Z4768 u76 76) u90 90),Z297,Z297⟩,⟨(R u7 Z1137 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,Z7204,Z2188,Z2188⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4948 u90 90) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,Z6110,Z1379,Z1379⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7568 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3430⟩,⟨⟨(R u7 Z713 7),(R Z5193 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z6750 u68 68),Z1659,Z1659⟩,Z2560,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4264 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5424 u93 93),Z961,Z961⟩,⟨(R u7 Z1992 7),Z7038,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2877 u117 117)⟩,⟨⟨(R u71 Z327 71),(R (R Z4816 u76 76) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5671 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z7266,Z2223,Z2223⟩,(R u126 Z3207 126)⟩,⟨⟨Z538,Z4989,Z538,Z538⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6362 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2418,(R Z7623 u104 104),Z2418,Z2418⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z5229 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z6795 u68 68),Z1729,Z1729⟩,(R Z2635 u52 52),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1049,Z1049⟩,⟨(R Z2055 u36 36),Z7083,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z343 7),(R Z4854 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z5712,Z1217,Z1217⟩,⟨Z2243,Z7400,Z2243,Z2243⟩,Z3322⟩,⟨⟨Z599,(R Z5058 u84 84),Z599,Z599⟩,⟨Z1553,Z6598,Z1553,Z1553⟩,⟨(R u109 Z2443 109),(R Z7808 u104 104),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3569⟩,⟨⟨Z800,Z5278,Z800,Z800⟩,⟨(R Z1764 u100 100),(R Z6832 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2693 116),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5566 u93 93),Z1106,Z1106⟩,⟨Z2151,Z7124,Z2151,Z2151⟩,Z3018⟩,⟨⟨(R u65 Z424 65),(R Z4914 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5856,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2289 u100 100),Z7492,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3376⟩,⟨⟨Z679,(R (R Z5109 u84 84) u93 93),Z679,Z679⟩,⟨(R Z1601 u93 93),(R Z6727 u68 68),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2503 u128 128),Z3644⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6887,Z1894,Z1894⟩,(R u126 Z2812 126),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R (R Z5354 u36 36) u90 90) u100 100),Z859,Z859⟩,⟨(R u109 Z1908 109),Z6892,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2821 u117 117)⟩,⟨⟨Z270,(R (R (R Z4739 u36 36) u76 76) u100 100),Z270,Z270⟩,⟨Z1115,(R (R Z5573 u93 93) u117 117),Z1115,Z1115⟩,⟨Z2164,(R Z7147 u104 104),Z2164,Z2164⟩,(R u57 Z3029 57)⟩,⟨⟨Z436,Z4931,Z436,Z436⟩,⟨(R Z1363 u28 28),Z6042,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7511,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3385⟩,⟨⟨Z691,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),Z691,Z691⟩,⟨Z1606,(R Z6735 u68 68),Z1606,Z1606⟩,(R u57 Z2509 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z5381 u90 90),Z921,Z921⟩,⟨(R Z1972 u104 104),Z6918,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2851⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5654 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z7218,Z2200,Z2200⟩,Z3071⟩,⟨⟨Z499,(R (R Z4954 u36 36) u100 100),Z499,Z499⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7588 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3447⟩,⟨⟨(R u7 Z722 7),(R Z5203 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z6760 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2587 116),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4296 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R Z5444 u36 36) u100 100),Z969,Z969⟩,⟨(R u71 Z2016 71),Z7044,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4837 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1189,(R (R Z5688 u36 36) u100 100),Z1189,Z1189⟩,⟨Z2230,(R Z7283 u104 104),Z2230,Z2230⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z545,(R (R Z4997 u36 36) u100 100),Z545,Z545⟩,⟨Z1461,Z6446,Z1461,Z1461⟩,⟨(R Z2427 u45 45),(R (R Z7692 u28 28) u104 104),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3515⟩,⟨⟨Z771,(R (R Z5235 u36 36) u100 100),Z771,Z771⟩,⟨Z1744,(R (R Z6801 u68 68) u104 104),Z1744,Z1744⟩,(R u116 Z2644 116),Z3780⟩⟩,⟨⟨⟨Z162,(R (R Z4487 u36 36) u100 100),Z162,Z162⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5529 u36 36) u93 93) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z7091,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4866 u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1229 u84 84),Z5759,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2252,Z7408,Z2252,Z2252⟩,Z3339⟩,⟨⟨Z626,(R (R Z5073 u84 84) u90 90),Z626,Z626⟩,⟨Z1566,(R Z6713 u68 68),Z1566,Z1566⟩,Z2459,Z3579⟩,⟨⟨Z808,(R Z5316 u90 90),Z808,Z808⟩,⟨(R Z1790 u36 36),(R (R Z6847 u28 28) u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 (R Z2714 u84 84) 116),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),Z879,Z879⟩,⟨Z1928,(R Z6896 u104 104),Z1928,Z1928⟩,Z2828⟩,⟨⟨Z289,(R Z4748 u76 76),Z289,Z289⟩,⟨(R Z1124 u94 94),(R (R Z5587 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,Z7169,Z2175,Z2175⟩,(R u57 Z3033 57)⟩,⟨⟨Z456,(R (R (R Z4940 u36 36) u90 90) u100 100),Z456,Z456⟩,⟨Z1369,(R Z6062 u28 28),Z1369,Z1369⟩,⟨(R u109 Z2332 109),Z7518,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3412⟩,⟨⟨(R Z701 u94 94),(R Z5155 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1640,(R Z6740 u68 68),Z1640,Z1640⟩,(R u57 Z2522 57),Z3671⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5388 u90 90),Z935,Z935⟩,⟨(R Z1976 u104 104),Z6955,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2868⟩,⟨⟨(R u71 Z319 71),(R (R Z4794 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z5662 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z7223,Z2212,Z2212⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z514,(R Z4970 u93 93),Z514,Z514⟩,⟨Z1392,(R Z6214 u104 104),Z1392,Z1392⟩,⟨(R u126 Z2391 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨(R u71 Z736 71),(R (R Z5210 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6768 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2598 116),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z5470,Z982,Z982⟩,⟨(R u71 Z2022 71),Z7054,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,(R (R Z5697 u36 36) u100 100),Z1203,Z1203⟩,⟨Z2236,Z7307,Z2236,Z2236⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z551,Z5016,Z551,Z551⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6538 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u109 Z2431 109),(R Z7742 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3525⟩,⟨⟨Z782,(R (R Z5253 u36 36) u100 100),Z782,Z782⟩,⟨Z1757,(R Z6811 u68 68),Z1757,Z1757⟩,(R u116 Z2648 116),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4608 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1078 30),(R Z5537 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7100,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z395 1),(R Z4883 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1233 u84 84),Z5777,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2261,(R Z7418 u104 104),Z2261,Z2261⟩,Z3353⟩,⟨⟨Z652,(R (R Z5081 u84 84) u90 90),Z652,Z652⟩,⟨Z1584,(R Z6718 u68 68),Z1584,Z1584⟩,(R (R Z2475 u46 46) u64 64),Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5327 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z6859 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5366 u90 90),Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),Z6903,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2834⟩,⟨⟨Z294,(R (R (R Z4754 u76 76) u84 84) u93 93),Z294,Z294⟩,⟨Z1129,(R (R Z5592 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2185,Z7198,Z2185,Z2185⟩,(R u121 Z3047 121)⟩,⟨⟨Z473,(R Z4945 u90 90),Z473,Z473⟩,⟨Z1375,(R Z6082 u104 104),Z1375,Z1375⟩,⟨(R (R u109 Z2342 109) u125 125),Z7542,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3425⟩,⟨⟨Z705,(R Z5186 u84 84),Z705,Z705⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6744 u68 68),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2547 121),Z3691⟩⟩,⟨⟨⟨Z35,(R Z4200 u93 93),Z35,Z35⟩,⟨Z942,(R (R (R Z5419 u36 36) u93 93) u100 100),Z942,Z942⟩,⟨(R u7 Z1986 7),(R Z6993 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z324 71),(R (R Z4798 u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2220,Z7244,Z2220,Z2220⟩,(R Z3120 u128 128)⟩,⟨⟨Z519,(R Z4976 u93 93),Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6310 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2407,Z7598,Z2407,Z2407⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z6783 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1032,Z1032⟩,⟨(R Z2052 u36 36),Z7078,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1208,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1208,Z1208⟩,⟨Z2240,(R Z7322 u28 28),Z2240,Z2240⟩,Z3317⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6554 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u109 Z2439 109),(R (R Z7754 u28 28) u104 104),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3550⟩,⟨⟨Z794,Z5270,Z794,Z794⟩,⟨(R Z1761 u100 100),(R Z6825 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2658,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4712 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5547 u93 93) u117 117),Z1088,Z1088⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7104,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),(R Z4904 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5807 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z7465,Z2271,Z2271⟩,Z3372⟩,⟨⟨Z663,(R (R Z5104 u84 84) u93 93),Z663,Z663⟩,⟨Z1597,(R Z6723 u68 68),Z1597,Z1597⟩,Z2487,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5335 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z6884,Z1817,Z1817⟩,(R (R Z2741 u54 54) u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5377 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,(R Z6907 u28 28),Z1960,Z1960⟩,Z2846⟩,⟨⟨Z298,(R Z4774 u76 76),Z298,Z298⟩,⟨(R u7 Z1139 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R Z7205 u28 28),Z2189,Z2189⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4949 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,Z6114,Z1381,Z1381⟩,⟨(R (R u109 Z2347 109) u125 125),Z7577,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3441⟩,⟨⟨(R u7 Z714 7),(R (R Z5194 u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z6751 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5425 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),Z7040,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2878⟩,⟨⟨(R u71 Z328 71),(R (R Z4819 u76 76) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5673 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,(R Z7267 u104 104),Z2224,Z2224⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z540 u76 76),(R (R Z4991 u36 36) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6382 u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2422 u45 45),(R Z7633 u28 28),(R Z2422 u45 45),(R Z2422 u45 45)⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R Z5230 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u36 36),(R (R Z6796 u28 28) u68 68),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2637 u52 52),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4423 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1050,Z1050⟩,⟨(R Z2056 u36 36),Z7084,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z344 7),(R Z4862 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5748 u117 117),Z1222,Z1222⟩,⟨Z2245,(R Z7401 u28 28),Z2245,Z2245⟩,Z3326⟩,⟨⟨Z620,(R (R Z5059 u84 84) u93 93),Z620,Z620⟩,⟨Z1556,(R Z6610 u104 104),Z1556,Z1556⟩,⟨Z2444,Z7812,Z2444,Z2444⟩,Z3572⟩,⟨⟨Z804,Z5284,Z804,Z804⟩,⟨Z1765,(R Z6835 u68 68),Z1765,Z1765⟩,(R u116 Z2694 116),Z3818⟩⟩,⟨⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨Z1108,(R Z5567 u93 93),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7132 u28 28) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z427 65),(R Z4915 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),(R Z5970 u68 68),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7494,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3378⟩,⟨⟨Z680,(R (R Z5110 u84 84) u93 93),Z680,Z680⟩,⟨(R Z1602 u93 93),(R Z6731 u68 68),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R (R Z2504 u104 104) u128 128),Z3645⟩,⟨⟨(R u65 Z851 65),(R Z5346 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u45 45),Z6888,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u126 Z2813 126),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z5356 u36 36) u90 90) u100 100),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6893,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2825⟩,⟨⟨Z285,(R Z4745 u76 76),Z285,Z285⟩,⟨Z1118,(R Z5574 u93 93),Z1118,Z1118⟩,⟨Z2166,(R Z7158 u104 104),Z2166,Z2166⟩,(R u57 Z3030 57)⟩,⟨⟨Z440,(R Z4937 u90 90),Z440,Z440⟩,⟨(R Z1364 u28 28),Z6046,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u109 Z2322 109),(R Z7512 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3386⟩,⟨⟨Z693,(R (R (R Z5136 u36 36) u84 84) u100 100),Z693,Z693⟩,⟨Z1614,(R Z6737 u68 68),Z1614,Z1614⟩,(R u57 Z2512 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4128 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5383 u90 90),Z922,Z922⟩,⟨(R Z1973 u104 104),Z6919,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2856⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5656 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,Z7219,Z2202,Z2202⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z500,Z4956,Z500,Z500⟩,⟨Z1389,(R Z6194 u28 28),Z1389,Z1389⟩,⟨(R u126 Z2386 126),(R Z7589 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),(R Z5205 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z6764 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2589 116),Z3725⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4300 u90 90) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R (R Z5447 u36 36) u100 100),Z971,Z971⟩,⟨(R u71 Z2018 71),Z7047,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4838 u36 36) u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1191,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1191,Z1191⟩,⟨Z2232,Z7289,Z2232,Z2232⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z547,(R (R Z4999 u36 36) u100 100),Z547,Z547⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z6454 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u109 Z2428 109),(R Z7696 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3517⟩,⟨⟨Z773,(R (R Z5247 u36 36) u100 100),Z773,Z773⟩,⟨Z1746,(R Z6802 u68 68),Z1746,Z1746⟩,(R u116 Z2645 116),Z3782⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4488 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5530 u36 36) u93 93) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7096,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z387,(R Z4867 u76 76),Z387,Z387⟩,⟨(R Z1230 u84 84),Z5768,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2254,Z7410,Z2254,Z2254⟩,Z3341⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1574,(R Z6715 u68 68),Z1574,Z1574⟩,Z2461,Z3608⟩,⟨⟨(R Z809 u76 76),(R Z5317 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R Z6852 u68 68),Z1791,Z1791⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R (R Z5360 u36 36) u90 90) u100 100),Z882,Z882⟩,⟨Z1931,Z6897,Z1931,Z1931⟩,Z2829⟩,⟨⟨Z290,(R Z4750 u76 76),Z290,Z290⟩,⟨(R Z1126 u94 94),(R (R Z5588 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z7175,Z2177,Z2177⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,(R Z4941 u90 90),Z459,Z459⟩,⟨Z1370,Z6070,Z1370,Z1370⟩,⟨(R u109 Z2334 109),(R (R Z7526 u28 28) u104 104),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3413⟩,⟨⟨(R Z702 u94 94),(R Z5158 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,(R Z6741 u68 68),Z1649,Z1649⟩,(R u121 Z2535 121),Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4180 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5401 u90 90),Z938,Z938⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,Z2869⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5663 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2216,Z7227,Z2216,Z2216⟩,(R u116 Z3105 116)⟩,⟨⟨Z515,(R Z4972 u93 93),Z515,Z515⟩,⟨Z1393,Z6230,Z1393,Z1393⟩,⟨(R u126 Z2393 126),(R Z7593 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨(R u71 Z739 71),Z5212,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z6779 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2599 116),Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5475,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z7055,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2928 u104 104) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4843 u36 36) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1205,Z1205⟩,⟨Z2237,Z7308,Z2237,Z2237⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z553,(R Z5017 u117 117),Z553,Z553⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6542 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2433,(R (R Z7743 u28 28) u104 104),Z2433,Z2433⟩,Z3545⟩,⟨⟨Z783,(R (R (R Z5254 u36 36) u100 100) u117 117),Z783,Z783⟩,⟨Z1758,(R Z6814 u68 68),Z1758,Z1758⟩,(R u116 Z2649 116),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4620,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5538 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z7101,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z396 1),(R Z4884 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1234 u84 84),Z5780,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2264 u36 36),Z7419,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3355⟩,⟨⟨Z653,(R (R Z5087 u84 84) u90 90),Z653,Z653⟩,⟨Z1586,(R Z6719 u68 68),Z1586,Z1586⟩,(R (R Z2477 u46 46) u64 64),Z3620⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z6865 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2735,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5373 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1956,Z6904,Z1956,Z1956⟩,Z2836⟩,⟨⟨Z295,(R (R Z4755 u76 76) u84 84),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z7202,Z2186,Z2186⟩,(R u121 Z3048 121)⟩,⟨⟨Z484,(R Z4946 u90 90),Z484,Z484⟩,⟨Z1376,Z6090,Z1376,Z1376⟩,⟨(R (R u109 Z2344 109) u125 125),Z7561,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R (R Z5189 u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6747 u68 68),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2548 121),Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5420 u93 93),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z6995 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2875 u117 117)⟩,⟨⟨(R u71 Z325 71),(R Z4803 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5669 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,(R Z7253 u28 28),Z2221,Z2221⟩,(R u126 Z3204 126)⟩,⟨⟨Z531,(R (R Z4979 u36 36) u100 100),Z531,Z531⟩,⟨(R (R Z1443 u76 76) u90 90),Z6318,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2408,Z7601,Z2408,Z2408⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z5224 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z6789 u68 68),Z1706,Z1706⟩,Z2625,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z7081,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R (R (R Z5704 u36 36) u100 100) u117 117),Z1210,Z1210⟩,⟨Z2241,Z7325,Z2241,Z2241⟩,Z3318⟩,⟨⟨Z561,Z5024,Z561,Z561⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6558 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u109 Z2440 109),(R (R Z7759 u28 28) u104 104),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3564⟩,⟨⟨Z798,Z5271,Z798,Z798⟩,⟨(R Z1762 u100 100),(R Z6828 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5550 u93 93),Z1103,Z1103⟩,⟨Z2136,Z7107,Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4905 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5838,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,Z7489,Z2274,Z2274⟩,Z3373⟩,⟨⟨(R u30 Z664 30),(R (R Z5105 u84 84) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1598,(R Z6725 u68 68),Z1598,Z1598⟩,Z2493,Z3641⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z5378 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1968,Z6909,Z1968,Z1968⟩,Z2848⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5597 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z7211,Z2194,Z2194⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4950 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R Z6130 u28 28),Z1384,Z1384⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7578 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3443⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5196 u36 36) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z6753 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5426 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z7041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2888⟩,⟨⟨(R u71 Z329 71),(R (R Z4821 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,(R (R Z5674 u36 36) u100 100),Z1177,Z1177⟩,⟨Z2225,Z7268,Z2225,Z2225⟩,Z3211⟩,⟨⟨(R Z541 u76 76),(R (R Z4992 u36 36) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1449 30),(R Z6410 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2423 u45 45),(R Z7638 u104 104),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3506⟩,⟨⟨Z758,(R (R Z5231 u93 93) u117 117),Z758,Z758⟩,⟨(R Z1735 u36 36),(R Z6797 u68 68),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u116 Z2640 116),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4472 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,Z7087,Z2083,Z2083⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,Z5752,Z1223,Z1223⟩,⟨Z2246,Z7402,Z2246,Z2246⟩,Z3328⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5061 u36 36) u84 84) u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1557,Z6614,Z1557,Z1557⟩,⟨Z2446,Z7814,Z2446,Z2446⟩,Z3574⟩,⟨⟨(R Z805 u76 76),Z5302,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1779,(R (R Z6842 u28 28) u68 68),Z1779,Z1779⟩,(R u116 Z2697 116),Z3821⟩⟩,⟨⟨⟨Z267,(R (R Z4735 u76 76) u90 90),Z267,Z267⟩,⟨Z1109,(R (R Z5568 u93 93) u117 117),Z1109,Z1109⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7133 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R Z4921 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5990 u28 28) u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2291 u76 76),Z7497,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3380⟩,⟨⟨Z682,(R (R Z5114 u84 84) u93 93),Z682,Z682⟩,⟨(R Z1603 u93 93),(R Z6732 u68 68),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R Z2505 u104 104) u128 128),Z3647⟩,⟨⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u45 45),Z6889,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z2815 126),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31415 ok31415)
