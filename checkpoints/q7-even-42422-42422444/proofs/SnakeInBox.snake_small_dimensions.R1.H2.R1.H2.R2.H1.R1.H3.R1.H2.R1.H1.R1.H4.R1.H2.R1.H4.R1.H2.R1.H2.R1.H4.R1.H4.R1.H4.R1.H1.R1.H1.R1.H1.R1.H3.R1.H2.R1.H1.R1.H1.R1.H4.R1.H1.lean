import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39851 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7113736203) (lf 134702925938750) (lf 90117)) (node (lf 2886000675) (lf 136351925075992) (lf 2886000675) (lf 2886000675)) (node (lf 16174932173) (lf 12886311018) (lf 16174932173) (lf 16174932173)) (node (lf 2007267) (lf 1026943867457142880) (lf 2007267) (lf 2007267))) (node (node (lf 1138699) (lf 11543461895) (lf 8191246156226359771144) (lf 1138699)) (node (lf 7449485359) (lf 15436316774) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 126456722931766) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 1103472078054785036) (lf 3326211) (lf 3326211))) (node (node (lf 1204243) (lf 963886877550231636) (lf 7305631311597431685142) (lf 1204243)) (node (lf 106115691405471) (lf 13691617356) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926440472734) (lf 125356808847460) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375413) (lf 1130496975293464602) (lf 3375413) (lf 3375413))) (node (node (lf 102815008776339) (lf 126452293746699) (lf 909820590197129258) (lf 102815008776339)) (node (lf 15503909063) (lf 14228111444) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720617126) (lf 1035944469373599828) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 1130507971215212582) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597573) (lf 116558702633044) (lf 134703462809670) (lf 1597573)) (node (lf 125905692565667) (lf 1117004865827602456) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 116559776137300) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1117018060370149476) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 116553870131211) (lf 7453151215494289850380) (lf 112710479093893)) (node (lf 16040583343) (lf 112160655638582) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 117656200593462) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 1103503963892465676) (lf 3260685) (lf 3260685))) (node (node (lf 5704425491) (lf 117653784674315) (lf 7969849206241004863510) (lf 5704425491)) (node (lf 1597507) (lf 737334) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 117660629811286) (lf 15101304993) (lf 15101304993)) (node (lf 3342661) (lf 1130493677161185312) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084564) (lf 12886179864) (lf 111063023288394) (lf 990879889489084564)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1035944470984310868) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457393) (lf 134702523826218) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 1105974) (lf 134705073422430) (lf 4630585349)) (node (lf 126455515504774) (lf 123151745499160) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933972254741) (lf 131952938975322) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1130491476527284232) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 12483354730) (lf 8191264172823892541452) (lf 1187979)) (node (lf 1080969475564880016) (lf 123158188490848) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1117015867454570708) (lf 136347495776310) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 1130507970007253012) (lf 3293463) (lf 3293463))) (node (node (lf 47830836387863) (lf 125353654517850) (lf 7969732118148251156512) (lf 47830836387863)) (node (lf 46734412128261) (lf 16107651184) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 125357211500644) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 1130514567882424352) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 737304) (lf 10805829783) (lf 10805829783)) (node (lf 13758980293) (lf 16643981418) (lf 13758980293) (lf 13758980293)) (node (lf 61030076833871) (lf 1008923971389489238) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 1103492971191943216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 675614717875765256) (lf 13221798021)) (node (lf 130304007577771) (lf 126450951569432) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106587207) (lf 136350985551978) (lf 48934106587207) (lf 48934106587207)) (node (lf 137455329968348) (lf 1130514566271811592) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1140957193) (lf 136352327852152) (lf 7969786154746709934100) (lf 1140957193)) (node (lf 16644571321) (lf 126454307012698) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701915) (lf 112162669150284) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 138001058545686) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 123152416636939) (lf 7969786164642314584102) (lf 48930482233367)) (node (lf 15369543813) (lf 13690945612) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 1008918473160212556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 1103490771363348516) (lf 3440987) (lf 3440987))) (node (node (lf 10625756950164884619280) (lf 125355869110296) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 12886425772) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713640) (lf 123152416637018) (lf 202317723713640) (lf 202317723713640)) (node (lf 9060139032) (lf 134704671424600) (lf 9060139032) (lf 9060139032))))) (node (node (node (node (lf 548871) (lf 136347495104523) (lf 1130514570298343492) (lf 548871)) (node (lf 12013838499) (lf 12885639192) (lf 12013838499) (lf 12013838499)) (node (lf 1843405) (lf 954875282731991116) (lf 1843405) (lf 1843405)) (node (lf 2023651) (lf 1035951066711900256) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 123156846141536) (lf 8781650052977196253192) (lf 614411)) (node (lf 4228243495) (lf 1278078) (lf 4228243495) (lf 4228243495)) (node (lf 9076770979996205891734) (lf 112157300195382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 1103475376589717516) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 116554273030155) (lf 8191093041535610290198) (lf 10134659219)) (node (lf 864796144299262110) (lf 15033794656) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122609909481630) (lf 131953878499434) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408183) (lf 138001058578458) (lf 3408183) (lf 3408183))) (node (node (lf 837756402512576650) (lf 136348502524010) (lf 999903583229689918) (lf 837756402512576650)) (node (lf 14564253893) (lf 126458199326806) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642343) (lf 116556688998484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 1130512369261789222) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 10470121562) (lf 1103500669518282826) (lf 1597575)) (node (lf 125355399856260) (lf 1026937269984591896) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 117659287634006) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1080990362862747750) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 123154631229494) (lf 8781316788803793485836) (lf 7526974222789667537028)) (node (lf 1369155862660497424) (lf 10470015030) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12691900407449987498008) (lf 7114276918) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244303) (lf 1130534357749841932) (lf 3244303) (lf 3244303))) (node (node (lf 10182981044251920580612) (lf 1035945571099918422) (lf 7969903249436533407766) (lf 10182981044251920580612)) (node (lf 6644392003) (lf 868406) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 1117010368217940054) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 1130496975696117792) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 125354795368472) (lf 130854232637544) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 136354475212896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 9150666041026793046100) (lf 16175177901) (lf 16175177901)) (node (lf 3424627) (lf 1130512369530224682) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 1572871) (lf 138004682096744) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 8456454168) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522401300) (lf 1035951071141085280) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307046488) (lf 1130494775062216712) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1695889) (lf 12483354750) (lf 828744804740546580) (lf 1695889)) (node (lf 12550824083) (lf 12886179966) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 136347898544182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 1103500665894404116) (lf 3490073) (lf 3490073))) (node (node (lf 84023517438318590189256710) (lf 7114276875) (lf 972878685319921696) (lf 84023517438318590189256710)) (node (lf 11953940561512599404548) (lf 14228652116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727339044) (lf 136352327729258) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490133) (lf 134700912672800) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 868376) (lf 12819095707) (lf 12819095707)) (node (lf 121509793849541) (lf 16644030584) (lf 121509793849541) (lf 121509793849541)) (node (lf 110620845065368920025317422) (lf 1026938369899003990) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3441023) (lf 1103503966308384816) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 16107233392) (lf 828753600028393480) (lf 581639)) (node (lf 130304007577765) (lf 131949851967512) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 12886425654) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 1130525561388253192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473609) (lf 954875276826345479) (lf 972878684514615316) (lf 3288473609)) (node (lf 1126004372998078634) (lf 1026943870812586080) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001951) (lf 1008923976758198358) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 1103490770423824406) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 123154363039840) (lf 909828290939273254) (lf 48929945329673)) (node (lf 8412670172895966150788) (lf 13691076684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 9150611993433217990732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 1103500666968145956) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 136350985551896) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695947) (lf 125356809224292) (lf 1695947) (lf 1695947)) (node (lf 16175194349) (lf 125351439925338) (lf 16175194349) (lf 16175194349)) (node (lf 12886007832) (lf 16845832296) (lf 12886007832) (lf 12886007832))))) (node (node (node (node (lf 286739) (lf 1277963) (lf 134703328591940) (lf 286739)) (node (lf 15235080355) (lf 12885770264) (lf 15235080355) (lf 15235080355)) (node (lf 15101173905) (lf 112161729626188) (lf 15101173905) (lf 15101173905)) (node (lf 2056403) (lf 123153758896224) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 11543592971) (lf 6051198665889813790732) (lf 1663115)) (node (lf 11879702695) (lf 116559776546900) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 116554273030198) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 134702523580428) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 116555346771979) (lf 7969759134248457289750) (lf 10403111059)) (node (lf 106115691389089) (lf 16107536496) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315872) (lf 1117004870659801164) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 1130512368456482842) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 8456585227) (lf 972885284000301124) (lf 86322065875085)) (node (lf 14564253833) (lf 14362329174) (lf 14564253833) (lf 14564253833)) (node (lf 1621361843598311524) (lf 9150593983432754987092) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506539) (lf 1130522264866586662) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335443) (lf 10469851143) (lf 138002266128458) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1117009263874179096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916739) (lf 117659287765078) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 1117024657439916144) (lf 8523800631) (lf 8523800631))) (node (node (lf 647185) (lf 136348502523958) (lf 7453205258689818394636) (lf 647185)) (node (lf 132503030849709) (lf 117660227698774) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043093) (lf 123152416636982) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 1130491477332590612) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 117657073172566) (lf 999881587628425238) (lf 954848892909928580)) (node (lf 15235326147) (lf 13691732044) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 131954281152602) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 138001058627616) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 10470015000) (lf 8781650089261079969866) (lf 6375612447)) (node (lf 112163810721930) (lf 131956697071716) (lf 112163810721930) (lf 112163810721930)) (node (lf 1080994217999302828) (lf 1026938369496268886) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3408249) (lf 134701583761450) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 13690830855) (lf 5903624711100845686792) (lf 10000343173)) (node (lf 102815948431523) (lf 1080987063388209176) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 123156846067808) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 134702523547656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 12886007898) (lf 828750302298767380) (lf 1302663)) (node (lf 34638307581975) (lf 1035944472997576788) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 12886425690) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 1130534358286712852) (lf 3244315) (lf 3244315))) (node (node (lf 86871553228934) (lf 136348502523994) (lf 8191264183819008819232) (lf 86871553228934)) (node (lf 117111747289283) (lf 15302393956) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 136352327778424) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424599) (lf 1130494776941264932) (lf 3424599) (lf 3424599))) (node (node (lf 14966841503) (lf 11543167000) (lf 14966841503) (lf 14966841503)) (node (lf 15906480325) (lf 116559775957046) (lf 15906480325) (lf 15906480325)) (node (lf 131957436235982) (lf 9150621006130030886998) (lf 131957436235982) (lf 131957436235982)) (node (lf 10470088728) (lf 1130534360165761072) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 1630343) (lf 1032199) (lf 828759097586614280) (lf 1630343)) (node (lf 1062946280693907620) (lf 1523868) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441748119) (lf 131953878499382) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 1130534357481406472) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1008918473160097803) (lf 7969876226739257507860) (lf 11879456909)) (node (lf 9224227823600260169882) (lf 1117019161895043174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 12483117146) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 1130522263792844822) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 1080989262411497483) (lf 1071957877524906022) (lf 1269787)) (node (lf 12027736546106338197510) (lf 117661971955796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 963886874530332756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 1103512761596231716) (lf 3490145) (lf 3490145))) (node (node (lf 1008894837821505680) (lf 6040240152) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893198023) (lf 12483657854) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 126450951569498) (lf 974931) (lf 974931)) (node (lf 117656804573208) (lf 1130511271360757822) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 1106053) (lf 12886179847) (lf 1130514570432561222) (lf 1106053)) (node (lf 1351717) (lf 954875276826345496) (lf 1351717) (lf 1351717)) (node (lf 1974417) (lf 963886880033259604) (lf 1974417) (lf 1974417)) (node (lf 1728691) (lf 1035953267077333092) (lf 1728691) (lf 1728691))) (node (node (lf 9887797105876965343236) (lf 136350985707640) (lf 828743704692031500) (lf 9887797105876965343236)) (node (lf 12819226795) (lf 125355869569124) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 1117009263874179126) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 1103490769752735756) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 972878684648833046) (lf 14161240211)) (node (lf 106115624272048) (lf 1572918) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321433) (lf 116561118314580) (lf 15101321433) (lf 15101321433)) (node (lf 3547567) (lf 134700510019610) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 136347898544139) (lf 108864000032838) (lf 121506840682645)) (node (lf 118760544960648) (lf 868442) (lf 118760544960648) (lf 118760544960648)) (node (lf 61030076604459) (lf 9150611997831264501844) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 1103512761730449446) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 131951865454704) (lf 1130525566756962392) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1026938369496236056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963886882651390098) (lf 123156845822042) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130791) (lf 1130484879457419272) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 12886425611) (lf 1071957875780075532) (lf 385055)) (node (lf 132503030833297) (lf 136351925371000) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 125352782102582) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 1103478675661520916) (lf 3162391) (lf 3162391))) (node (node (lf 116558702747780) (lf 117656200593419) (lf 7453250302382673575962) (lf 116558702747780)) (node (lf 14161633475) (lf 15033909344) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 123158188081248) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 1130511269347491872) (lf 3391821) (lf 3391821))) (node (node (lf 4228112407) (lf 1572888) (lf 4228112407) (lf 4228112407)) (node (lf 182524098199620) (lf 131956831289446) (lf 182524098199620) (lf 182524098199620)) (node (lf 62129856929871) (lf 1117010363385856086) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506553) (lf 1130507971886301232) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 828744803935240200) (lf 11074117765)) (node (lf 837764100167843978) (lf 125351439925272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9002984002601856041108) (lf 1080990365949755494) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 1103489669972656136) (lf 2056413) (lf 2056413))) (node (node (lf 1695903) (lf 125357211607140) (lf 7969741118750436147220) (lf 1695903)) (node (lf 1573049) (lf 1008923974744932438) (lf 1573049) (lf 1573049)) (node (lf 14832738461) (lf 131954281758832) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 1130496975025029142) (lf 3244321) (lf 3244321))) (node (node (lf 18143619768341) (lf 8456454155) (lf 972878685588357156) (lf 18143619768341)) (node (lf 15369609413) (lf 16644571256) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 8412670172889455689804) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 134702523777060) (lf 3277145) (lf 3277145))) (node (node (lf 53328528744465) (lf 116559775957016) (lf 53328528744465) (lf 53328528744465)) (node (lf 8707854107422429315212) (lf 11543593014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 1080981566769725526) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 196619) (lf 134703463465030) (lf 196619) (lf 196619)))) (node (node (node (lf 1188959098322862084) (lf 12483657867) (lf 999900281473581064) (lf 1188959098322862084)) (node (lf 1433647) (lf 14362574934) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 117660629778486) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 1103466580496564236) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 112157300195339) (lf 972858890352525332) (lf 1187977)) (node (lf 1432213954964602910) (lf 1117024659453182064) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 105785658223678075989245982) (lf 123157785591904) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 1130534358420930582) (lf 3211569) (lf 3211569))) (node (node (lf 10404368998033136959498) (lf 126453166194790) (lf 999890383721447462) (lf 10404368998033136959498)) (node (lf 14430036163) (lf 126458065109076) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365720846534) (lf 9150548947436481200212) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 1103478676869480486) (lf 3424613) (lf 3424613))) (node (node (lf 1335331) (lf 117660227125272) (lf 1335331) (lf 1335331)) (node (lf 16040714439) (lf 12886311002) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 136347495776346) (lf 679987) (lf 679987)) (node (lf 123151744958475) (lf 1103500668712976446) (lf 123151744958475) (lf 123151744958475)))))) (node (node (node (node (node (lf 155653) (lf 9329000472) (lf 138001460822078) (lf 155653)) (node (lf 6644097059) (lf 12483280920) (lf 6644097059) (lf 6644097059)) (node (lf 1843407) (lf 131954281644144) (lf 1843407) (lf 1843407)) (node (lf 2007251) (lf 8855464099248444571744) (lf 2007251) (lf 2007251))) (node (node (lf 106507) (lf 11543830618) (lf 8191327221019652587528) (lf 106507)) (node (lf 3154468903) (lf 1278058) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571270) (lf 12885770294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 1130493675819008012) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 963886874261880843) (lf 7969714098252183502870) (lf 1543675923)) (node (lf 864796144299262110) (lf 14228488276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269340830) (lf 126456320311398) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391797) (lf 1103478676064174106) (lf 3391797) (lf 3391797))) (node (node (lf 711654513434574986) (lf 126453166358630) (lf 972878686393663536) (lf 711654513434574986)) (node (lf 127008023044291) (lf 14362034262) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 116555346821204) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211625) (lf 1103489671985922086) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138823) (lf 116558702665812) (lf 138001997692998) (lf 1138823)) (node (lf 125905692565637) (lf 112158642372632) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1080980470345105492) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1117019159479009382) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 117656804573238) (lf 7969660049559096819724) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 10469720118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 123151745499190) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 1130525561656688652) (lf 3293453) (lf 3293453))) (node (node (lf 1677893637) (lf 1008923970718318603) (lf 7969876227838769135638) (lf 1677893637)) (node (lf 4765294659) (lf 15033172022) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1008923977160851542) (lf 15101272225) (lf 15101272225)) (node (lf 3162439) (lf 1103473178908606496) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489084556) (lf 117658213859352) (lf 999917876880851032) (lf 990879889489084556)) (node (lf 58829979639883) (lf 126458870415456) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 1080980466318524500) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 138001058709546) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 442379) (lf 138003608305758) (lf 1409392645)) (node (lf 1035923583015338118) (lf 125351037190168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531272257522516036) (lf 136350985551962) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264484952) (lf 1103472077786349576) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187975) (lf 12483387498) (lf 909804097522712588) (lf 1187975)) (node (lf 1466419) (lf 125357211746404) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8456585270) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 1103490770289606676) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 126452897726554) (lf 828753601639006240) (lf 47832447000599)) (node (lf 55531042021381) (lf 16644522104) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139264549) (lf 126456722964582) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391829) (lf 1103500666699710496) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 15033171992) (lf 12819112095) (lf 12819112095)) (node (lf 14832738507) (lf 1032298) (lf 14832738507) (lf 14832738507)) (node (lf 61030076833839) (lf 8855446079352376918102) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359103) (lf 1130514568956166192) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 15435874315) (lf 828750301493461000) (lf 73735)) (node (lf 95119232770189) (lf 1080990361923141656) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 11543756906) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 1103500665089097736) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731789) (lf 136352327729163) (lf 855785094202769428) (lf 2214731789)) (node (lf 16644571321) (lf 10469851226) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034719) (lf 1008922877246570580) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 1130507970141470742) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 1080987065200279648) (lf 855785095410728998) (lf 48929945346057)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 1026932871938129996) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 1130512369127571492) (lf 3473755) (lf 3473755))) (node (node (lf 106113677910173) (lf 126455380754456) (lf 106113677910173) (lf 106113677910173)) (node (lf 6375989319) (lf 116560716202068) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138928) (lf 1080987063388209242) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9328574488) (lf 134705074077790) (lf 9328574488) (lf 9328574488))))) (node (node (node (node (lf 155659) (lf 9060728856) (lf 1103500669115629636) (lf 155659)) (node (lf 15235063971) (lf 123158187999256) (lf 15235063971) (lf 15235063971)) (node (lf 1974477) (lf 963882481986748492) (lf 1974477) (lf 1974477)) (node (lf 2023635) (lf 1035951068054077536) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 123156846174304) (lf 5534689831825006821388) (lf 1155211)) (node (lf 7449468967) (lf 11544002614) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 1080976068271767606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 1130496974353940492) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 828753600967917590) (lf 10403094675)) (node (lf 105565935485086) (lf 15302230116) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 12483281002) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1130507970409906202) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397525) (lf 136347495776267) (lf 104465953521726) (lf 88521223397525)) (node (lf 13356277897) (lf 14362165334) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642341) (lf 8412724220483030745172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391851) (lf 1103492970520854566) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 123155772432480) (lf 1130522267282505802) (lf 1204363)) (node (lf 125355869642884) (lf 1035944469373550616) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151171) (lf 1008923975818674262) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 1117019159881777254) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 126452897726518) (lf 7453160222693544607756) (lf 7527046280383705464964)) (node (lf 1369155862660497424) (lf 12886425756) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12691900407449987481624) (lf 131948912263222) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3260687) (lf 1103464382010146836) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1035945568885194763) (lf 8191327228716233981974) (lf 117108525670547)) (node (lf 13356277955) (lf 16107044918) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 123158187999322) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 1103478676466827296) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 126454307012632) (lf 999907975907491910) (lf 2214846491)) (node (lf 927853687049044106) (lf 15033417824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 1080980467258097748) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 1130514568553513002) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630683653) (lf 1572999) (lf 5460866824533992112136) (lf 4630683653)) (node (lf 1342130966160039946) (lf 1026943867054456856) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119311307530437) (lf 123156845903968) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775325369) (lf 1130496974085505032) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 12483280907) (lf 7969669061156398088212) (lf 1302667)) (node (lf 417829) (lf 112160655884364) (lf 417829) (lf 417829)) (node (lf 1558297154224209946) (lf 112163072458828) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 1130525562193559572) (lf 3522841) (lf 3522841))) (node (node (lf 84023517546404981246148614) (lf 9329000538) (lf 999900283084193824) (lf 84023517546404981246148614)) (node (lf 11953940565910645915652) (lf 14362869846) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603336999258325028) (lf 12885934186) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 1103512761327796256) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 16107044888) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 12483657782) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 8855464093750886432854) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473791) (lf 1130525564072607792) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 16644104312) (lf 7969741112153366380552) (lf 1122439)) (node (lf 130304007577741) (lf 136347898544152) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151174) (lf 12482986038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884026638398) (lf 134699302060040) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288604689) (lf 954875276826345483) (lf 999900282278887444) (lf 3288604689)) (node (lf 1126004372998078618) (lf 123155772162144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701903) (lf 117660227453014) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 1130512368188047382) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 123153758814219) (lf 972878685722574886) (lf 48930482233353)) (node (lf 1630279) (lf 131955086458956) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1117004865827848268) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 1103503965503078436) (lf 3375457) (lf 3375457))) (node (node (lf 123705863938193) (lf 11543756824) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695943) (lf 12483657834) (lf 1695943) (lf 1695943)) (node (lf 16175194289) (lf 1080989262411497562) (lf 16175194289) (lf 16175194289)) (node (lf 12885098507) (lf 134706147819630) (lf 12885098507) (lf 12885098507))))) (node (node (node (node (lf 548883) (lf 1278091) (lf 1103512763743715396) (lf 548883)) (node (lf 12013887651) (lf 131954281152536) (lf 12013887651) (lf 12013887651)) (node (lf 16174915729) (lf 1080976072298594380) (lf 16174915729) (lf 16174915729)) (node (lf 2056371) (lf 9150666047623862812768) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 131952938975243) (lf 6124985642184786214924) (lf 1155085)) (node (lf 12819243183) (lf 117659288174678) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 1035944469373550646) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 1103486371706159116) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 1080980468130512980) (lf 828759098526138390) (lf 12013723795)) (node (lf 106115691323553) (lf 16644407416) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315872) (lf 963886881375436884) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 1130514567479771162) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230805) (lf 1117024657037197323) (lf 999906881764573252) (lf 121506572230805)) (node (lf 1777861) (lf 15033172058) (lf 1777861) (lf 1777861)) (node (lf 1621361844068098150) (lf 1008922873220038740) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244399) (lf 1130525563401519142) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 10469851147) (lf 1103512764146368586) (lf 1597587)) (node (lf 10847144907794593103878) (lf 116556688949272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 1080981569856733270) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 1103458883646619656) (lf 7986798679) (lf 7986798679))) (node (node (lf 253963) (lf 8456159239) (lf 828753600296828940) (lf 253963)) (node (lf 132504104607919) (lf 12483526746) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272279) (lf 1080987063388209206) (lf 15101272279) (lf 15101272279)) (node (lf 3195157) (lf 1103472078591655956) (lf 3195157) (lf 3195157))) (node (node (lf 116558702747794) (lf 1117010364392734806) (lf 8781650060673777647638) (lf 116558702747794)) (node (lf 13624729795) (lf 14228602964) (lf 13624729795) (lf 13624729795)) (node (lf 7181459523) (lf 136352327729242) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 1103486373048336416) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 1409048) (lf 1071978764487688286) (lf 2080595991)) (node (lf 113263322349706) (lf 136354743648356) (lf 113263322349706) (lf 113263322349706)) (node (lf 1957999) (lf 1035945568885227606) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 1130534359763107882) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 13690830859) (lf 828743704423596040) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 1117015860944044056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330671253) (lf 1117018063457157220) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905573990584) (lf 138001058430984) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433735) (lf 12885639179) (lf 7969714097152671875092) (lf 1433735)) (node (lf 11437512784544503578662) (lf 116558702395476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 123158188736608) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 1130488178931875862) (lf 3277083) (lf 3277083))) (node (node (lf 963857191810515078) (lf 136347495645195) (lf 972865487422292000) (lf 963857191810515078)) (node (lf 125907840311491) (lf 15436611686) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 7896161338824648720460) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 1103475378200330276) (lf 3490135) (lf 3490135))) (node (node (lf 8191210140627843104918) (lf 12483657752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931085) (lf 117659287601206) (lf 13758931085) (lf 13758931085)) (node (lf 131957436235950) (lf 1035945570495938646) (lf 131957436235950) (lf 131957436235950)) (node (lf 10469179403) (lf 134702926594110) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 1122313) (lf 1106046) (lf 7969786148149640167432) (lf 1122313)) (node (lf 1062946280693907596) (lf 1573020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110881991) (lf 12483280950) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 1103463281961631756) (lf 3219847) (lf 3219847))) (node (node (lf 1187981) (lf 1026932871938015243) (lf 8191246162823429537812) (lf 1187981)) (node (lf 1564735) (lf 131951865233514) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 131953878499418) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 1130525562327777302) (lf 3260715) (lf 3260715))) (node (node (lf 1270031589404983306) (lf 125352782102539) (lf 7969849215037097885734) (lf 1270031589404983306)) (node (lf 12027736550504384708614) (lf 14227816532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941351) (lf 8265105231896812109908) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 1130534359360454692) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079196) (lf 8456159256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14966972619) (lf 112163072344140) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 1080990361923141722) (lf 974899) (lf 974899)) (node (lf 9060433944) (lf 1103490773108179006) (lf 9060433944) (lf 9060433944))))) (node (node (node (node (lf 1138821) (lf 12886179851) (lf 1103500669249847366) (lf 1138821)) (node (lf 6778298403) (lf 1008918473160097816) (lf 6778298403) (lf 6778298403)) (node (lf 16175079569) (lf 116559776006228) (lf 16175079569) (lf 16175079569)) (node (lf 9224480056518695862450) (lf 1117018059967381604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 11543756807) (lf 7010429357724455305228) (lf 95118293082253)) (node (lf 16040452267) (lf 131952939335792) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 116556688949302) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 1130512367516958732) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 116557293273172) (lf 999900282413105174) (lf 7748434236364146507923)) (node (lf 106115624272032) (lf 13690830902) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025179297) (lf 1080980471687282772) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178821) (lf 137999044902938) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682637) (lf 1277976) (lf 1071965575314260038) (lf 121506840682637)) (node (lf 1663051) (lf 16107044954) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1026937271729553492) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375473) (lf 1130534359494672422) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 136349911810059) (lf 134704670769240) (lf 872488965)) (node (lf 95668720124038) (lf 117654858416152) (lf 95668720124038) (lf 95668720124038)) (node (lf 1744981) (lf 125355869110362) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1130485978969063432) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 12483354714) (lf 7453340366678639755276) (lf 647199)) (node (lf 132504104607889) (lf 116561118724180) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 1117019159478976566) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 1130500273425743892) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 123151745499147) (lf 7969786158045244817434) (lf 1237015)) (node (lf 15235375299) (lf 15302344804) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1035953271506518116) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 1103490771094913056) (lf 3440973) (lf 3440973))) (node (node (lf 6375596055) (lf 13690830872) (lf 6375596055) (lf 6375596055)) (node (lf 182524098199564) (lf 136354877866086) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129856929839) (lf 117656200626262) (lf 62129856929839) (lf 62129856929839)) (node (lf 3539321) (lf 1103489672657010736) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 7305586267904576503816) (lf 13221601413)) (node (lf 837765199679471754) (lf 1080989262411497496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002017000365523092) (lf 1117019162968784998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 1103490769484300296) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 126456723202150) (lf 8191102047635353419796) (lf 1695919)) (node (lf 16644571321) (lf 1026938373254447190) (lf 16644571321) (lf 16644571321)) (node (lf 1008927826794610844) (lf 136352328269944) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277089) (lf 1103478675795738646) (lf 3277089) (lf 3277089))) (node (node (lf 13745439023113) (lf 9329164378) (lf 8191264186018032074788) (lf 13745439023113)) (node (lf 13758931077) (lf 1572990) (lf 13758931077) (lf 13758931077)) (node (lf 57731273482279) (lf 9150539935839179931724) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342681) (lf 1103486373316771876) (lf 3342681) (lf 3342681))) (node (node (lf 1297054836638023696) (lf 117659287601176) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1695823) (lf 131952938975286) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1117010363788755030) (lf 131407076245678) (lf 131407076245678)) (node (lf 1138712) (lf 138001998348358) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1188963496369373188) (lf 12886310923) (lf 101164197412872) (lf 1188963496369373188)) (node (lf 3288719403) (lf 1278042) (lf 3288719403) (lf 3288719403)) (node (lf 135804250415255) (lf 12885639222) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 1130488178260787212) (lf 3285391) (lf 3285391))) (node (node (lf 11879587985) (lf 1080976068271767563) (lf 8781650059574266019860) (lf 11879587985)) (node (lf 11732696719070564040734) (lf 1409078) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162959) (lf 1035953271103864932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244337) (lf 1130491477735243802) (lf 3244337) (lf 3244337))) (node (node (lf 87421711769747) (lf 1080990363735162982) (lf 8781650069469870669862) (lf 87421711769747)) (node (lf 15503777987) (lf 14227947604) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846502) (lf 963886876946251860) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 1130500274633703462) (lf 3457381) (lf 3457381))) (node (node (lf 2617548835) (lf 123157785346072) (lf 2617548835) (lf 2617548835)) (node (lf 16040845519) (lf 123158188621920) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 8456585306) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125353654517784) (lf 1130522266477199422) (lf 125353654517784) (lf 125353654517784)))))) (node (node (node (node (node (lf 286725) (lf 131950724382744) (lf 1130534361105285182) (lf 286725)) (node (lf 11208532131) (lf 116561118134296) (lf 11208532131) (lf 11208532131)) (node (lf 1974479) (lf 136352328155256) (lf 1974479) (lf 1974479)) (node (lf 2007219) (lf 9150612004428334268512) (lf 2007219) (lf 2007219))) (node (node (lf 221195) (lf 11543461899) (lf 972852293282758664) (lf 221195)) (node (lf 4228243499) (lf 16107405424) (lf 4228243499) (lf 4228243499)) (node (lf 8191327264458147414166) (lf 136352327729206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 1103473177566429196) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 963886877818667092) (lf 720658410730946582) (lf 1812111379)) (node (lf 105565935583406) (lf 14362706006) (lf 105565935583406) (lf 105565935583406)) (node (lf 123160269275294) (lf 1080990366889279590) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 1130500273828397082) (lf 3522869) (lf 3522869))) (node (node (lf 837756402579759242) (lf 131948912394251) (lf 101166881767472) (lf 837756402579759242)) (node (lf 8486466157489704943750) (lf 123159664394326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 1080980466318393428) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 1130511269750145062) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204359) (lf 117658214293590) (lf 1103512763877933126) (lf 1204359)) (node (lf 94569074278532) (lf 963886874261880856) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 1117009267364134996) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 126452293779558) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 123154362794038) (lf 8191020978444014092300) (lf 112711552966797)) (node (lf 1450033) (lf 10469851190) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565912) (lf 125351037190198) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162383) (lf 134699570495500) (lf 3162383) (lf 3162383))) (node (node (lf 5704458261) (lf 1008923973604081750) (lf 7969885235038023893014) (lf 5704458261)) (node (lf 5033730115) (lf 15301640246) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 1026938375670366294) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 1130494776672829472) (lf 3211591) (lf 3211591))) (node (node (lf 990878240020267148) (lf 10469720088) (lf 118759604682840) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 15033253984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 1117009263874359380) (lf 16175177957) (lf 16175177957)) (node (lf 3359091) (lf 1130507971483648042) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 1523719) (lf 1130534363252768862) (lf 2483134469)) (node (lf 1400875) (lf 7114276888) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 11543756890) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161192) (lf 1130493675550572552) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302673) (lf 131953878499339) (lf 8781559983183671934988) (lf 1302673)) (node (lf 450611) (lf 12886179946) (lf 450611) (lf 450611)) (node (lf 50033349713947) (lf 1117024657037197366) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 1130512368053829652) (lf 3408153) (lf 3408153))) (node (node (lf 47832446984211) (lf 126453166162010) (lf 7969741125347505913888) (lf 47832446984211)) (node (lf 11953940565911115702338) (lf 1523838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 57731139018789) (lf 1080990367291932774) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 1130522264463933472) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 15301640216) (lf 14966595743) (lf 14966595743)) (node (lf 15906480331) (lf 136355548954736) (lf 15906480331) (lf 15906480331)) (node (lf 69826438324303) (lf 9150593984532266614870) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 1103500667773452336) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 15436177510) (lf 7969714090555602108424) (lf 188423)) (node (lf 130303739125901) (lf 126452293746712) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1117024660526923888) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640414) (lf 1130522262853320712) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288473613) (lf 12886007934) (lf 882806691967041556) (lf 3288473613)) (node (lf 105015911211163) (lf 131951865233498) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001999) (lf 1117009268303659092) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 1103489670912180246) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 1117015860944044043) (lf 882806693175001126) (lf 18143619751945)) (node (lf 125907840311429) (lf 125358016593996) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1117004865827717196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 1103492970386636836) (lf 3490139) (lf 3490139))) (node (node (lf 123705863954589) (lf 11543592984) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449731143) (lf 117660227829846) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 1117015860944044122) (lf 202317723713584) (lf 202317723713584)) (node (lf 12483354648) (lf 138003608961118) (lf 12483354648) (lf 12483354648))))) (node (node (node (node (lf 286731) (lf 1277959) (lf 1103503967650562116) (lf 286731)) (node (lf 11476983971) (lf 125357211287576) (lf 11476983971) (lf 11476983971)) (node (lf 1679505) (lf 112161729495116) (lf 1679505) (lf 1679505)) (node (lf 2023603) (lf 1080987063388291168) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 11543592967) (lf 5682263784414951669772) (lf 1269899)) (node (lf 7449600047) (lf 12483657884) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 1117004865827602486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 1103478675124649996) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 1026937269984591883) (lf 7969741119849947774998) (lf 12013707411)) (node (lf 105015844126878) (lf 15436447846) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 131953878614128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 1103489671180615706) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 136348770959466) (lf 1071961177267748926) (lf 88521223397517)) (node (lf 1777863) (lf 131955757547606) (lf 1777863) (lf 1777863)) (node (lf 13282196226605860044900) (lf 8486511196778003169364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3441003) (lf 1130514568285077542) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 125354795688036) (lf 1130525565817438282) (lf 1335435)) (node (lf 1368103) (lf 116555346771992) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 1026938374328189014) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 1117024657037197418) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 7113981959) (lf 7969669056758351577100) (lf 253969)) (node (lf 1369155862660497424) (lf 112162669559884) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123709622509781) (lf 8456454198) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 1130485979774369812) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 117656804737110) (lf 972859989864153110) (lf 117108525670533)) (node (lf 13624713411) (lf 1032246) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 125357211287642) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 1130500274231050272) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 10469851160) (lf 8781650087062056714310) (lf 2214846487)) (node (lf 927853687049044106) (lf 126459138850916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 1117009264277127252) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 1130522265135022122) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 1572875) (lf 7969624018563054534664) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1035951066443415576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307530389) (lf 1080987067414872160) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905708437720) (lf 1103478674856214536) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433739) (lf 12483387518) (lf 8191029990041315360788) (lf 1433739)) (node (lf 303125) (lf 963886878959517780) (lf 303125) (lf 303125)) (node (lf 1558295504352788506) (lf 116561118969940) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 134700107366420) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279848181766) (lf 131950455947354) (lf 101165808025632) (lf 84023517546408279848181766)) (node (lf 14295802051) (lf 1572954) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 1117024661869101168) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 1130534359092019232) (lf 3359063) (lf 3359063))) (node (node (lf 12819095703) (lf 16643981336) (lf 12819095703) (lf 12819095703)) (node (lf 121509793849485) (lf 12886310966) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192058063) (lf 9150611998930776129622) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506559) (lf 134701986414640) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1237127) (lf 16643981323) (lf 8191102041038283653128) (lf 1237127)) (node (lf 130303739076749) (lf 1409180) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 126456320278582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 137997836943368) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 112159246467148) (lf 101165002719252) (lf 9731940489)) (node (lf 1126004372998013082) (lf 125354795581540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451415) (lf 123157785346138) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 1130514567211335702) (lf 3162411) (lf 3162411))) (node (node (lf 10330573015638421454868) (lf 125351439925259) (lf 999900283486847014) (lf 10330573015638421454868)) (node (lf 56630687948871) (lf 136353133035596) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 9150666036628746534988) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 1130525563267301412) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454621) (lf 12885344280) (lf 123708011454621) (lf 123708011454621)) (node (lf 1827023) (lf 131953878990960) (lf 1827023) (lf 1827023)) (node (lf 132507124990128) (lf 1117018059967332442) (lf 132507124990128) (lf 132507124990128)) (node (lf 112155286503435) (lf 138004682702958) (lf 112155286503435) (lf 112155286503435))))) (node (node (node (node (lf 548899) (lf 11544002699) (lf 1130534361507938372) (lf 548899)) (node (lf 15235113123) (lf 136352327729176) (lf 15235113123) (lf 15235113123)) (node (lf 1974497) (lf 1117004869317623884) (lf 1974497) (lf 1974497)) (node (lf 1859795) (lf 1080987064327864416) (lf 1859795) (lf 1859795))) (node (node (lf 1206973497100812292) (lf 131952939196528) (lf 6272559594774731063308) (lf 1206973497100812292)) (node (lf 16040468655) (lf 11544002650) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 116555346772022) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 1130507969470382092) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 7969786155846221561878) (lf 14161207443)) (node (lf 106115288670369) (lf 1409150) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556769312) (lf 116561118183508) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309887) (lf 1130522264061280282) (lf 3309887) (lf 3309887))) (node (node (lf 121506572230797) (lf 131950724497520) (lf 972886383511928902) (lf 121506572230797)) (node (lf 1613961) (lf 15301640282) (lf 1613961) (lf 1613961)) (node (lf 1621361844068098148) (lf 1026937270387376212) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3285391) (lf 134701315325990) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 10470121578) (lf 1130534361910591562) (lf 1597603)) (node (lf 10847144912192639614982) (lf 117653784674328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430134467) (lf 1117010366875762774) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1130480481410842632) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 9060728886) (lf 7453250294686092181516) (lf 385035)) (node (lf 106114751766673) (lf 125356809093220) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 123153758814262) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 1130494775867523092) (lf 3227925) (lf 3227925))) (node (node (lf 116558232961156) (lf 1117010364661170262) (lf 828752501724708890) (lf 116558232961156)) (node (lf 14161600707) (lf 14362820694) (lf 14161600707) (lf 14161600707)) (node (lf 7181459491) (lf 12885934170) (lf 7181459491) (lf 7181459491)) (node (lf 3293515) (lf 1130507970812559392) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 442392) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 15301853284) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 117654858448982) (lf 62129856929895) (lf 62129856929895)) (node (lf 3449251) (lf 134702523875376) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 14228185172) (lf 7969660047360073564168) (lf 13221568645)) (node (lf 783720904639398026) (lf 123153758814232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 125355869323364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 1103486371437723656) (lf 2056379) (lf 2056379))) (node (node (lf 1695879) (lf 123158187999243) (lf 828752501322055700) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1080980469271363668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 125357211992164) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 1130491477466808342) (lf 3178785) (lf 3178785))) (node (node (lf 117657878806662) (lf 8456454151) (lf 828753601907441700) (lf 117657878806662)) (node (lf 125908377182403) (lf 1572970) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 954875277229064268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539287) (lf 1130496975964553252) (lf 3539287) (lf 3539287))) (node (node (lf 1318945) (lf 12886310936) (lf 1318945) (lf 1318945)) (node (lf 14832738445) (lf 11543461942) (lf 14832738445) (lf 14832738445)) (node (lf 1080995317645164718) (lf 1117010363385987158) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 10470121496) (lf 138001461477438) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 9739988966106397196292) (lf 1032203) (lf 891813890416492552) (lf 9739988966106397196292)) (node (lf 1062944631225090188) (lf 13691486284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653084887) (lf 112163071557686) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227907) (lf 1130484879725854732) (lf 3227907) (lf 3227907))) (node (node (lf 10805715081) (lf 1026932874555457612) (lf 8191264177221939052564) (lf 10805715081)) (node (lf 69823216672815) (lf 136349911810154) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 12483280986) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 134700241584150) (lf 3309867) (lf 3309867))) (node (node (lf 10404368998033136959498) (lf 125353654730852) (lf 8191246172719034187814) (lf 10404368998033136959498)) (node (lf 12027736550504854511622) (lf 123159530176596) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143297191) (lf 8412679184486756958292) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 1103475378334548006) (lf 3375461) (lf 3375461))) (node (node (lf 1008911880453079184) (lf 12886425624) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16040714443) (lf 116561118855252) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 126452293746778) (lf 811091) (lf 811091)) (node (lf 6039994379) (lf 1130512370872401982) (lf 6039994379) (lf 6039994379))))) (node (node (node (node (lf 1204357) (lf 12886179979) (lf 1103503967784779846) (lf 1204357)) (node (lf 6778298373) (lf 1026932871938015256) (lf 6778298373) (lf 6778298373)) (node (lf 1080987069697327248) (lf 1008922876307046484) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2040053) (lf 9150666049822886068324) (lf 2040053) (lf 2040053))) (node (node (lf 112710479126669) (lf 11543756811) (lf 7231790286609372577804) (lf 112710479126669)) (node (lf 12819226791) (lf 136350985846904) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769429) (lf 117653784674358) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 1103492968776024076) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 116556688949259) (lf 101165136936982) (lf 1220629)) (node (lf 106115624206496) (lf 14227767350) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321377) (lf 1117009268706312276) (lf 15101321377) (lf 15101321377)) (node (lf 3195205) (lf 1130534358689366042) (lf 3195205) (lf 3195205))) (node (node (lf 121506572181645) (lf 11544002584) (lf 972888582535184458) (lf 121506572181645)) (node (lf 50033081294923) (lf 16643981402) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 1035944469642133588) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408241) (lf 1103478677137915946) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 136349911965816) (lf 1103512765085892696) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1117010363385823256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369429) (lf 126455380754522) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 1130488177992351752) (lf 16577781975) (lf 16577781975))) (node (node (lf 647215) (lf 12482985995) (lf 7969849200743446724620) (lf 647215)) (node (lf 864788446912544912) (lf 117660630351958) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 126452293746742) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 134702523645972) (lf 3227927) (lf 3227927))) (node (node (lf 47830433718291) (lf 125353386082394) (lf 882806692369694746) (lf 47830433718291)) (node (lf 1613893) (lf 15436562534) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 125357211336804) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 1130512368859136032) (lf 3457357) (lf 3457357))) (node (node (lf 6375858207) (lf 14227767320) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 15436071014) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574823) (lf 8412724221582542372950) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 1103490772168654896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 7969669054559328321544) (lf 11074183301)) (node (lf 97318390292645) (lf 1117018059967332376) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 126455380951142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 1130512367248523272) (lf 2007261) (lf 2007261))) (node (node (lf 7600842271574581133446) (lf 12885770251) (lf 7969759133148945661972) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 117658214023254) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 12886425726) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1130500273559961622) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346069) (lf 1026943869671735392) (lf 828755801064947750) (lf 48929945346069)) (node (lf 15369674949) (lf 116561923440716) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 8265105227498765598796) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 1130507971080994852) (lf 3359067) (lf 3359067))) (node (node (lf 10625756950164884619280) (lf 11543461912) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 136350985551926) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 1026943867054456922) (lf 1974385) (lf 1974385)) (node (lf 11543830552) (lf 134703731900490) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 1188963496839159814) (lf 116559776374868) (lf 1071957875511640072) (lf 1188963496839159814)) (node (lf 3288719399) (lf 15033663584) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 123158187999286) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 1103469879031496716) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 1080976070084001868) (lf 7969687076654419230742) (lf 1319057)) (node (lf 11732696719070564040734) (lf 1523884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162911) (lf 125356808683620) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260721) (lf 1130493676758532122) (lf 3260721) (lf 3260721))) (node (node (lf 102815008792731) (lf 1117019160485757030) (lf 7969786166841337839658) (lf 102815008792731)) (node (lf 14430101703) (lf 131955623329876) (lf 14430101703) (lf 14430101703)) (node (lf 1071983720075411622) (lf 1008922871206723668) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506533) (lf 134702523793446) (lf 3506533) (lf 3506533))) (node (node (lf 2885984291) (lf 125356808634392) (lf 2885984291) (lf 2885984291)) (node (lf 1695949) (lf 125357211877476) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 131949851967578) (lf 2023669) (lf 2023669)) (node (lf 126452897726488) (lf 1103503967247908926) (lf 126452897726488) (lf 126452897726488)))))) (node (node (node (node (node (lf 548869) (lf 136348502523928) (lf 1103490773510832196) (lf 548869)) (node (lf 11476967587) (lf 117660629778456) (lf 11476967587) (lf 11476967587)) (node (lf 16175079631) (lf 12886311038) (lf 16175079631) (lf 16175079631)) (node (lf 2056439) (lf 1026943868799320160) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 11543863386) (lf 8781623031379431981064) (lf 352267)) (node (lf 7449468971) (lf 16644276344) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 12885934134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 1130494775330652172) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 116557292978260) (lf 7969732112650693017622) (lf 1812127763)) (node (lf 105565935583390) (lf 1409114) (lf 105565935583390) (lf 105565935583390)) (node (lf 1008928926440472734) (lf 126456320475238) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 134702523695130) (lf 3359031) (lf 3359031))) (node (node (lf 837755303000948874) (lf 131950724382826) (lf 7969849220534656024624) (lf 837755303000948874)) (node (lf 1630405) (lf 125358687682646) (lf 1630405) (lf 1630405)) (node (lf 66527500755045) (lf 1117009263874228308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 1103490771497566246) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335431) (lf 10469720075) (lf 1130534361642156102) (lf 1335431)) (node (lf 125355869642914) (lf 1008922871206674456) (lf 125355869642914) (lf 125355869642914)) (node (lf 5704933395) (lf 116559776301140) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 9150666050922397696102) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 123151745204235) (lf 666609717644263436) (lf 6346382602072256233604)) (node (lf 167129056133136) (lf 131951865233462) (lf 167129056133136) (lf 167129056133136)) (node (lf 12691900403601495457816) (lf 126450683035702) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3211535) (lf 1103512759985618956) (lf 3211535) (lf 3211535))) (node (node (lf 5704425477) (lf 1026938372113596502) (lf 8191246163922941165590) (lf 5704425477)) (node (lf 5033746499) (lf 15435874358) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 117660629942358) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1103475377931894816) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489035404) (lf 123155772080152) (lf 1071975470918910040) (lf 990879889489035404)) (node (lf 99740291179273090748661770) (lf 131956428636256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 116556689129556) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 1130511270018580522) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 1523851) (lf 134706147213416) (lf 4630618117)) (node (lf 1342097980609806346) (lf 131948912263192) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531270608053633044) (lf 1026943871886327904) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 1103473177297993736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 136351925075979) (lf 5903633724897170210836) (lf 1433745)) (node (lf 12550824099) (lf 136352328024184) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 131949851967542) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424537) (lf 1130514567077117972) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 7114276871) (lf 891813892027105312) (lf 84022336846697872777953286)) (node (lf 11953868503918561476612) (lf 13691781196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603338648727339076) (lf 131954281152618) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 1130525562998865952) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 15435874328) (lf 10671579287) (lf 10671579287)) (node (lf 13758980237) (lf 16107159664) (lf 13758980237) (lf 13758980237)) (node (lf 69826438291535) (lf 1008923972731666518) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408255) (lf 1130522265537675312) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 1106026) (lf 720650714149552136) (lf 319495)) (node (lf 97318390243469) (lf 1117024657037197336) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 136350985601144) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 1103503963624030216) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731785) (lf 12885934091) (lf 891813891221798932) (lf 2214731785)) (node (lf 102816351084699) (lf 10470015066) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701911) (lf 117660227158102) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 1130511268676403222) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 1117015862219309152) (lf 891813892429758502) (lf 48930482233365)) (node (lf 125908377182341) (lf 126457528238156) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 9150593979034708475980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 1130514568150859812) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454623) (lf 131952938975256) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449862223) (lf 12483657818) (lf 7449862223) (lf 7449862223)) (node (lf 202317723664432) (lf 123153758814298) (lf 202317723664432) (lf 202317723664432)) (node (lf 12482445323) (lf 16443179112) (lf 12482445323) (lf 12482445323))))) (node (node (node (node (lf 548875) (lf 1278087) (lf 1130525565414785092) (lf 548875)) (node (lf 12013854883) (lf 126456722931736) (lf 12013854883) (lf 12013854883)) (node (lf 16175079629) (lf 1008918478260535372) (lf 16175079629) (lf 16175079629)) (node (lf 2056419) (lf 1117015860944126048) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 11543830634) (lf 5903624713299868942348) (lf 1400971)) (node (lf 11879702699) (lf 112161730035788) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 112158642372662) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1130500272888872972) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 8191102048734865047574) (lf 14161191059)) (node (lf 106115691389105) (lf 1409130) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818520) (lf 954875284074168396) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211583) (lf 1130511268944838682) (lf 3211583) (lf 3211583))) (node (node (lf 121506840682651) (lf 9060728938) (lf 909834889216999492) (lf 121506840682651)) (node (lf 1630345) (lf 136353804124246) (lf 1630345) (lf 1630345)) (node (lf 1621357445551800420) (lf 8855446078252865290324) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3457387) (lf 1103500667102363686) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 126454307315814) (lf 134703731245130) (lf 1597579)) (node (lf 56628540203047) (lf 1080980466318344216) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430150867) (lf 1035945573582946390) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 136347898544234) (lf 8523800663) (lf 8523800663))) (node (node (lf 385041) (lf 7113981963) (lf 7453178237092054122508) (lf 385041)) (node (lf 106114751783085) (lf 116560716070996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384981) (lf 1035951066443415606) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 1130488178797658132) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 117654858416139) (lf 8781623039076013375510) (lf 85771907383428)) (node (lf 14161584323) (lf 1573050) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 12885770330) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 134702523744288) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 136349911810072) (lf 999910174930747466) (lf 4228128799)) (node (lf 113263389532298) (lf 15301689444) (lf 113263389532298) (lf 113263389532298)) (node (lf 15906480301) (lf 1008923970718351446) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 1130525563669954602) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 1573003) (lf 5534689829625983565832) (lf 9463472261)) (node (lf 102816082665643) (lf 123152416636952) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237781) (lf 1117015864433901664) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708437688) (lf 1130500272620437512) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695883) (lf 117660630179926) (lf 675621314945531924) (lf 1695883)) (node (lf 169328146415636) (lf 1026937273742819412) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305045) (lf 117660630597718) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 137998642249748) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 131950724382810) (lf 1071957877122252832) (lf 84023517546408279781031942)) (node (lf 15369543875) (lf 15033958496) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260036) (lf 131954281267312) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408215) (lf 1103473179177041956) (lf 3408215) (lf 3408215))) (node (node (lf 14966579351) (lf 1032216) (lf 14966579351) (lf 14966579351)) (node (lf 130305886871693) (lf 112161729380406) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 1026938371241181270) (lf 132507192058031) (lf 132507192058031)) (node (lf 10470121479) (lf 138000521297968) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 1368199) (lf 16644137080) (lf 7969759126551875895304) (lf 1368199)) (node (lf 792728653582860428) (lf 1278006) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511405016791359471638) (lf 12483117110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 1103512759717183496) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 112156226453515) (lf 1071957876316946452) (lf 10805715085)) (node (lf 1126002723126591642) (lf 1080990364876013670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 126456320278618) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 1103500666028621846) (lf 3195179) (lf 3195179))) (node (node (lf 10330573011789929414664) (lf 125353654567012) (lf 101166210678822) (lf 10330573011789929414664)) (node (lf 12027664488512300269574) (lf 13691240524) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127008828350631) (lf 1117004866230616140) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 134701181108260) (lf 3440993) (lf 3440993))) (node (node (lf 864779649745649808) (lf 112155286749208) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1958095) (lf 136351925502072) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 125352782102618) (lf 974947) (lf 974947)) (node (lf 116553869885451) (lf 1103489673596534846) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483526795) (lf 1103492972668338246) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 12885934104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1843345) (lf 112161729790028) (lf 1843345) (lf 1843345)) (node (lf 1859763) (lf 1117015861346893920) (lf 1859763) (lf 1859763))) (node (node (lf 9887797105876965343236) (lf 136350985674872) (lf 6493920523659648335884) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 123156846313568) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1080980466318344246) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 1103489670241091596) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 891813891356016662) (lf 12013756563)) (node (lf 869299194036617376) (lf 1523766) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321437) (lf 1026937276158738516) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 1130525562596212762) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 136348502573176) (lf 999907981276201030) (lf 88521223348365)) (node (lf 1777801) (lf 15435874394) (lf 1777801) (lf 1777801)) (node (lf 61030076801099) (lf 8855464092651374805076) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309935) (lf 137999850209318) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 131951865233419) (lf 1103503968992739416) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 1008923970718318616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430134419) (lf 117659287928918) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1103463281693196296) (lf 7986667575) (lf 7986667575))) (node (node (lf 647179) (lf 8456159243) (lf 999900281742016524) (lf 647179)) (node (lf 132504104607917) (lf 12483526762) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885015) (lf 125351439925302) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 1130496974890811412) (lf 3326229) (lf 3326229))) (node (node (lf 954848892909928580) (lf 117656804900950) (lf 828753601236353050) (lf 954848892909928580)) (node (lf 15235342531) (lf 1523802) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 1026943873228505184) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 1103489671583268896) (lf 3375437) (lf 3375437))) (node (node (lf 6375596059) (lf 1523736) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 15435907174) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1080981565830021206) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473785) (lf 1103486374122078256) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 5903633718300100444168) (lf 10000375941)) (node (lf 837765199746654346) (lf 1035953265466703896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9003002018649834406036) (lf 126455380787302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 1130507969201946632) (lf 2056429) (lf 2056429))) (node (node (lf 1433759) (lf 125357211287563) (lf 828753600833699860) (lf 1433759)) (node (lf 11437512780695877238806) (lf 1117009266290393172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 12886425706) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 1130494776001740822) (lf 3211553) (lf 3211553))) (node (node (lf 117658348609670) (lf 9060728922) (lf 909828290805055524) (lf 117658348609670)) (node (lf 14295867589) (lf 16107700336) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820014244) (lf 8265096220299510841420) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178841) (lf 1103478676735262756) (lf 3178841) (lf 3178841))) (node (node (lf 53328528793625) (lf 112161729380376) (lf 53328528793625) (lf 53328528793625)) (node (lf 15906480269) (lf 123156845822006) (lf 15906480269) (lf 15906480269)) (node (lf 131957436039342) (lf 9150666042126304673878) (lf 131957436039342) (lf 131957436039342)) (node (lf 1105944) (lf 134703329247300) (lf 1105944) (lf 1105944)))) (node (node (node (lf 9739988966106397196292) (lf 12483657735) (lf 972878683709308936) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 14228357204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881943) (lf 116561118134326) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 1130485979237498892) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 1035940073810214988) (lf 8191327227616722354196) (lf 11879456905)) (node (lf 1432179319744348190) (lf 10470015082) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 105785658228184424664121374) (lf 1117015865373425760) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 137998776467478) (lf 3178801) (lf 3178801))) (node (node (lf 1270064574955216906) (lf 126452897759334) (lf 8191327237512327004198) (lf 1270064574955216906)) (node (lf 98531217821735768159698950) (lf 125358553464916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805189808295) (lf 8855401042256591503444) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 1130496976098770982) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880453062800) (lf 116560715481112) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14966972615) (lf 117660630483030) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 131948912394330) (lf 811059) (lf 811059)) (node (lf 123154362794008) (lf 1130514569895690302) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 1335429) (lf 112160656154700) (lf 1130525565549002822) (lf 1335429)) (node (lf 1315106069256880132) (lf 112157300195352) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1035944474071318612) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1080989263351119972) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 12885344267) (lf 7305577262904345001996) (lf 95118293049477)) (node (lf 16040452263) (lf 11544002686) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332377) (lf 1117010363385823286) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 1130514566540247052) (lf 3244301) (lf 3244301))) (node (node (lf 1677893651) (lf 117656804606038) (lf 1071957876451164182) (lf 1677893651)) (node (lf 106115221553312) (lf 14362001462) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709890961569) (lf 116561118478420) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227973) (lf 1103472079396962336) (lf 3227973) (lf 3227973))) (node (node (lf 720662262378037388) (lf 12483526680) (lf 999910180299456586) (lf 720662262378037388)) (node (lf 50032947060803) (lf 1032282) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545428901930) (lf 8855473099850629562452) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441009) (lf 1130500274902138922) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483101701) (lf 1409035) (lf 1130534362850115672) (lf 2483101701)) (node (lf 126455045701766) (lf 117656200593432) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734814781461) (lf 11543593050) (lf 46734814781461) (lf 46734814781461)) (node (lf 136356019618006) (lf 1103469878763061256) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 81605370723245044590002182) (lf 125356808634379) (lf 7969903243938975268876) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 12886179930) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 131948912394294) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 138001058529300) (lf 3277079) (lf 3277079))) (node (node (lf 30238650343447) (lf 125351037190155) (lf 972878684917268506) (lf 30238650343447)) (node (lf 55531042086981) (lf 1523818) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1117018064799334500) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 1103492970118201376) (lf 3490125) (lf 3490125))) (node (node (lf 10805829787) (lf 14362001432) (lf 10805829787) (lf 10805829787)) (node (lf 182524098150412) (lf 16107044970) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826438324327) (lf 8486511197877514797142) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 1130512369932877872) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 8191029983444245594120) (lf 13221666949)) (node (lf 97318390292621) (lf 125352782102552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 131952938975338) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 1103492968507588616) (lf 1941725) (lf 1941725))) (node (node (lf 1187857) (lf 131954281152523) (lf 828759098391920660) (lf 1187857)) (node (lf 2031801) (lf 1117010365802020950) (lf 2031801) (lf 2031801)) (node (lf 53332690034775) (lf 1035940076964331596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 134702523662358) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768329) (lf 1035951068926492768) (lf 828759099599880230) (lf 18143619768329)) (node (lf 14295801989) (lf 117661435084876) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 9150548943038434689100) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 1103489671851704356) (lf 3391835) (lf 3391835))) (node (node (lf 1297089471455674384) (lf 123156845821976) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6375989323) (lf 11543756854) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 1035951066443415642) (lf 62129856913457) (lf 62129856913457)) (node (lf 11543863320) (lf 138002266783818) (lf 11543863320) (lf 11543863320)))) (node (node (node (lf 79174032212100) (lf 116559776407636) (lf 7969849198544423469064) (lf 79174032212100)) (node (lf 4228259887) (lf 15302099044) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 125357211287606) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 1130491476795719692) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 112158642372619) (lf 828750302432985110) (lf 1450129)) (node (lf 106115691405487) (lf 1573036) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269340878) (lf 1080989267377651812) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309873) (lf 1130494776270176282) (lf 3309873) (lf 3309873))) (node (node (lf 102814874558611) (lf 126452897923174) (lf 1071957877793341482) (lf 102814874558611)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 1108012517094375590) (lf 1026937269984641108) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539301) (lf 138001058676774) (lf 3539301) (lf 3539301))) (node (node (lf 6644080675) (lf 12483117080) (lf 6644080675) (lf 6644080675)) (node (lf 15101190349) (lf 126456723505254) (lf 15101190349) (lf 15101190349)) (node (lf 2056437) (lf 136347898544218) (lf 2056437) (lf 2056437)) (node (lf 9060565016) (lf 1130525565012131902) (lf 9060565016) (lf 9060565016)))))))
set_option maxRecDepth 524288 in
private def p39851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b7476c8ed51de63b4c7768281010e03ac1f384c3110249aa004c65704e201940049273259f0a1c0438fc31e8240b4075928987ce49aa939c599161d00267948f9f1e023ebc7d580eb0502021408383e709860022115c655259d05d632b865524f605d4045822b24e60a749448271259f083412d52cb8caa0c3c1825273845649ec32b8655259606a49398f4d257209c4966c29906194b2e9658fd1251319549448304a59708ac7cd8175011649ec32b8655054a09c414c825b00624a7c78e808525964b1c0758f4d25563fb2965c655053205d4045825b004e49741ed926501ba074482252c784fa4b16033926a845705d493d826304ce3ecc7e8808704f608ac0d481d1039a070c8228ef91e9a499403280eb24d54a4e94986e0a55306cc0a34309831a4aca115c30904554a6e1bf857886130c24069929b255239c294dc17524f60c2414e8f9b01a6099c94d8fd0a55305d402c925d00fd4a963de86e0861305d493d82671fa2098c7d9805924ba4aa48f68e7082eb05d4065830882eb3aa493d92c125723d3407182930106195c0ba8fb304ea4b1418480d103a207340e490451df23c74952815f02b24b1a952c06524ca49cc95280bf050608ec7cd52c98d7619cc3678172861349ec96082930caa0c22963ced11ce2017490852c5a4f64b041498655258a0c269448308a58b3aa493d92c125723d34018929f1e3a05d47d9865704ea08147cd828300ce00d40719273010603640e881cd0766411477c903524ca041c95ec4c325791b363df86ce82eb3aa493d92c125723d3407192730526020c32a825d04b63dcc0188035008a4a7c78e80950d3619bc36692c5061203640e881cd0766411477c9035020e130c0ba52c5a4f64a24960c6570caa09cc13b808f05324b02961c2772583081c12d52bf8f7a1c8a95ec175017e4aee367867b8f7e1a9a004c1750d9e1b4c339867b0d4e1ccc05f800907494ae60e1865505260c4c18452a5820e019495252b781d6076c95ac0bf24d21b52959c655256302340c252af861a0a4c18f52ad818a0af2955c65503860c4418452a980c603ac939827b010e4a8c0e881cd0392411477c8f1d24ca057c953c107017e4a9635286a70d5219bc33986770daa1b3c35e81dd02ea137c0a452a38caa0c32950c0ed00fd4a7e0e49252a5374a6c0b2815f1da23be494ec10902a14a6e075927300ce076c36c86770d2601f294cc6bf0f2a1b9a94bc14700ea4a5635c92938f7a1a3a948c6d7251f1efc359528d82ae0e3c241528b8f8a1e92944c30f1fd94a1e32a9277811e49da942c3c7075d47f604891fca50719fc3745281a41a123293fc04f00fd49f63e3878b8f821e2a93dc65515f949e637480bf0cfe1ab2936c65524d949de14c825684573d3493a8fec844f089c00f822aa4eb19541888304a4e706a432a81ab035a3c7477c808d24d949c61008230a4df19bc3768246a4db04440c4526b854e02fc37b92698f7a1a92933c057014d49961f183df24c7409c9069034a4c3195406880d30619497e3d08f72a4bb195406280c70619496e037829d0f43081411d46878d0e1e8292cc6250cce47268e48642a4ab196430885ff24a9495e07a807ea4ab0d7422a52538caa49460468188a39718948e543078c1e181c2bd4305860e035c182470d8c420d5c26a84548d171a2c386524f841e084430d522b89b248aa326c61d097a1932926c44524971d2432386898d121ee2346c68d0f85492631286688e071f04381468d8d1a1ebc32352478c4a191a922c20b006d490e3a28444a48318c433447078f8a1c1a91fc50f0e861f043b6523d8846111291dc421245148e60a182d4a46f18ec30e84b70c991ea63d485fa8e8b1ed43a2523581fa0c7a364c6890d9148ce3a0875d8f8a1d72385c61d0c991a16342870b05a948c63a0874d8f8a1d32917c65505d60bb41638254a45b0c7415dc2bb05660372915c1e9013a068a914c6370932489e0a1846ca44b183c30091d8a4470d1c00b871b0f7a19b23cdc6650bc21f0c3e2879aa443190c90fc50f243b1ecc3da876ea437187c2a7865f08a948662108442a42f082410382eea42b0bac177808f040e0a6412a5213890211f408d521180d603dc03f41f3899e07cc0f881c30631483e086812e87570ccc1d5520d81220fc419983b2a41704240975209825e00c411452078466481615486e10f7a1bda177c65505dd480e06480d903e1480639491ff8f2a1afa105c2090416186a8fec3f3076547ee31d84fea3f30fec06e51f787da47d60e28500a3e703d48f8c1c103e147be07a91ed80d601fa8f5d1e523cd07de084813083e707dc06281f28ca712fc32951e98c3a194a245c31505810eae04883f107551216245860b0909148629086608a2f145c33051e79cc2130c73451e1870e1212281c091065a478227fc50301b213fa8f2c1c50a3a478e1f68504a3c30f041f483aaa3bf18ac8eec4a30c8d476e2d786110c06476626c8660a3af0e842cf51d58c8a15248e9c7b10eef1f043bb51d1874213328e7c10f023206828e6c403082e03728e5c6450cce47263d791c78f8a1f0a8e2c6290936191a8e1c1190305470630a860b0afe15e48dfc29f047535de6bb8d8f0926370a6bbc497093a35da8dec62b0c8d46ee2188433006d46e62dc85bb017d46de1068297048546d626f8429098d) (ReplayFast.packedGroup 6 0xc406b9252a73f010403c539d837e0c229cdc58723a949b60e3926ca72f023432a9396a733023432a803b007a3a547609397821606440c3526781de499a9cac15f02b63ac41848e748f871f143e192488d671acc3df8690a7273c042cc8f12a723014c93a51e7a3ce38f29c7c3ef01b94e3613d827d1eed4e2e0328e4b02be01f29c4c05124e94d6e1f183df26b54e1e0e4830ca70b042c94f538380da07340a853819e8206b47765349a6923b4c0d58ed4a6f706a479481ab035a3c049368ed898af0a9462b4249849202fc33d86ee8ddb1ef4376527580d64d9a62bc5c7071e4c4400486070c1e160c03581750cae03e403f804f258217b48118c56a4bb0fa41d947d98a12141428c84888cdf0f941ed934d071e4cb22e3d25d02ea4c4475785c70cde0f841f293568cdf05d49888eaf24ba171c075866f1c96021c963466f8caa023c14c825b00624a7c96380851c79171e07586550b8e023c14c825704b64b040138031006a4a7c33792c7010a1f640af8ed28cdf0f6c1f083e7076640b407981d101b9171e075806726f649d41ed83e107ca4df42e3866f0d1e4e04776815f139e17144e45381a41a4d34775803b26ff057c03a537d9f5648347d4537b810e1f640af8ed8a4eb03ac963525da622019c0ba82810012183c303925d24ea4d2c9bd8f41241a160c79e83e50aca218c5db8bbd0b6e4bba9bdc08907c24b1a9bcd1e520594dde1d7934d076a4dd601d8096a6e71eb4372537184024dbe2cc8248a6db3b6475b8e4b26d7056c0a3536981d2039471a525d80d649740e1831101ea07bc03f932f003a494a92ec06b24ba4d9e07c807ea4bb196400e804f253e4b040d18a6c9d5f195403681cd24ea497418680cd01b60a6475780eb01ca4d2c93f8e7e9d5f49b4972806d0cb23abc7948151003a042403f8eb70342392c0b2899aa6cb1b649b0c7ad0d253abe93693611df649b40368151003a00cc084807f07663abc71e8f1302ca16644e45361a4da01b432c865502a2055c00e8033021201fc1d981a10b8e19bc34786d526d24d849b38ec6a6c34d949b053698caa3d049b3c599167d4d960b281671cc239942cc847723ce2b8a9b0d34703b639022e3c06705021a9437080bf263617042e38bc2a6af39849068e5ca68f019c9a3531182ea0a04004865526ae4c449b0806d039a49d418680cd01b60a647bb815124da3bfc79281ab26ba19640198109076606847c6859910622b8c05f84c30d4a3e4c33785050daa4d8e28581dea62319540408085010e3bfc7bb81c926214d5e06f80e91c9201ac9ab536180123b5c032817526ba0a0432a93631eee023c14c825b25fa00c4792929f01d606b477f808526c14d8e0048ed700ca05d49ae8281010e49d479280eb035a4d8605f86a50cde1bdc15685df1f2d4d7e0af81daa6bb0f841f2935b9f1a48347c4535980ca02fc97a814ea6af03a40728e4924fe3a1a9aac45f08d214247c950238abe1594811535381fa148c0fa535181d203949428e34a69f0364186534d812248341d783c71d354d2e07580e91c81352e6a18d450b7a352a9a4c1ad03663bea9a3c03d00e94d167c6856520314d0e3df869ca6834a14743533f9dfe3c4c2b2920d1e214a2e2fd928b0ee94cf602c80a6a6771efc37752f3a5e61b9299cc1ed063d4c26033931a98bb0fdc9844c5798ba315a99bc1ab266b02fc04b86a50f7a1a6a999c08b009e029a998c6551a0e16dc681532f8cb2013c02881a498bb31742db8c58a50b0fa4942532d87c20f9480c46838e5a02fc34186ae8cff1b84374866f0cfe1a3c39592e88cef19dc995c6a9017d4ca605f86a50d5219bc33b868f0e4e4ba69748078a64f1eb4393532584c6095a991c6e90ed21caa990c06700d23e2298fc1f904b54c767a392751fc94c6e1008232a6333efc98bc565064e0dda942c08b25094bde32a92f6a62b0c9c2348376a62715941b85311a4a60a64987c03104b54c3614c825aa6170c24796530989021422983c3e107ca4c167e1920d1f7d4c0e2cc832709860ea2936c08d24d94bfe906901e84570404083929f1e0100260ba80090456195497f92f6a6033c449068f12a5ff0a7497ec65503860c3297dc0750006051a977d2ef017d4be604a82a70d3a4b3e3df86f8a557014403f4a95812219ce1f480dc84574b04943829d00de196432a92ab061a08ec06580d9035207440e4803503f2068c1d9822b0ce63c147e58a951f8519ce03292f90ce6019496752f98cb2068c7808fab1f5e2a562618a9484570734065928704563b62004c29d00de1e8400452f7863e0c12978d2f5017d353e97880be9a8f1eb435e4d459a9e351c2df8d44a5eb1af4979c7ad0d514bc635591ff028d4a6e307860725354bbe35682ab25db19fc37f52eb836606dc77952e9800e0dc2973c5991dd94b9604280871e014b8e02c8224a4cf022c0cb9266a5c31ef435c52df809e4b72953c065254d4b76037807ea5b7019401f80e702be4b6603a92d7817e49a6934868e8013002496ac29d25a701bc11d52d18f2a1b4a339c287010e0f842cc8c3f04921bbc33986a7017e03ac77d84c31e8d49ce14e92a2845700c494f803501b207440e683b31da63bb47798599098630fa004c17500624a7c01a801f0cae0a74045822b04e2195492e830d015603640d481d1039a070c1da83b30012)) (q (ReplayFast.packedGroup 6 0x176c2ba90191e7a4d340af803b28051e8697481bf0392018c3d087230f7a1a3c7aa803f280a4dfc79a54059eaa00fc3d087230f7a1a3ca0592e9037e018ca028f2926ff039c9bf5433851a3ecaa02cf550f421c9c3d686a9276206fc0d480d901ae018c0398087050a02fc073934b1e5a50149f4c59927d13d563d087270f5a1aa40df81c90352018ca128f551eba3c84043828501ce02fa92fd40b0cae17742f685751f523efc7fa828501d20ab23d0d2e901ae034492f94330f42036406580631ece48341d98f63064211a41b74f55a81650947aa5433a4be5016a0592e9037e07240d480d901ae0344065823b006a0ecc7a08ff71f56021ca02525fa8164ba49d881bf039206a4044925f0b323e94794828d284a4b6c7aa542581ae03443d0525fa5d2035c0688063284a50cc2ac931524be15d43d08f62a4bf035c068925ea867036406b80d10486176c1028f72a84b0224a0592e9037e07240d480d901ae50942ed80892816018c2ac93150aea3fd479e94051f5150968028f4d1f66501614292daa5d302d49d881bf0396072493681a900c63b5c76a8ee31de6502c07394291db2021c14280bf0d4a1aa43de87ad0d1e1c9ca028eed0b324ba477c540581b2035c06880cb00c648341d98eeb006a0c849f6c2430ab20dc2974c0d901ae018c2ed85750ab24ba477553eb835250da05ac1bf0396072493681a901ae018c9f58ed51dc63bcc07382892852509405a531f8f7a501244fc0d7019619549388231263e3b6205ad26d03924fac7718289037e3b5407380b500c60c7476e889f28654fae0df807327d64fb4a1ec0e726963cb29f6c0b5037e072c93681a901b2032c031943d05124a5c9f3815f1d623d1c9cb8e7f010651049f686e8a883035c065865524e208c4a1fd31f1e514a5e03192fb0ed21ba41188011000a4a5a9f5c0b5037e072c0d480d70196018c32a943d051250fc9f58f4702be4bec3b486e924e208c498f8faea5f7018c34b86c125f550fea1e8289016a06fc0d480d700c6039c0708e7f272e504c7588f2902b6040c9389299028d4faea1e8289016a06a406c80d700c64fac3ca86ab0dce08c411b800d0ab202fc2ed943987ce49929f5d43d016a50fca1c93eb16594bce9798236a7d706fc06c80d727d550fe05a8b20a87b02d40e481bf039606a403193991e6a3ffc073815f00ea1a3c34986950f7a1eb43ca86b90db250e40a68cad09ce0772a1dcf41241a3cf2a1cc6db0d7e06a4031815f029a137c0ee54378cc60beaa1ac7950e2550b60d4935e816b02d40df81c924da018c32a8ed51dc6039c144942d063a509c45c9433a4da072c7799429035249aaa16d26d03963bcca1481c91dc60a240df8ed501ce06a406b8063284b50b405f86a50f7a1a6ca1294319cee50be01d8094a84b49b40e58ef3285207247718289037e3b5407381a900c6035ca1680bf0d4a1ef436a93971d5a0594a12542d810e020c76c942ba82639daa14c3df07c63bb49068eea816b06fc0e480d700c60b449cc8f3501ce057c03a868f0d221ef43df86a50d721a74a1480b504fa0a0c7dc8fa52826025474a5429839206fc79a815f01ce072c7ff81a900c650a47608103029211a47fa920d1fee02241ef80bea85307240df8f3501ce072c7ff81a901b2032c03193971d2a020c05f83df07c64ddc7fb54279f720b4476e5425837e49b40d481db1da9508e32a8293270d19ee00b80bf0cf619c2a10c6ad048e1bd63b486f4a813081ca04541f8e4e0dbaa0ec06d039e11dc0a9541b87663f0a38fc7ad0e3d50661038272a82f04249c154158d5e0dd4396c7170e59504e045865504be095a905c197241550461038224a81f1a9c05f52bb817e4aec0b9539d81ce0384792939d1d0d503608281031dfe49b476b540b811e4f72a04c655011e097412c53e782b64f9a9b2d36503b54f369e793cca80f190416f540380c60384a0154058d360252a01c09500ee50069b0869ea7ff041c0a353fd8852137c26453fb89be381a9e0c06f27814fe62118442a7a3021c123529ba7a202fa2e6c5cd25354fde929810b034d4fd60b481631d594fce04686590caa007402e8059030e06240df81a6a7e3195c32a827704ea4fbe147825aa7bb19549ee53ed8ed21ab435180bf07be0f8c9bb8f40a7d7198c9f4d3c31e994e5603180e7035a076c0a38d470db106160468655030a1964929810b034e024c93693951d5a4f9e0b28ed4a7cb01ac0289256a7c71c9c1b853e18dea1da435142bd81e2099c15e533d811603c4133933ca7bf4ae478253dd841a0a5c12d53db935a049456953d98dea005c3b4867ca7af0a4411d5269a4d201da9eac01d009e4f4e0d38186a56b4ad40ef53d18f2a1aaa9e7d3cf1daa05ac71d53cf82c6058472053cd9de23d140af8e64a797031406892aaa7930c9c1b753c7852a0fbc9e153c59df24f0e2f585d6a49b108c250924c8d131a243a453c185221e829dfc4b505bd4ef63128644a6234c447bd53bb8f8e1d7e3e0875ea43b144490e86468f671ed43d953b98d5a02fa9dbcf0b24da3b8a9dad2b925814ece3a987730f991d0e3e08742a763195459f53af84b63e929d6c65519ad4eae1688c6ea75307b418e53a7849a1bc437787ad0f7e1b9437c931b0ab20ab42ee85d0a74b18bc2738668a7473fdc1f09004a743023432a825904ae) (q (ReplayFast.packedGroup 6 0x3b72773d2811dae0a0c3518ef3285202d476986551dce3bb49e2c4c326df16646784ee7913e02d47698085035203640658063241a0ebc1d98eeb076a00cc0108321065a1594773804106e21c8c39287270f7a1efc3d6871b0ce21aa41a38017017e10ec08280e701c23ab476a8e77032e04c28dcc3210f5a4f8a351d281039e3b5c44f80b51da602140e88ee30512071476a80e70352036406b80630d4608cc2ac91b90bb63b7477c85651dd6483477683e1017e1a9435387bd0f7e1a6c377943126de3b628dcc89f016a3b4c0428ed501ce06a403182a5063a4eb49038ef90b82352a44fc0d7019619540fc820104b63b62351c0632502073c0e88ee3016a3b4c76b81c51daa039c44f8085051206a406c80d70dd21b843b487bd0d5a1bdc3519427063a0ab49d685dd2372175c77c46a3839e4a040e28ed501ce02d476980851dae074477182890352018c37487690d5a02fc37287ad0e221bc435180d901ae50c476c820105f209342e293c4a86302d40e78ed3010a071476a80e701ae504ca18489f851206a4a1e889e85f706a437486e50ed21eb43608711029e0bec27384ed28aa079c651543d8dca1eb438882f6a84b00fc03c528987c20f94a1d5281a5024a241688655162d4bf606c80d727854a2605a92fd1e1650f479a92810276035ca2f9459284a3f54944945b200a036406b85db0c1e181ca1f857ea8b702d47858085275e04ec0d480d700c60a2c1f38d4b284e516c11986e90ed21ab439580bf28ba03847fb8e950986504c69785991f49516e2b28ff5287f48347fb84c31699352e145806301d202fc35286a90f7a1eb437b86e5055a08cc2ee85b50ab2352a944c0b51e1602149d781a900c60c54a1380e904fa481c9449004a40f09f406c80d70bb6175c2ac85dd240d4bf606b943d28be516494080d925fa516ca1f827d05060a2c7968f291e9a4a1c15b85d6a87f02d477d80850352036406b80cb00c61954798830f1e5a03a4a308f4d0bb6175c2ac85dd055a1bec3d686e504664c6ca1f546384b63ca2a30cf2d07ce4b1aa2fc1c503a23cd2a2ec0d9019648341d98ff5064211a41f183768f4f1f043d385faa84b4ebc08381a900c6509411886e90ed21b049ff814f02c611a47fd8ff5241a3fdc2618cad09ce148c651542581b2035c13e828b284a3ee2a2dc655060951667ff92fd1e8d515e1008246a8a73c5c0e28efaa50350f479281c51f264d6c06b92fd1f0202d477f80850352036406580630caa514c7cd85d70bba4a047bb825b04ae00d41d98f8d0986515415b8f7b01d209fc97754558caa3342940d43d1e4a07147c9813b016a3bfc30386550c22515466e8cd1098613b47c69281199d515606b943d1e4a4bf47c0828501b2514c7cd85d70bba07147c9935b28aa3dec18a8f7ea8ab02d477f80850352018c07492eea8a750f479281c51f26035c09d92fd1f02181c05a8eff0caa18443318c7319ea130c5018f8d028648342468ceaa72b057c9ca54518d1e1a4c3de87ad0d721b640a4945103c150f6a1e815f01ce06a40ed545189be139c5cf544f80c600fc03a544da6c21beaa25c107010a4e740b95449a5ae01f2a23c06300ee511634987ad0db207729d7c0d7019619540fc8201275d50f636c87ad0d2650b60af80e7281b018c03e539d8da21b3c3d687bf0d7a1b5c0a481dd08be142c27f537f82be039c13e9296a5d315642ed41458bb63f4205bc06300ed02d60d480d901ae032c32a81cb037e02d497480b7028a3e4c792937f1eee096c01a83b31f1a02240af8f55273a076c9ca86db281a1e5475a86a1272e090e04a8e86828b036406b80cb28160514978824307be0f9c1f192650bb6175c9f4c57527cf40649ccc40b075d4bc6043808301123ac6745866da50a3eaa121d40b037e07240d480630cda3e9479480e71d62090c05f4eb1a816036406b828d04fe3ecc9e18f9e84874ba40df940b1e52039c121466da5d206fc0e4926d0352018c33692f127ce057c79a8eb1050a4c7e01d80bf263e1a92978c66d016e4ba40e481a900c64fa40019399028e0a14978466d837e01cc073934b01c219b479653e9837e01cca16943d039250b4a2181a900c602fca0193e8a8870a1413d8fb8a85b07240d480d901ae018ca01866d27d202fc1428287284b4f0c80253e9816e4ba40df81a900c61a9435487bd0f5a1b5435e8147020650b4758ce7f272e3ac2336d3b1037e036406b80e71cfe4a149f48f40828b502c97481bf039607240d480631ffe3d1c7d780e7010e0a140a280bf04871a943de86d528590516a0581cb1f5e021c97481bf1e8e057c06c80cb288240b41d9832d201e010494294031d4502de97480b5037e072c0e481a901b2035c06880cb00c602dc7c98fff1e8e502c073815f1f5e021c14294251eda00fc0fe92db00ea1a3c3de87230cda5104816920d0766407c01a83210486005c2ac814506e5510606c80d707ba0f8480f9045280b15d42ed40b7a5d202d40df81c90352036406b80cb00c6195405b939d1f023c940af935b1eaa4dfc7bb825b006a0ecc7c68089280a1efc34e80951d0e504c7bd827f24d5501636b81daa6ff02d47aa935b25d206fc792815f03923e049ce81a900c6021c14292d89eab00ec01e8e87272e3ad23d0c063008201da05bd2e9037e036406b87a1016e0f7c1f383e324ca) (ReplayFast.packedGroup 6 0x32c1f183dd273240b2115d41504fe036406b92650bae1a8c2ed85750ab208ac05a940b25ca06a40658f3d26520f749cc8f40a653018c9945415a4ca1a8c06c80d70bb615d42ac822b016a502c97281a900c6517ca328f291e6a3cf47a3827b039a0f8c76a80bf08d25052a32c22b28be499435180d901ae176c2ba8559016a502c97281a900c607040e18ee3113e3fd47ff946188d20f8c341c68306e94996351940b0012227c115926528c24e2e1f0938aa8c31a8c004940b113e02d497281a928a3018c93553e9817e1aac17cc7950e260be2932c0b50d46502c97281a900c63d340e2904524ca49aa9c5d28907ce0f940e291b8a6ef4834816422b84561a8c06c80d70bae00240ea831d2816195c32a8be104e20814351932d81ae034411d422b8cae08ac2f6531fa65a409c1ee90348df33ffc0e78ee28d271a9405f42aba50a3fda115c6570d46036406b85db0aea08ac2ee80b528164b940d4806324f609cc94282ab1f5e3ea47d581d107ba4c7a155c27b0d46502c2ee80b525ca018c15586fb0df21eb43df86930dde091c002807884571a8c06c80d7019608ac1f383df07c649949f485da8457177405a86a328164b940d4806304564c7e44f92ee9a971bdc156489fa88609fc7d2422b8d4602d4a0592e50352018c115827b25dd08ae35181cd281606a403180731db208ac0af945127151a8e05a81a901b2035c03186a3113e07046a585d70bba4c7c9bb8eff1e4a3e4c9ad808501ce02fc35287bd0dee51841568f7aa8c3036406b93c31a954dde06b8d4b113e070435180cb00c619549bb8f4701ce4bf47e5920703f2080412d8faea6ef4c7c06c80d71a96176c2ac889f038202d40d480cb00c619549bb8efb01ce4c04a1d825b006a07e41d9927901123c4aa1dd2e51e02080493c530187be0f8c9805377a63e036406b8d4b0bb615642eb889f038206a4031808526ee5184a31927907be0f8ca1d546381d217ac796546181ae032c32a81f90402518a9bbc085263e036406b8d4b0bb615642eb81a90196018c30786070caa039c2bf836b241a4ddc0fc80110402096c9be945787be4af29bbc5dd24f208cc1ef86e10f7a17ac37b82ad1f854c7e06c80d71a96175c44f81cd263e0a2413e85eb1f714c7e06c80d71a96175c44f81cd1f0209fc2f58f7a9a97227c0e68d4b1def3bdc145828d1f013bde7cd82892009352e77b86a3016a06a406b80cb00c619546a58f9b1e3a41149328085017e1a943de868f263e3ecc12d8207284a3dca98fc0b51e3a02140d4806324ca4bfe05f86a70f7e1bbca2b4f85a50a3aa26a5cef70d46352c7c98f8507c20f948dcd2ff20593e167c28faf040202d478b8085035203640658063017e1a9c35487bf0f5a1bbc393824d0b3240b490683b3203e0c849894f85816a3c5c04281a901b2035c06580630caa096c01a820707663db4816803f07c2516a6a5cef7113e07040e681a900c60f9c8dc831d1f0a4c7c04280bf0d521eb439393771a963e047c6945d8cc651726a5cd4b039a070418e80d7019619540fc93af04b6198c7d5945d898634d26a5c3e70352018c04280bf0d561e543b386a50f7a1bdc0e681c1063a49e42b28d4b0ab20f9c0d480d901ae034406586551fee3fd47d28fb90986096c01a83850552117c2de84f89a97198c04283e71a6a352ca15c4c31f854c7e44f81cd03820c741f380b50352035c06586551dfe3c2c7828f010cc6096c47381f91a953e1644f81cd038246e418e83e7016a06a40438f851dfe3c141008d4aa3730f9c77b80b503520364065806328564ec498f92e51e024e4c05f8599241a0ecc354933f23723c4298fc0b50352035c03194131cf6020c98f545b817e50fe35287bd0d1e01e2a15c3e71dee227c0e081cd0352035c06880cb00c6195404280bf0d521aac3d687950e4e1d9c7c2937728563cd47a08f290cc6130c12d84f90062117c0aa542b87ce3bdc0d48063010a02fc35487ad0e4e3e149bb86ab0f2a1d9c35287bd0d36227c0e680d72856516c331943f09863eaca09942f1d3d516e04280d71f4a504ca178e94a87f227c0e081a909ee1434a1f8fa928b30e347d6543f816a035c32c941303462b9aa15c3e71dee06a40318085017e1aa43d687271f0a4ddc44f81cd0c1e181c32a836b0b0650ac7c08f8d2863198c2618cf4a8570f9c0d48063010a02fc35487ad0dca035c06586550aca4f14a14c25b03f208ca741d42f1d054f167d28fab0cc6130c6fa537781b2035c06580630caa0e6c1d980350642096c7bb931326f93e161f38ef70352018c04280bf0d561e5438986a90f5a1c9c35287bd0d36227c0e680d901964f141d783b3076a0c8419692851f0a50a49bb4f85810a3e147438041012d50a60319312a78b06a432a9281278a3fda940c66305f13b9e32a8ee69def227c0e086a3016a035c32a80e701d2038477d8f471e9a3cb473f9413250a3ca4773d3c51e81227e3519281016a06a406b80631da63b5c7798085113e50a47738ed928623be41458ef724f203a4070942b1db93bde2af8ef6a8634a0405a8ed30d463bcc06c80d71dae50a444f80850352018c2ed85d70ab250f493c827d286149e693c82329dcf4a043518ef328523b5c44f80b51da602140d480d901ae018c1418ee71df2176c2eb855904661ba43b486ad017e50f607494318bd6)))) (q (q (ReplayFast.packedGroup 6 0x5dc0e2866d03823ce40838f21015e02d497280d7064e130c8228ea30b323cc47b6933d03c60af2155cfff1d2a130c1554f39a7ce4a1473b466d9f5e3a2c261866c9e4318440bb81c50c0e07041b5848d028a03a406c80d70caa175ca1e8f210bd63f2c2348ce69e43051407480d901ae175c0bb81c501c23b9e2f58e8f1f964a14a15439f8bd63e7a0bbc14501ce038473f92851e821a8ca058f2902ee3d342cc86551dce0c946788f39073e0f4c6704ee7828a039c0708e7f250a3d04351940b1e5205dc7a6859901d23cb405780b525ca3b9c7a381cf1daa041c7988f21040a099c9714f3180c600fc0fe93d9049905de0a280e701b2035ca3185d6828b1a8c05a80d901ae3cc40a28f11241a5014a3741459e62051405a86a328164b940d480d901ae018c95392fd03860714a349377017e1a9c3df86cf02ed4bf69538f31016a1a8ca0592e50352036406b80630caa4bf40e881cf28d251cc9ce920d02ee1b3c3df86a7017e51e467a8cf1282a17147a6547381ae036435192fd280a4e7297ec6a3281651cc97e80d701b23cc4a348175050e05149658fa2a8e71a8c0a28f3126ee4a9c05a940b25ca06a403180bf0d4e1efc36792e5035205da973c6ab0f2a1d9c7d28fa91e523ebc7d9866309ee1434a2c46af8d5e02fa953cf31028a02d4351940b25ca06a406c80d701a2032c03192a70382070c0e2946926ee02fc35387bf0d9e4b9c906947327cf3bcc2618eeca71741142619262a5cf407c261901927ce0eca953cf310d4606a406c80d7254e07440e7946925ce4e74906940528f250549c554799df20f84776541580c650529cec1cf1e6202d4351940b25ca06a40318f3d1dd651e4083815f273951a6a348285050e3fd4a029004a8d3502c7d28fa9280a50ca973d2a7039e3cc405a86a328164b940d480d901ae018c05f86a70f7e1b3c3779479241a5014a3481730022041c12692e71df151a6351940b28d23ca2a3cd4731dd54e2e9c58f4ca8831eb433a5431a6fa0f847d9535fa86651fa953cf31028a02d4351940b25ca06a4031930326ee50c40e9944102ea0a1c05f86a50f7a1b549538ef326be3d1a953c6a328163cc498180b52862074ca208175050e05149bb92e50352130ca3c920d1e824a9c77654799e6202d4351940b25ca06a479e8eeb254f057c9535441828a1a8c05a81d325963cc406c80d7280a3f6aa18c6a3028a3cc49bb940b260602d497281a900c60734a0d8285017e1a9c3df86cf0dde05cc0088246a6ef036406b93c32872407ca209376a8373fd47ff920d09863fda981d37d09863eba798c0b50d46502c97281a900c64bf4a0d8f311e3a3c04a3c8287017d3cc6a1892fd0d46502c32a8f3119e24c0c0e88fa5200a51eca2fc5991fed4c0ea4086551e6233c467a930325fa0dac05a860f0c0e074c0ba85bf0af233ba798d303286206a40318f3103a2517ca0a8ee29e635204981941b25fa02d4351940b25ca06a403181d302ea3cc405f828728fa041c76c4f319e625206981943125fa0dac351940b0c0e18440ea81c3038a4e647d2900528f63b8c24684691fee16642618db4a8ff3e941439004a8fb1a8ca0580b503520364065806303a605d41438f291db23ebc23484c328963eac35f83b30f2a0c84394836e9e631a943de86d52606051405a81a903a64b2c798935f2606506c35180d901ae03440658ef309864fb47765303a862506c97e80b50d46502c97281a900c604ec0e686f91f4a401414380bf0d4e1efc398947b26063fdaa3dc0b50d46502c972941b0352018ca1892fd200a3e9414380bf01b2035c06880cb27d951e6a0d92fd0d46036406b80d1019651bc9f6d3ed076551de1da83aea8eb056c03b546582b60522a25c06302be0522a18c0b50d46502c972941b0352018c97e9433017e1aac3ca87670caa512ca3794751f663eaca328f2928d250c47d75475a5fa02d4351940b25ca506c0d48063286602fc35387bf0dde091c97e86a306d6035c06881f90c1e181c2bc823ca8e7041c0b954718c221374303836b091a195467a8ceb098611a4776546f8d46502c05a946da7624e4c78e546b8b320ea2a34c0b50d46502c78081a900c6073ca0a8ed8a8cf198c2618ae6a8cb06a40e081c51db23ebc2348663098613e2a19c2852865512ea0d92fd016a1a8ca0592e50352036406b80d10196018c1d994651f660a34a255465a83602d4351940b25ca06a406b80d100c60a14a25c0bf27db1aa43d68727064200d403193eca8374bf405a81a900c60f941f18f1d208a07140e78f4d1df250560af944aa5fb4bf40a25399a8be3ffc0e18f4684574b2c7f241458d4602d40d480d901ae018c1158f05028a3ee40e181cd03a200247968edd1f96176ca02815f020e15647df83e308d205249008374828b1a8c11580d901ae032c0a293071fa2175ca028fbf07ba4e647e141458d46502c1158f9f050a02d497281a901b2035c03180bf0d4e1efc37781451f7e48347e194051fa23f3e2cc824a828b02d4351940b25ca08ac7cf82850352018c05f86a90f5a1c9c06c80cb1f9e05141b88321064e506a0a2c0d901ae15642ae8144a7cf00d411d526588d2198c675422b8d46036406b92650bb6175c2ba85dd282a08ac0e293e7016a1a8ca0592e504fe06a403192eea7cf03640659465203e0f7c9f3546581b2) (q (ReplayFast.packedGroup 6 0x198c6838d0b0b6a3434807c3e92071401680280e11f0940167cd8201050a50e40319421017d3e9e04880b51edb0fa407f8f6d07651c4e32a8b44813302d432a80990e26502c7d288c9853a0c32389c6ad013233aca1c81b7010a1c4c464827905320a3ca0d8f811f721594074932891931c4c0a280910caa2322675c17520091c4e3568fb31eee0a2c9be466d816a4a8a04cc14501221ab4a1c81b7010a018c04c80db04f20ebc1d983b5065a1c4ca0582911f4e3e7c02080e9266a19b2389c1450132036c13c80d30e260a3c6758cf9a50a50f2675c6ad0c0e0514906860f0b0602441d9832d00660ebca1c81b7010a02d403186550c2202fc35287bd0d1e403c3318d0b1a0e16d4686840f19f2137c67581510919403e031939f20291c4e35687131f6502660a280910d5a50e40db808500c6280c04c806f28164c0ca1980bf07d24fb2501c091016a195406f80e10cda096c013867281331ab41798ef7028a0244a1c81b7010a018c32a80bf0d4a1ef434d80990e26232612d803524b91c4e33186ad0c0e0514906860f0b0619549818f770b9b159468340998122021432a8fb304b600d410383b11ee60ed41e3803f01323aa20a2c4c30d5a50e40db8085028a17347fb829d0526232480745cd8986051413c86ad206a50e40db808500c6198c38982910b9a3f0a389c6ad098640d433187131f56051413c80d3036e02d432a8f8d1e8e080494082d127ce055c501815108f2042481581691d8d4a0603182fd0e221eb43728230919b117c0ab4713828a09e435684c3206a50e40db808500c60a641478ff71f86198c2e6c0e927d1051635684c3206a02d432a81450b9a1c4c93748c981ce03a49ec8f408e27195433188cd1192037407f92fc8b9b1ab42619035028a3eac1439439036e021403180c90e2602fc07380e91e823f0c95c8ff70cc6173416083151fbd17361f590190caa1734818855d1a0d1c4e35684c3028a3eac05a86550e2649be1868ff68e271aac3ca8713206a0a1c0db92809e8f40d430786070caa3d1a0a2c6ad098640d4a1c81b7010a051407480e11f86504c74f500f9f1a4b1c7e14f478b064d14683414580c6195404793dd04b63e34103828b02891ab604280b500c61ab47a3809107ea27fc1d98faf065a403c02092851d4603846768279053e3e4c100926ea5d74d843784ced81220fd41d9802919da175a7a3c6ad010a018c81683ef1e8e09e414a829f05420a6c7e58f931ffe3ebc0748201036a4bac80f943f07464e9aa1fc063017e1a943de83870d1e4e7c80752eb87ba49e42b090429e8f0fbc356902d010a02d432a85d70bd63f2c6738faf287e4bac0d5806d1e8e03f442380dca87f09ec07485db0ab2018ca15901f280a3e4c100931b24f21b941d187ad0de20932a15c0e907ba4ca237fc5d10bba4bba356c6ad05360a7c14a827901b6033426181b7010a50ac90683af250a0ecc190937d287a102c03185d10ab219dc37f8f888cef018c1f1867727c550f607480e11d1d4f8e03193e2a6fb130c0db808500c619b49be80e100760f8ca2d542b85360a7c14a827900c63eac7e18f8d01d20804818941520320e1c804804124df01e4937868ea82b03a41f1856126511bfe10085d10ab208cc37287ad0de2091a356c4c3036e021405a806307de175c2ed85dd0bd6156467390391f563f0c074827b055a1bec37f87ad0ed21b94356931b017e3e341f1940520314f6695c8fc299cf1954047825b004e339a9cec27310f14bf617986570caa03f4079831d25c709cc5f04ced812233b41d74ce78cae1954047825704b603741038ce6a4cb0dbc22f8152a07302441d783b308263db601480dc9e731954790c2a1061933b620980dc99cf03cc13b49ff8caa023c14d825b006a0fd41d946a387de183c303808f27ba0a6c0bbc57f0bb505167b380bf007e50fa05ac0d701b202d40a280e901c205dc7828e7b250a4f0ca374177828a038407486a301b2035c32a8177038a3c849a689ff1dce3db4673902d26de4112673cf6d13fe051407080d91e424d340bb81c30caa33c467a8ce70cc6517a673c9ff0caa33d406b80d90d4605140748f211dce05dc0e08ef91e72339c23284e7207e148c6764f398d4605dc0e080d701b205140748f211dce409c0e28f389edb035c06c86a3028a03a47908ee713fe05dc0e281c30382502c7d28fa91db23ebc7d986631eda36ec23294589edb1a8c790940b02ee07140e08fa91e73181c3088f31871a121a773c5d7280a17ac7df49ff828a038406c8f21269a05dc0e281c3038203a406b86070caa1844a0d8f391dce4e2c4ff902d0cc63cc4243902b08ca33aa798cf2101b20514070934d13fe0e3480c49ff9e4205dc0e280d701b21a8c0a280e901c23b9c9c5940b2606070479c86550986166480f838d2072058c4ff4ee79dce175a790c177038a070c0e0814501c21a8ca0586070caa18441b5848d1e423cc497192fd19e2339c67a93770b32198c7b692651de54dde82284691df14bf6308860706d612347ff8ee3200a3a54234928528be36d2971c6110c0e0dac2468fa51db23ebc7d984690cc636ea798cf210c2205dc0e2860703820dac24681c3028a03840748f39055649947b684c31e623f2a932cf8524ca4a9e9428ea2a4cb19549324f6da06a40b433194709e631a8ca05814501c2) (ReplayFast.packedGroup 6 0x339e7c8822b050a02140da8063017e1aa43d686bd0d4a1ef437b82f301323e9c81f8ce7053e175c2ed8ee724bd40fe05a8fa70a12117c03190271f8e11cc083814902c640fa773c291054a3b9a673c099016a3e9c282850908be08ac1428085036a018c05f86a90f5a1af46738201028a3f1c7e79043882a17427e7c0630ab249e27e3d02718ba3be20a2c1b5010a05127d3c3f707f6409a7c8c22b050a02140da8063017e1aa43d687270d4e1efc04c80b51ee6142422f836f0d9e021400981729ee70fb404c48cd850a02147e746ad852a05da115c09904560244155c3f3016a1414121c409075d08ae0da8099016a08ac155824307ca4c7c1f0943100e2317404793dd28f247949ae82d11e824dfc7e1828f1ec5090e155828d036a026404280b500c602fc35487ad0e4e1af4121940b1f561ab47d48c5d07ee3b64284810708be11cc0a481631f591ab619383ed073f02d40318f7284870aac14681b501320e7c12186ad013206d4146808500c602fc35487ad0d7a2334673c0b500c63e2462e83f71dae1424083845f08e605240b18f90919b0a3403180bf0d521eb435e86a50f7a1bdc17980b519ce036c284845f119a317423982a700c6509c7e38edd02c60532673c0b5119a0fdc67348cd8d4a1ef437b828d054e3efa356c08f051a02140da8063017e1aa43d686e50e4e02d432a836b0d5a3e349a28233046e07e400a82d104b60ddc77680d311991ab60428063017e1aa43d68727016a0c9c33b86ad01b63dce284845f06dd1ab604786a50f7a1a3c031865504b6081ca128f508cef0c9c03180bf0d521eb439380b50ced090e047808500c602fc04c80b50caa0a3ca0485cd04b6009c0fc82430d5a3d8e1fb8e9b81fe0372356c6a50f7a1a6c0428f631d3600fc04a4243810a018c05f86a50f7a1a6c356803f04863a0e0318fa68d5b1a943de869b010a3a0a1cfc28d010a06d403180bf0d521eb439380b51f563ddc3568fa918ba0fdc1cf8ed88d5b02d403183270cef15941bb845f07da1422155c099045602d432a8fb3206a023c9ee8f9b05564c7c1d18c5d27563be2155cfb3011e4f747cd82f31dee06d404280b500c602fc35286a90f7a1eb434787270556409c62e83f71df20e7e284810705a2117c9ac42ab864e023c05a80630caa0dbc03c845f007600fc2848ea91ee6036c992422b836a021403183fb0456502c14f94050bae3ea415586770e4e1eb435480bf04fe0e7a115c0b507f614240da822b201e1ab41558c5d08e6280c7bb8fad1db240e60b1901585a24a5a155c2ab0d463ea2155c36b07ba0aaa807c27f05123dea356c0b504560fec0da808500c602fc35487ad0e4e1b9433b900f1f521ab414d92e8a01f0fec284845f036a021462e8a031eee051476c4a038536339a356c0630caa3e247d4808f053650a233bc0b507f6142422f806327920dac155c6a31f5508ae1fd82952785051608382d126b102663568099028a483480f82ab140619dc7ff822b03564c72115d04504560a1c1f2808500c608047d3c56524f119de5018085036a19da501c0e1254d19de8228287241a407c1f2809100c602fc35287bd0d364a141f486771d450aae3568099208a0514906901f07ca02440428faf27ba3e4c145856514060aac7ff81b51f4d280e04c8faf028a03a4501828f1f953e9e9069329203d05163568099208a02d430786070caa40b40a280df01d203847e58ea3011617347d7859911823e9c14880dd07d6407c2bc9043200b15746814fa7a08a3e4c7d3855f20853e9e30786070caa15ec6814e0d9f26411430786070caa407c2c187138aca340a2e6c28f282505163568099208a40b40a28fff05563ebc17cc599276108ae7c9822b00110aae05a8655259905163568099208a0f840428063036a0a3405f86a70f7e1b3c377814528163ebc2cc824d002205ca0a2c6ad013241141f08085036a018c14680bf0d4e1efc3778f93028a4dc47d7414581321ab482283e1010a06d4031828d017e05147e582ab0bbe410a155c28d25dd051635287bd0d360264042828f282650bc75140998d5a02d40a280990b9a0be438980e105560a747b680088e27026435681450b9a0be46758287012250e40db808500c602fc35287bd0d3638340048713055538360a285cd016a33e61488f6c85f306dc0428fa7052233e4142943900c602fc70686ab0cc60be27d3c06f012202d41f483af1f0b103406e4e0da8720a1403180bf0d4a1ef434d80911f0a1c4e1f48677a8ee4dd22e6c1450d5a1734389867701c20aac1498cf88cef1ab40a285cd0e2633ac04880db07660c8413c920d287206dc0428063017e1aa43d687271c1a0a4c80286770aca403a706c6ad19d6018ca0d93131f011c4e04880db07660c8413c8607241a183c2c19439036e021403186550e2602fc070934d1f0a198c683856526811c4e32a87130cc62d12686cf890aba3e5a389c6a90f5a1c9ca1c8063204e1c4c276836e8b9b051405a85cd1eda33e22e6c0990d5a343467582870c0e0514906860f0b0650e40db808500c602fc35487ad1f4e40147068ceb0caa17347c0900fa6223dfa706c091016a13841f4900f075e0ecc014832101ba4f8c20885bf0b7a3832802cf89258e3efa7d3cfa702893db60488f6c9a1b1ab43038145241a183c2c18099036e021405a8655200a))) (q (ReplayFast.packedGroup 6 0x4ec405a8f1d1eda4e4a741c00907da036c06793b1016a195474192fd27b20624018825b27bb4bdc2cc8f6d07d640629ecc3eb1e213a0e06d80b51eda3a0a9d3c4691ba53a0e0049349278e3bdc06d80cf276202d432a8e8324da062401881010216096c97a80e701c24db49e185991e820c2474f536d8c0e183c1b585831f5e4eac9d34e8387b6036c06780092762195478e8eff1e264e4c04485cd04b639ec0fc80e11d054bd61ed93b100c64bd404380bf0d521eb435e934d0b323e34776936b1d8d4d360318ef91da24dac7cd52f587b6036c067806300e64d347bb8ed901120b4405f92f526d94f3e7768ec7010e00f40ad92d8a79b06e477c8eed2793166476c536b85a24daa9e1cf4d06123aa29d5cfb30aca3dda9d3cfb31eee3b6433182d119794e8e2349464a73f0a247bb537d8ac23c6a9bac08d25660624012810b01ba03c407d81a6a6e30dbc9b7d2bf0d1d4c3e00480b50caa3c2c7d2808d261d4d3600480b50caa3c4c7d5930fa61e06229a4c1b9037a3bcc9368f169ee73e04675860f0c0e160c7fa85651be12cde307860706d615942c189431bea198c7b940098caa002459b53418d9a1c92998d1e5063a5152992d04523ca0c745a65307a60e3f4298ec3db14054c4e07e80dca6230fbc2eb4c6b85a231aa981c6630aca37d26fbcfcb08d23b726f9cdfd1bee16fc6f9501f87da0fbc97e9303073e407a981c3eb1fe90e7e32a839ea5fb0fbc1f59026a5ef0fac7d452f3817e3abc35352c98966122280fc655203e3ebc822920d26de40b2951c32728d536d66fd8de109ce36d2930c1b5036e3ffa7fdc5991f453f6e97980be9f7f0a0c9384fa782d607727b9cfaf01fe3a1a757c7bf0e613a1e047828f01b90ebe04883ae99db018c05f86a50f7a1a3c03c800524f1339e32a808f04ae233615c80dc8d5b03ec0f845c78cc613e21cfc66319e9090e7bb85cd1d0d08ae7cd85612091026674a85cd1f49002605a80990456002406f80e701d2038493788cd1f4e0a4c04583ed24c1002605a86550012232435640098012026405a8f730a0a142c284845f02e201cc67685b304863fec67391e50a323abc9068c5d26924bdc9e685c725120e7ca3c45c78b66021403180bf0d4a1ef436a80730b8e07844664eaf8c0e18447c48f3d1f7e12240d58eaf1fb53fee1218f39816a1954149830c848733b42d9800904563fd4121920d274533b611586ad118733ac336c2a10cd91ab604c822b1ee602d428485050012142c22f80731fea4c0c9378c5d23ca4f3c0d58ee3073f041ca2586b90f7a230a121cef70012026405a8f730a12117c115808500c63fd462e84731dc63fec08381b302c605de05f92f50291002604c80b51ee6142422f85050456021403186ad02ee090c675800907ca3ee4981926f050206ac0b58077817e1a9435487bd0f5a1a3c3938077000e0dba121c099016a08ac042829f0bb64b242ac91e519da4bf479c8fb9288650ac7fb41778d5a0dac7b9822b01320214031860f0c0e19540bb8ceb0b060f941cf8ce70e4e1eb435480bf035647947928565167905de7b9836b02ee4a8c1ee8099016a14141158cf9019a0a841218ff699f30dac67c41778c1e181c13c8176a60714647fd52a386d6026405a8f730a12117c042806325464ba605f86a50d521ef43d6868f0e4e0dbc0038078a54708ac04c81ab19f20a84937d1e51e6933e6307860702ed1ab61b58099016a3dcc284822b010a018c32a86ad19f20a448f292a319d64c7c964828725fa02fc974926ea5fb19540d5830d1e694ba6193845f00c61aa43d6941ea593502c32a830d1f494a8e14893c28d5b0dac7b9822b0132021405a8063055633ac1f292a3073e1c9c3d686a9017e06ac35691e51e823cd47c8c2931ed91ab6115836b1ee60aac67583e5010a02d4951806301320e7c39387ad0d5202fc0d587230f7a1a6c0b886590caa0e6c7c886ad012600ec04b83a1156e47940d1439f87ca0dac05a850908be018c1cf8321064e4a9c9a28374a54f02441d952a384f20a1c1458ef71eee023c07f9261a4c203721cfc3e5073d40fe5dc8bbf0b7e2f1a684cd051a1616f46844d058caa4cc46824ce785020a2c7bd422b813202d432a822b01be039c07480e1119a1ab47d3808b207e0fb4815934d23ca3d0479e8f2500e231746738ed51e9a4a06168925f8b3231ba81fc0990456039c0708fa7011603a446686ad01be02d47b9902b250a3e42815c06f052203727d3d1e51cfd3e461b5860f0c0e1954155858323ca3d047a68f251dcf166438948cda3ca3cb2356d1e51e52173473f42ab8c1e181c356422b855608aa207c29f19d90aae04882ab013108ae0da8099010a02d4031822b07b6142422f88cd081e406462e84731dda40ac083816325920522460c29f2809103e04c822b119a02d41ed85050a1614240da80730caa0f841ce83a319c22304207931f207e317423986b923ca1ef47a693cd11871b540f0440f853e103a460c6551186230405a83db1dce339c7e393ab1f353b9e179865523ca0c7466b440f881e175a673c60f0c0e0a542ed8f630afd233605a83db0a0a142c0da806307ba479428c8f41205605aca22807c845708ac14281b50132021405a8063017e1a9c35487bf0f5a1bbc35e8f9119ce233480c8c5d07ee3bb4284810708be11cc0a481632055) (q (ReplayFast.packedGroup 6 0x4bf432a808d016a0624085926d28660dac98f80630dfe06149e78faa830b195404680b503120404936943306d64ec403186070c22022439180bf0d521eb435e83ed0a12141422f84890a3606140a446ffa5fa195404680b50312042c080926d06d64c7c9d880630dfe022405f86a90f5a1af4391892b0b324ddca328ed09257018c75b93a31f5d1c8e9e48ef88dff018c7d58eed1d8e40b4043815b08d205da35fcfc31f3e16647e8467786d601f44bf80091dee19dc93686bf26920fb496446bf92fe01f477b86770caa023405a818902160404018860724da46e41b586110d7e1f6403e8ef712fe19dc046926d2372195405a81890062040408586bf06d64c7c0318723017e1aa43d686bd1eda01f44bf8ef70cee49b43918655011a02d40c4810123720dac98f94510dfd1c8e308860706d612343078583011240d4776902d268a11a449546ff9f86509c76e8df701124d6235fc65501b6096c97a467786d6181c3078583263e002478e8f131dfe1c8c2b2808900123c1407486771e2e02ce3318bbc80fb002405a865507de01f4059806f053e2304788808d2566062406e810b19f102ce03e83ef12fe002405a86550dfe0234936818902161afc05981b9035e4d249648ead1daa1424239803d06123bc473b93f528051afe4bf83ef00fa1bfc046926d016a4acc8dc86550312009408590390536040480780631d96142422f8a031eee3b5c75a8f8d010e056c0a486bf0f2a1aac77980be94070fbc05a8ecb0a0a410c1f780b51d96142422f897f00fa1bfc046926d256646e432a8189004a042c81c829b0202403c031855914064c6c04382010dd23f3c3b486c11de63bb4798c2d1029d3bce4bf93b107464cc2765c97f07de01f437f808d24da02d495991b90caa0624012810b20720a6c80780631d963ddc7aa8ed71d6a3e4c043815b26b64b62765c97f07de01f437f808d24da02d495991b90caa0624012810b20720a6c019900f14063b147798ecb261d3b16775930b1d893bce30386111e620e12765c201010e018c2ac8fcf26360f7c3748ef31d961da4168815b25f540e605a8f6381ba33e632c8f6294073adc9858ed88dff403c00480b51e0a3c4c7888eff01d21bfc284848108e63b4c78a81b920711bfe00480b514063c0410080891e0a03a403193491e2e4c047e786fe80fb0fbc05a86590caa01f404692b3031200940858cf9053e03747b1c0fd01e6069a67cc3ef06d601f493692c912fe46e432a808d016a0624085900f19f20a6c7b1934d9f1a4c3e7768ec726170b440ad9296a593002405a86070c2206e40d793491daa1424282851b091146e605a80e701d24c2ca1e4f63864e0f74044900f0caa023405a8189021604049368063017e1a9435386a90f7a1efc3d6868f0ce21af437289811ec63db676b8eb526aa51927b1c655011a02d40c4810b020249b40318201002e00f475682d124e1260632a808d016a0624085926d1d6e3b644c08f7680fb0fbc4bf80091e0a3c4c13f808900fa0a7c2ed855928561c8e0d7934923ca3bea03ec32707ba25fc0048f0501d202d47b185090a0a01f42598f1480fb02d4284845f0012018c1b787230f7a1a3c8f2807d02d63bea7b1c0091dfe022413f93491e2e505478d489fa886227c7cf4e83807a51d24c0c15b268d25fe00493b1016a19549e3897f1e1633ac0468189006626042cc8ce7a4ba3fda4c0c97f261e0a3c7d2497fa78e02d4741897f28160a449ba8f6c92ff3a0c00480b50caa25fc4c08091241a0ecc7888033031126064bf93c71dee3a0c9d880b500c619544c0808d24da06249ba810102160a3c673850908be46e47b185991f1a3bb4763820105a2056c0a586bf0f2a1b9c11c855f20613d8e9368fab1db206e47b151b980c63be47d98f9b03720b449a686bf0f2a1b9c9384ce7851e195493680092692339c7b191b91f1a3bb433182d118e53d8e32a808d016a0624085810124da4ec4031808907c216647bb8eb71db2056c16881470d7e1e5435580bf01ce038479483091d15339e00493490caa023405a81890216040493680631f6641149a6808728721afc3ca86ab278602fa4c0c009276202d40318f111e3a3bfc78992fd00e202241f0808f281217341478ce71ec63bf473d93491e2e07ec070866324f216d45e3497fa78e3bdc7418009016a018c32a897f0a12117c4c0839b01220ecc01a80330642494c78e8eff267e0f941bb872b0ed21ba49f7800900c64c6c78049819d0602d44bf850908be14141b593c71dee181c308898124da4b224c0c36b263e00240318f1d1dfe3c4c97e8565064e50241bb8efd0e5607ec3b486e9046525fe30393c70c1e0dac2c18ef71d06002405a8063269225fc1cd8091076600cc19092531e3a3c5c99f83e50cc60dc44c087270f5a1aa405f80e1250a39ea4bfc607278e183c1b585831dee3a0c9d880b50c224c7c4bf926d26ea1234147936d010e4f642cc9345205a3bb433193a6a7b3195404680b503120404936800926923be49bb8f9b05a24d649e1c0e701c24f0a4bfc6070c1e0dac2c18009016a3c7477f8f1725fa03fc3318565011e0a3c4bf80dca6eb196432a9374a5fb0024a364e83a76202d406d8e8328164f649ee92fca7b3036c06a93c728163db432a80cf016a0624018823d0c1e181c1b58578a727021c9ac4f6d8012) (ReplayFast.packedGroup 6 0x19de0da81b324c23b8c1d9cc5d0ced02e61d993c728da23243ec80b90dd300241c78e56817302e432a89811f1a3bb481a80670402041c1688c7318de198c2df902d04720fdc28486e908be1da4360814e93030e3c495489f89864f9c1688f928fb323249e386070c1e19542c1889f0c0e4f1c3078583076619543ec8f8d1dda40d49a2897f85a231b23ecc8c9278e51b41d9822b07da181c30887d88e4719541688eeb1df21c8c389492b801219547248e3b250239c2464d3c7076600247258fa51eee3b64168838f0dfd230e3318cac8dff183c30386551f52160c9d58c6c8cdb002432a8e491c76395c8f38c6a87670ecc9e3946d0cda1bfc1c784f88dff181c30785830caa1bfc44fcff71f023fd47738cea8dff181c30785830dfe3e3480c90351e8e15943318d05205a105428246ff8c0e183c2c186550456141437f85991a06408c68646ff8c0e183c2c186551f36409c824856119de340c1d0840919bd08ae32a822b0b32342c3318e0c8457181c3078583204e4114261822a8cdb0ecc9e383ed07d619b47fb902d206a1afe3318f468cdb19b482285991c1919b6303860f0b06130c80f822b1ee61664675422b8caa0e7c1158cee89f3002430786070caa39247308e710b3233c48f38c5d0b061c4c72e43b3a78e0ecc8f280091c963c047d7838f081d13de7d58fb307c23ddc03386a90d561eb43ca87270ece13dc3368fae89ef00247258fab1f660f847808fa50cc6130c20784f709f2292424c83911f591ae67d783eb081f3ecc30786071f52160c9d593c487673eac9e38fb307c23ddc03380091c9603dc780806d01724b9479483b3081e02fc071927f1d15103e7d983e11eee019c35487ad0e4e103c336cc5d0a123ea422f832727560dda207cfb307c23ddc7d28faf09862cdc97343b39f66183c30392f707da0fac9d58faf0b064f120c2c04f254102e605c828505063e0205cd39f1f4902d62618fe480fb091c008820102f23e342618f928013195405a807d119201f405a8655081e0244004818900660ecc06d830c801301f400480b50caa02e49668f008173002477f840f241a3c441cd8185017602b405c807d00c619b40ba933f0cfe4c6a207c07d016a195435c808d031200c498686b9016a49b4207807d0cda05d435f83090dc34b0493d46bf830a4ec49bd8599270119b6336807c8d7301f405a8655259a01f405a86551e424bf233bc3fb0555061603e86770d72061405a92728d7301f405a86bf1f2246e20c2c677012202d432a8185031200cc1d980db0d71061633b840f241a01f4004860f0c0e3bfc7888f0504fa06140ba858307ca159443192c68cef01f405a8655119201f433b86bf284646e235fc0e901ce01f400493df1df519de03e80b50caa19dc13c830c8cef1afc03e93b10caa19dc0ba85c5168919de35f83db0caa19dc04680b503120094959807d270a0a847b146bf80fa1ae414c86bf010e02247d546bfa762103c03e86770d720a6415086bf02ea018c05f86a50f7a1a3c4c08599258e3e3235cc655016a0c3403e4677881e01f417980091e0a3c4c77f867707c2230a33bc0091e260224963440f9e7201f600480b50caa01f4785808d031200cc673800900fa3c2c32a808d016a062401280312762103c7c0940b1f4a16648df8cea881f002403e93b7081e06ec0d6926f1ffd103e4bf807d1f7200249db8f0b0caa023405a818902163b040ad91b9268e1a3c3de86b90d4a09f4044810100c602fc0a483db07be117c2848ffe80fb25fc00480b500fa483433b806f2816227c20786e1035e4d241f98505259249b428e8efa8dc348340488009016a195437f86e11e211bfe04880b50caa1bfc3708009016a018c7828ed325ca3c7407483e5017e1aa43d6872707d24a9c190836f08be11a42848f168dff002405a806324da3c149728f1d01d20f9405f86a90f5a1c9c1f492a700660c84932467780fa483400480b500c619dc05680bb26920fcc28492a72592117c190832d24da3c3c788804126e201e233bc97f201e01f490680910736002405a86550cee4c147888f8901d249b40c4810b1d8919de4bf807d012202d432a86770dc30624019925c8cef403c0c2839b0012018c78e8f051dfe4cfc1f280e919da19fc0068232830b483400480b500c60fd44ff92a700660cb49298f0f1e0a3c4477f8f01008203a403c868f0f7a1b849be931a80fb4ec403e867728164bf493693cd00fa19dca0592fd0caa023405a8189021625fc8dc926d276250cc0c280630dfe498c7768ec71f5600f40ad8087125602fca1c85c5205a479418e8a169257018c93446ff80fa19dca0592fd0caa023405a8189021625fc8dc926d276250cc03180890e461bfc05f83df07c20e8c768904502b6479418e8a088dff4ec4a05872300c61a943de868f0dfe16647418eb68dff1a943de868f00c63a0c7684677830a01f44bf80091dee19dc93686ff037206bc9a491e51da91bfe4bf807d030a3bdc33b8655011a02d40c4810b237249b49a6807d1dee25fc0c2867727621bfc1ef83e107464c9237fc0890caa023405a8189021604048dc926d00c602fc35487ad0d7a1bfc04494508dff018c76e8ebb26d63dea33bc009016a3c747828f131e2202241f0867703724d2462e8ed28cef03a4a28418580fa25fc9d8867728164bf493691b9279a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac042865903461bcc06d8ac9158a14142e2850b25691af681a86550cc63372277c0091cc201ac18e82a31192022c0768a030d9d051604c831d048e13bc387866d028a1af400487131c811af680781b5010a03ac35e8f9b26ba0fb428293630db61e5435580bf00ca4c8462e8ed68d7b03ac0da808500ce1af41f080bf0d4a1ef436a83ed26c6141235ec06701d606d404283ed0a0a142422f93630db21b6c3d687950d7a1aac05f83dd1f8e041c7984145a01e06d4042865903461bcc06d85050a12142c22f88191e4a3d349448e7f00ce039405f81450d523b543d68c5d0e4e4c5c79e4819836a02140758819130119b604c831d048e227c38980091ce2479c3368e68913f0c7432c81a30caa2aaa387c31d201e3dec79693071fa251747e58abf00ce06d40428e8f01c602fc35487ad0e4e1bcc06d850908be051476e8c5d26311bce04786570caa4b0c12b466d8cc634d2277c099063a091c151892b05f601ac277808b01da280a17dc0090caa39c4725859919ad091e3798099048e023c14d865504b619b40fc900f0c1e181c06c85db0ab21c3c0e281c1001239247348e3b00ce08cc08382d105f51bce32b8099048e023c14d865504ae096c10382770cda03bc013938e8cdb0264123808f0536195412d81f90c1e181c33680d90bb61bcc38780091c924d2c43bc067240d1bce004860f0c0e1c3c727466d8cae023c14d865504ae096c1038277004e007c98e900f036a021433692a1001239249a592c48cdb002472780ed271d091e12380d901ae176c30786070de607040e2870f0cd91f6604c87d90d7e31b23ecc65704e63ddc7d78ed909860b445ea46f3848e036406b85db0132183c303831d1256073c379870f871e15fa379c0090caa392471d84f585a231a2277c099063a2322123c099201e06d4042800909ea39847c68fab00ce080437987231f563f0c32b865504e63a7c0728be7048e2fc437787bf0d4e02fc27793788de70024730831d0d9e0fec28286d38c1e181c1c784150fb11b3e32a8cd119ba196481684ed09c2333c66984b30a4913d604c8ae123ca13d463686bf0e461b4a03ed1e5201e06d403e87bf0e1e0e5c03591e5201e06d4303861105ee4a3444f407d810a1b3c377807c8da7479404c900f0012392433691e7040201b40da808502a204040bc86d30f2a1bcc12346bf8132403c0da80850cae195413986bf01ca2f9c43b8beb09860e8c97f8f9299cf002432a91e717cd31b68f280090cae19547278fcb18d7130c05c827117cd13d68f2900f036a00247258f9f1eee3ebc03383df09861c8c0048e4b23ca3ebc07e80851d16039405f86ab0f2a1d9c63581f10a16148c27a8fad08c60e3c7d44c6ba65e47ba570c099063a0fbc49585050caa335c66883a10812332a55fc0090e26393a551c39507b126060ef8ac5157e1b6c1d1929a92ff1aac05f492b81320c7446187131193195c32a92e29187002432a91e719a11f662bf85d08e47013c8f74713809e01ac95046bf8cae09cc32a8ea309862f9a05cc05323dd026600486070c2202e40d480991e163c4c71e8eff0112019c14493c728da3c74a0485cd07c23bf473d80450d7e4cd407194531df6137433181c1072e3b4c78a848705a2119465046bf801238f41db83951e1d026635f80091cae0e3c04c46ff80a6484235fc6bf013200241c78e608d7f4f1c77b80990172196435f86ff038a1c4ca0485cd03460e3c04280091c9238ec7388e411c8a38d403382d107c201140718aa5266e0e8455147138d7e4f1c04c838f12551bfe35f93c701320e3c37cc0091c9238ec73891e71cd20b4446146bfa78e026405c81cf071e090a155c65505562acc32a938b0b322ada155cfb328ce3eba121c0091ce208ae8f3839f1cd1026604280b90352036499082ab263e3bdc1158ff71f0233ac7fa93af064e15941218ee3020e1afc2cc8fa5013250247ae8045002e19c43df86a70e4a02fc98a80e327311afe3038f8101b20aac6758ff50aca183c2c186551a05090e7c080d9055633ac7fa85650c0e183c2c186590276070437c84c31ee616647d285cd03462b82115c60701720364155860f0b0619541158f8d206a4d144bf80d9055640d40e786bf205908ae05c80d905563bdc303860f0b064c7c99080850352035c0658655119208ac0e287d90dfe0914a0485cd04b607e439189811f123b5c79282431ea20c9c083804501c6005c389809493030b447758ed51cee159407192788e471c8c68690230e47195463646ff8c0e183c2c186550dfe1c8c7c48f771f2e166480247d98c0e183c2c186551f363be481382d120921584636422b8172036415580c501ae0344065865504561f6420783b304b525fe4bf8eec8dff195492f86fe925700244958e4a919302e406c82ab01ae032c32a81cf0fb208ac464840f881e3eba05cc0b9001231ac72b40b98caa02e4047828f04b6009c4c08cdf81fe0fac06e4c6b8172023c32a828f1193232412d49818caa02e4047828f04b6009c4c08b3781fe280e1f680dc93034f1c32a80b9011e0a3c12d87d9119303dc33b47d98c0e183c2c180091c9239c472e91e7260639a2389d4410d3d19de01383b3803e01fa05cc60f0c0e195405c83b328da06d40d992611fee3e047d28ceb1dc631742cc85830e263fd21d9c6771e1606e49a483b31da5) (ReplayFast.packedGroup 6 0x624012801d24ae398472b80bf811206fc959818b061249b40048e4f1c764da471a8e3904fe01940dc8043012a1a743df86a7017e0f7c8f28e68828b026418e82d880ff05141d9806b0cb201fc95080c505f1051608593cb24a5026604c806f00fa4ec49eb801f0062494c062807f0132502c0a244f980660da2277c08d03962cda04cc07d011a195404c81bf031200c4277865527dd13be03e80990caa02340df8189003a009427793b085570aaca2a4185830a3b8227ac0091ca513be07d807f028b00247308e4b0b324f1c738409980fa026400481451cad103e7d185991fd90ece028808d0cb219549ea42f9834e4aca04cc09900f90aae1d08c74830b0b447bf40998132051607b806b011a196432a807f24fe007402893d2814f01940338ed681334ec4936808d001219547248e611c8238ec0338289011206bc16893c71ce20f842cc8e4b28121734147825b1c8a38d401880e3008a4cd492983a1039632b43318e6880fb01f4a0580991e2651b40a28f1100d20f7405381851e0a3c2c0048e3d01ea502c780828525ca01bc03f801d0072013c02a82fb1cf63c3c76980e5076e06e499a4185863a002471e93912816195c1388afe814f026403e940b278e51b204cc0a700fa02640c280091cae03d4a058ff700de196432b80b900fe09c4027932f00aa3a5417c8ff0830b00240c28e56814f026405380f500fa502c155806f0cae195405c807f04e24cbc54642fb80de08ae0e08150814f0aac04c86550456029c668800923d5029e03e83a3003e502c17d80ef0116002403786570caa0a7c1d1820504e2029c5f381e323f2479a1d1c29f25a50bee32b827323ca339a17cc3d9076e2a3a155c09900fa4f1c115818580de0aac0c2422b801239c48f2822a8557007c9eb425983820372123c03506d1090e00483151ca5061607d92dc8133026418e807d281600240c28e611192013c0379366830b01f404c831d030a01bc9b386590cae1954027932f00aa0f645598ab707422ab20c2d40b0caa230c17d829f07f6335c66885d70742102c6654099a78e01f4148806f001217fc30786070cae195404c8e61206a0e3c80c8579206208f42ae8205072a3d9c2a890090a8a33ea04cd3c7030a01f4148806f0c1e181c3088243071e02642bc823d005a2cdc1cb8415048d090e0048e710012502c17c8e4a830b01f4a0592e500de002493081851cae3fdc7d28f351ffe03dc1ef84c3278e33ac9af8599128e1ba47fa92a30e621efc35380bf01c649fc74a4185848640b49e390350cc601f4a0580091cc2196432b81850dfe068c13a8a9e848701f49e3824301ee0a44a05806f0cb2183c303818503460aac1b58579076608f20c2c0f725bd05161fc88c081331bfc07b8291281601bc32b82bf24fe09d203ec14523ca01f4789808901323c2c77f900f1e164d2478280671e2e4c040048e3d00d613e40c28e7a828b01f477f80671e26022404c8f0b201e3c1418e8efb035e03ac0a28f1d07c209620a2cf0b1dfe4ec40a283a328a9051607581af0112103c2ee8144881f03ac0d7839f80ce4bba12cc0bf0d4a1ef437b82ad0bba051478e85df1e35051603383ef0bae174414d8559287501f604c807d1fee05140ea926f1ffe130c0048e5701720e7c32b8271160d051603e80991fee0c740a28ceb1f72183c30386570bda15ec80185df1a8905167c080091cae09640a242a38536176a12cc3fb0c0e1844369838f072e1414123c4ff039e12220a2cf350356002472b80851ffe0f7c0a2838f0d4505160048e571f7203ac033827d017e1aa43d686e51f4a400c98d8561071e3fd203ec14523ca05141238099001201f47309035205a198c1cf80091cc202e412c407d80fa0514004840f054639a41cfc0f500d6023c32a80b9073e01fa207c24700fa103c2778fae881f01f4151c4c328a901f61238099201e06d4042800900fa39847c68fc3205a01ac033943909f2061474f42598cae19541388bf080fb02640a28247001201f420782a31c923e4c03584c30cc625540c282588547103c03382590e4608ae004822a84b30f84151808f201e06d404286570caa1bcc06980c701ae13d405c82770766096227cc0e524d513de2da8df489eb00248f38e6926d202fc35587950ece171c22f81570df1103e151900f036a02140048e71208a01aca1c840f030a3aa2207c0e50e1d0a8e04780090caa393c07a80b905460e7e00f804f27e20962151c00923da393a03ec099028a091c00484f5081e0a8c7248f771f2601f41cf440f813205141238657018a07040f187d90df202e4138933285470264123814509ea0f8420782a30e461be2151c14507c2103c077808b048e0264151865500da037435c84f90b3201f4678440f80ce02640a28c6d048e403c0da80850fb21afc745840f01ca0fac27b80be89eb002432b86551ce231ac8224145848e026432a831d028a19b47c686bd205a073c27a8eec8cdb051404c831d048e19b40e786cf1e4a3b54168866e8d9f515480781b5010a195436780eb275a0e8c38792c51dae019497785b719b91c3e9628f9a8d9f3deca13866f8caa31a2277c65519a2335c26185992089051604c831d048e403c0da8085001205147308f8d1f8640d47a0806701d613bc35e902d0d9e024c1f6850526c61b6c3ca86ab0cde02fa367cfc31e82)) (q (ReplayFast.packedGroup 6 0xac44664f4d83d6079406e4f47856e0c727a0c73d0ec53cf60448f3981060eea79ac089010e3c6a798c7b30f193cb679287609e53075418d4f258f66191a790c3ed0836037278dc52b0b413c5e21184cc9e2b0a6417293869e1f019c395932725064cac00682329e1702241f086929e13022c07780dc9e0b00741124efd80b602a277dc05d04513be69a187249def0c9c779c3711ddb4dbc03c4eeb838a03f45014ee780ca11a43d29201029d0bde13f82f69dc7187c1144ee180823b7607480789db34ee405a82f69daf134c0d34ed580820dc4769d36f016d3b4602780a89d9716bc1ec4ec7838e0542762c1af00e93b060dc82d1028d3aee01f80788ae30a5475a456b8ad615c430d4eb78ea611ba75ac5eb05813ab607d9267032e015c13580a902723aa626a8ea38c42198274ac08b03493a3e26b8660866f1c4c0cf4335866e0cd430d4e83810e0a1495d4e7fa52608ca11dc2d104764a641184e7b87aa066c0544ac584d62b1273bc7731ce31d842634aad809e4cf41338aac9a1307eca279293046108d668482349cdb0fdc0a24e6980da073406e4e658a3a07d2730c0b71cbb500404b4e57839e0542729d3831c9f00748f6425980da0962725c2690cc13926143932a9c8b06d40b94e418602037271ec29303a22cda71dc1d11a1938e6257842f0e1938d6191836e9c1b117c0a9440f839a01b42074df7802a0dc26f9c3fb19b9351613e855f0bbe1722686c2a123f1342699183749a0b1ad434f4d03829247fc33c4cfb81e606741ea80a899f318743304cef84fa157c2ef9205046533ae11986e30dd61c74396876906960dcc249859099cf11a40a74cdf8a8a087a66ec2a10bb1335e220812899a3485c1124ccf88be15640a24ccb84da1982636d2930e4d31ae30e82dc98bb014c8f64ae187d60512564c31105b12b161eb80aa957f0a84559c3f901b92ab605584d903412aae150830a95470d642d592250a9d1d4e3a985fa951f03cc1e980aa93034bac03c433183361982197c331065e186a4aac05123d9251e3b8850e925709f446148c9826a135c0d148c381ca011440c48c1846e227e99183709033020c97c47d981064cd23e2c06724f11f060338fda8f7f038c99b47bd811250aa3dac27d282919fe034867e8f5b06b496d47ab84fe0ab23d4c08925451e961ef93148f47020ca0141f389ae07ca3ccc05d24111e5e32a92148f2b01c466f478f835a512a3c4c1ad26fd002600491e68ca71874329407980c601e203dc06300f505ce04281728463019c1184179810a05e21b9c06906e50dc60348370812b020c04a43a781120e9a1b7c06906dd0dde034837686eb01a41ba423580ce08d211cc067047108ce0338232846f019c11b414f80ca053a0a4c0650291052e032814a829b01940a6414780ca051a1d2c0890749025e0418096849b021c12643a981120ea2125c08704951de603692aa8ee71ed43d447518f6a1d42363c7b50d8d1ce63da87788e5f1f0439c46758f5a19d236fc7ad0dbd1ad63d686b48d271ef434947198f7a1cba382c7190e091b2e38c86ca8ee31dcc3b847658ee61d923a9c7730ea51d263b987488e7f1dcc39f47878f461e3a3c0c7a30f011cf63d1873c8ef71e8c3bd46818f8a1a023c2c7c50f111c5e38b87988ed31c5c3c3475b8e2e1d6a390c7170e411d9e3b487968eb31da43c247318f2a1d6236dc7950db519c63df86708e3b1efc38e46dd8f7e1b722fdc7ab0bf51a063d285fa802f1a0400b467d8cfa005a33cc679002d19d633a80168ce319c400b407581ce018c03a472780ce3efa391c10700ca4aa238ac1ab06111c3e03793d68df318e432646ef80ba483a055c08b0155154630f8550875b02441d643b181220ec211fc06f047d08f6037823c848301bc120425b811e096a129c08f04a50956047825484af023c12b42eb8caa0baa22bc62108ad0546036815082af01b40ab40a9811602a20aac06d02a9054e03681528a9f187c2a745578c3e155a2a9c61f0aa5155630f855488bb188422e44598c42116222ac62108a9116e310845a8c9f187432746518c3a1942178c65505e10bb632a82ec85d3195417446e9811a470a0c1c08d0305061e046818680ff0e6c03f46e580124d5a369c6390e151b3e03791b68d7f002473846bd801239a235cc0091cc91aae0048e608d53002472746a78012392a352c0091c911a8e0048e448d3b0024720466f801238ea336c0091c7117360048e3c8b8f002472b44f7801239b2207c2a1271d01d69b28074876707041c2c06d25390c26042810502e508ae036822a860f09fc07582a685574b3c377423b836a019c16893fe831314748fb418580ae04ba0a2c071070902d63b4871481330a2403381b505ee49c437287ad0e2101fe03e942300fa0a4c32a830d060a03640a29287056e175c0ba8307013201f41498655061a03641828145250e0adc2eb830702ea01fc03e82930caa0c340e892cb016905169d8807d25964f1c7fd8174817f139c61440b5816a3c2204cc6551a1101fe6f985b709ed01f60a28fdf00fa05147ea407d80fa051403f81bf27620264a058655011a0624012803104760a7c207409980fa49b40a293b101320c6403f80bf037e0c2432c8657030a2a8c155407f80fa051403f84f485f3020c07280450129051604c807d011a002432a8145037e) (q (ReplayFast.packedGroup 6 0xadc18f492980da01ac4944ef99df2025a887c12508913b561918ed485535134154508180e201b421784888a27144c06a80d10a09144e289807100da121484093692255420688787d70932216a82fc07100da01ac841905f08ce4202887c51300da01c42428858a1a341dc0b0905892531fdc494905300da01ac7f8c15920b124a603687f700d6418a3fbc7f702be059486447f7a1a2056c87f47e584724a640a745d982be452a289c51301aa0344038806d096e12f42838ff10bb24da489891270ac21f922ecc5d90a2612f406880d5096e141c7f8861d00e24b9c49487f70bd617a4887831f1095443e03586bd01a2030c03681f10cc20664836d0792236056c875492981a20354283806d1251176628980d101aa12dc283806d0bb241b4973892991564b94494506d81a2035425b85070bb21f963258513096e12f4247885910b6215491887e49fe301bc036806b004a0064836910f02b604d486d45d981aa034c038806f0ab21764452c7f722f245d42ae917a8fef1fdc8d5855f23591fde2b0856523651f96038806f114a228c45a88ab0c5e160428785b30fc33fc43b54513891e1fdc40593630fc21fa4327860d0c761fc428982f326d9144e3fb87e505d60c6c0b881d50a261db43f9875f27f94db64a39240a6d7251c334536390161fdc325848f0fc218c49b18665128f251c3e6536380e201bc2d985810ffa16fc3ff5147a6c648a288bc4d903e1208641087d0a0eb01c4036806b222e41d40af9146a6d31f5c42c814310814d9e2d68556a6cb14dc2bf53638e9a1daa918c42126be48c4914535f824a3f929aed1ed003e4b4a17bc1af05ed4d6e13e87c48cff19fc11953578c2a186410b535583f64d361458232a69304d4097934789ae11529a2c0d9019207d299fc0c9018e176a99ed24f25a51cd61d385c90ece1cd299bc4c302f14cd60de828d286d4cce0d98107029d4cc618882e8a64b0a0c11c53238372053a990c4b3236e473298fc10b24a14c6e3c38762959f26a40928ace9043049441053198f621ddc2a353178caa1982570cae107314c5625e870c8bef17dc167530f8a56151a986c1c320714c1627093050bea17c4985c59b24fa19920bac175260f0a842e9530589c2401497e454b8c4a190a21fc5f5087e152a981c65f0346068402b80aaa60314dc2a752ff8e7e1df27dfc52b1f7e166a97ec4e1098d4bee2da85310b354be62d780a504e54bde1a78361006d13e600e84f8a5eb45748b4859922e139fe73f8078a5d71d043a6846ca4ff12dc93f52e78c72193a972c14322354b8e2fd92df8e92110a96ec08b0056006c046813503494b6e3a485fa902f205c16f52cf8116006c047802d045209d2966c08b011e09cc13785ad25254b2e25c8454a53b022c04782b725394b2632f8272a557022c04692aaa58f133c2568f92a58b14ac2a452c1861a01f2955c4d303da068a40bc81701222324188807d062a187496084d70cc221e400d802d255616b411452c38742166a960c08b0056006c047808d026a069432f939ca5770e842634823893e48f23eac7d5024a208a91cc63724714ad6210849508894ace1d085a09193022c015801b011a23240cf52ab8116023c046826f04ea0c54954c65f03454a8e00d802d04494a867718274a53b16a41394ef787ba3bda94dc2752527006c01682288d0b1a143e4528d89c21322944c03b1cc14a1e045808d0cbe068c1d981a4a50300ac0658150a4ff18ec328527b8ee61f22934c29124d149e602d80aaa4e7084c10a861aa4e3186c10a82eea4df021c13d93b8a4d3081411e52678a36141a932c0ff0839498e1f083270aca0dda92fc08907be1a4a92ec289037a4caa92bc057248703c412f80aaa44b18b4333521b81f648560e180dca423071406e520f851e0952129c28f04ba081c12947c38f861eba904c4230991481e8e98644a36f01b48db52058a56152a8dfd1bf05c13cc6798859ca3f3178c8f5c6870f6d32de2948531196d46fe31d81c3237d3b4e769836ea3cf428c0b1908aa3874eec26451bf83ea12d48dcc2d90ca146de0388484a093130c1d2504580ba04d2821c5750479335e0258cd6a073023c14c80dca06b110425246b388821acc05b50318206041c84646b38d6604a2816c3d7015616a420e50278ce21a420bbc06502ed0aae13d82a705564f42811c27b03fa093280fc3e50aba0dc280cc1c70222054a807c1c905ca0a6418150098b3a0bcc12282e8a00b1d943e687630f0e16dc2cd85ef0cc9400e1358fff81e202aa7fdc4d9014a069a7fbce3d063d3fd67f284e70e823fc68e386649e530bcc7944fed8a5215227f2c421092211127efc7710f9904e62678454826704e400e81329fb716dc3334fd58a9e0cf42214fd188aa3f3e30a854e9f9704947b34fc785320c2a7e1c0f308393efe2a387390f193ee67c083bc9f67183c3304faf81e602aa7d6c70b0c1215427d5c73d07793ea627085109f4b1d0c3bb85470bea110a7d1c4210e86110a7cfc61f0cc1116621784589f370d7422e4f978f0e16827c9c42f08ad3e461b185549f1b1e2c3ce85e08b3f16dc2cf4f8983da0c6a7c0c7850e6d3dee3b6850e9eef0d7490d4f738a7600da7b6c4e109953d9e04280891e2e108c7b1d2430ec13d763d886469eab1db43b787430f6611142f886469ea314ec29c8036919b) (ReplayFast.packedGroup 6 0x1d7c3c587a71e2e53442d154df8b7e18b43324f5d858a1e9c7ae54dd867e3e92a6dc2f305860ba2a68c24529a153660b882eca9af310ca298c4ea9ab17f43008578a9a7102ca6654d182e2533e16182eea99b0fa41d754cb88d24292960c0f7258153261228f1aa96752cc3be443f867e14ac166843f240a10f494554c78afa14fc38754c589ce19929cdc5290c4e4e6a7b9c2c50c6a1a021b2c5570aa20d947b954c38c2e1e5aa60c52704321542a5fc63b0e1552f625f870aa95b189ca5654bb892612746de54b98a6216fc2cd54b780b202a2a5ac27104e6016407980a8a9671d242244f559eaa1452a58d2f70a9d10fe32387b10eee1d0c21f8442a95f16cc2f654ad8b0e19126e6ce0509223732a55c33f243152a617481c90305529e26a83c107d2115421892a6a94b0c548f684f4a94713543109316a94304ac01b549f89da131aa4ec3e9254d526e06c830aa93300cc953549789ce36c24c7c10b025d24b649684e7131d5256147825aa92700c4019825b01b64a9aa3dc0d701b251eaa48d04524a20692a47c2c5059d523621a8036a9170494926548985c63d62a43c58b290b16dc2f054838066008409a54818caa3e7aa3fc7650f9a19929b8c5310c4e4dc2a17c5310c5a50baa3ec33b065a153a10ac215040e1542a3dc25b006a4a9aa18c58928be50c43e454798c7a15e2a3bc6150c12120aa3ac359260151ce24e84e128a63dee3af8f7aa8e3071c0888182a8df0cf4980546d8bf21112919d1b524663f92a35c7b10c8951a63d88648a8cf0bcc0b882eaa8cb14dca2c546382e20bcc3b982c305d5517e31685bd0cc9517626f92309b3b36746d154598c7215e26cec5bd1b39367e2db85bf1b3d35c627084e71ae1515619c80330c760544246545388464bf2a28c0370592512e21b861aa887108c78b9233088536fe2768dbea8830184114543f9c1e13846fc543d804208a2a1dc75d1e2d3e5e7cb8762a497492c2245439893a1122a1bc2b504ed50bea1785a29b4316d46d047c38f86191a2d1c5310b7e168a8e4c5b70b16472292cc5b724b150ce3c387cb0ccd43ae1118554a1c7438c877866321d550c63d993bca85f1dcc3c6542b8b7a4892a14c1bf01b9509e2b091c8a84b18948ea54238f62190aa10c29b0bd950561c6857ca79b0b7c18d5399821604da512c49714494bee3c392faa6bb0a6c2eb5337907e198239ac3e10e693a0e0da8e82955b03c4556481981ca206298cc3f5254d4c162c39318a543196c950525d80ce49727d3c0e71f4d3fd63178ff49dcf06ec773423b851208ea686c08b1a194b2e0829398808b011404b52c185224d72958c5b72609499e0db9336a05b03cc816521b8526486a7f6c1c524cd3ce602180949e3b0a149e84f1381d61eaa3d4c3dd0f511e9603487a48f4700ec3d14f11899e4b2a780c20f047d3bfe0e593cc9d8f072c0c14e7b8382054a67dc5851fd92b1614f90429557074455549ff82223b1a4c8c0f3158925ce0778e7a91bb02140448f13241a3c440438f0128163bfc4ff8f1d0c1e181c46e41878caa061c01992b101b24a9c0e4807c907f195406980d10052035495392c08dd3072c374473f80ae33ea265c4cb0e7e20fa400c5650cfd1cfe40094150112020c2d685a912e21cfc79a496187f60a6c06e48dd8aca160c4314801930a16a444844cb810a02244b9880109ba2374265894891bb50540448f38900320044b988dc925f022449791b5129120064b9880112c225cca0a8f3d0e6e1d74042808913223db44a451c5854a0c72400c9730cbe200429281ed106520064b984b9122212fc259898b100224bc344d4130d1247124b9d4150112020ca1085ad0e7e02240438f350b3e25caa10c0890106021c44e941f8b3e1cfe3c8873f0775506e10292d2a82b20fc2d78852a827049495a4f398ec61cf479c5409895e1152a02c4552807182c38553ff85220902769c031003a08a203bc0770002003c76953f5840a08fa9f8c15f0b014fbe2f391eb0c914fb6074867ea37f0c448df53e986460dca9f3c3f50536175233fcef30cfd4f8e1fd93df83a21412992c20126494f7602e8136a40b0cfc90253d9899e115a9ebc6330c5218bc7154d0d80d603b468653d583f60a241184ed181da3b420fbc05103ed0cbe30d832f27a714fc01b51c98c4a472433253cf85de0c329e6c3f30a094e0e0889382a6eb134c9ba53cb8af218f40a945d3839a0c2a2e8c5d101b6174a9e4c29104794f1e24a8499093636429e2d32706dd4c663138529263219129b8d3710c894d362b2934ca78713640d353b78d3e1b7c10f53b189aa116a9d7c6030bfa12329d6c18d01511a363468664a75707ec9ad53a78a3214029d1c1ad01d605da37ad3d10dea49ba1e4c3c90cc14e7e0dd939d88d205229ccc04302514e461db80969a0b010c0718d04a717153c30a845aa70f47ac2f0478985a21e229c0c63d09194dfe3db8648a6fb0a2c3ec537b8c52191a9bcc2010f894c261419308a6ef1f0c9de53758b52198203fc07f0d554dc634087aea6db14dc2a853638c2a182424447bf810a1efa972cf0b0d1d160614490148afb1604304857ca367189433251ad862207d21d2c327074946ae3b88510a2f7034406181f51251341604b8d0502513bce00a80051de545e62d2854e86930d248bac71d0d2144c62948546a24f)))) (q (q (ReplayFast.packedGroup 6 0x5334a888881235e06540c9818f0b1a430487a91510f06038c9a18f38a0132f546228c292a5e277260bc4e70a1d302605081730b46543c91b8c09179e305c6068c0b09c248c44eb4fc7aa7e3cb602d81a49e4b10a426f922899a32fd46008bf917e60e8491b8bf713aa0494919492d925a144a60fc1352a7d226e1778fc705d5221600f80312a69154e1b085529047086419e85568b4731440b988231102543c0508c4b181e30746268bd7058a30e421183a10b46312431c870b091e277c09284450e8e1d043c391c70eba475a440d5370b4a530c2a8806119a1208e0b980a102e2543c6258c1d181e314461c8bd70742108c1628f170b461d8462487450c721c2c24794db13bd165e2db86310cc914d61f983ac884f1edc3c08568884b14dca174215824a208a0b9d50f02e6085462143a3874651e210ac0a1184a313c60a821518cd0d0624f89e8842b31841d0900909c2514c2d294e70ec6316c39e9301067a0ee20b9c0a12a1e05cc61c8c1b187e2f54162862b093a191c3d791c70f621e2c3a18703110222146068c450a6a17d42128427042a50e4167833d0682165c2df85b7187a53c462045978b3a199c14281fd0cea1bc49e845358e86111410ac12513b905cea87821502e6307a271d48b13a905ce24e84230b2e52041d0947311362f7c162862b1e4a191c3d887430f4e110c22285330a6a22743b08341024219e479684c725a2138c0b95481893a330c6318f250ede5202796c4231e5a474463154cf8a6e154aa40c49d09c2143aa17c38128f14eee12294ce983f3144312948b13bd168e21185a3048a50ba43fc5a526d921f62d28556842b5524aa380a118420e84613862509c24ac4a738c23183e21f443f85a529e24db41b0834f29024a4410a921727760ba2aa4c0a11811551e0508c1caa8b1cf43a34597884612745e78c1718220b14315947309c23c9432387c90f6219942cb87a6aa8705cc9688678a43f487c32355418742514aa9fc1a1034a03bc0554f2d893a3cb2a9ec42323a13cb63128f2caa770e84a394f2d9e5a4a36211928c9e633cc43224a339b26128c5195539858e0ba28f0c3b323c154de30b853b29fd54d609a9524aa674e949208c9eaa530234011951c842b0854a945531a5220ba2a97c4e7246154a6a949480aa5b023401694fe997b18943158627197954ae29885b50b3954661d09518aa53034c12a5525a3ba0baca90c1c3034146c627085bf074246c2a8ec2eb05da023c94854f793d2126461a54d9811a023c17654a18182032c0fa88c8a9034a4401b940982fe53faa02cc4327fa30d2948c2c7059200da74ac08d1d29489606d80c9057d47760d081a501de07d28cfd49d07b104a6094929103b902861ae80a0a0130e849588c648143028427f8f7b885e135ca04479787424ac2050c0a116120d743cb8f7b188a135c804848f08aa10bc61b849913d5402626b8c6318ce305ca9083a1182630da7bdc79709ae19542d58cf918cd1e5e1ae8c6309ae1e5ca878c45182e0e8460990b7186d304e26f8f7b23691e5e26b848f092e128c22a842f147d02861ae80a0867714c42df9009244902860508b0909ae195419d8c3f18865484a888bd51852310431884e70b6e19943e687710a1e123ca02433b81422c2419d84d709c252045878797182616dc95883a1182a54846058bcf0c5e10a433287c90ea248a44eb4c13982631941d086f92a391e5e26b86550b561e5c3b6876b0f16471c8cf85b70cca19ac2f782f30b3a153c12294f6a33f33e46324fd18be20bcc2ce84c9048a53623cbc4d70b560f64287848f08aa117430a861903221e5c7c840a186762c24a4084d701423f4461f8c410b6e467c85b8c28a33f139c24b8947236542de21794089fa318942708fd1216e16dc95891b307421f243d991dd13ad42de2708c130742501c8cf4fd189c22f644f284a3243e477a62cd19f23260edc85b488f83d20c72050c33b1612520426b85ab07b202844478c410116189426b95252a3e153c29b89432941223e2d5862509ae13844478fd10f5e471ca6f91b30b6e51d462c488f8142022c2d5888f2942153aa93c4e71a4154462d28cf88897182c225870aa943135c30a853b0a72528422d51d78b6e0e848eb95110b36091417985f505da05c48e854c38a9e530c2ab55258f3e1ecc7e85523a3f24ef2a90c42f09621152a8fc5bd0b1217827e8c647091e3f42a40c4d70b4a5202a3ac5ab28e9547627092b129ce316219dd4cd0b560d8c19d854eaa3716ac1b1854eaa3310a42769517a00a131a9c3c5b7270e4ef2a8ac6870bc1544e2768664a93f10a4a4f55118b6e166c2f78666aa1f187c32a950d8b564762a85c7610ea248a2a84c32d0761541e3a88760aa0b135c98b4cc38c4a18ac661433b86765272a81c5a719f1525e2709496a77705c4179866927763db2a80c4ed09c23712a7fc2ef05d60a6412a54fd8b524c5aa7dc5a7294553e62768dbca9ef185c17454f5867a481aa79d1d30c8553c62d29300a9df13843b087c91eda519ea339248a9db16fca5c927d244953ae06e825506020ba2a74d21f0a95481e903930ea9cf52e493e94dea5bf4b7c3be54e5867e510aa71c7670e5553869698582a9b7049422254d18caa47622d1c4230a6216fc31694b90b461e343e3877329b6199a200d2a708020ec22d1c5310846) (q (ReplayFast.packedGroup 6 0x14bc3d887af0e861d7c8e393f9088a4a349248343024206d4aa147df865e0b24163860d0c3202fc44b8bcf15fe2f4426b8883091e128c840845708aa04b43ef8bd291072c54312864724e2135c441888717b52f4644b8bd1093a2c0a5e8c897087f14ac1978605058627a457d852b0c4a3d745ee8b03084610fa4e8cbd517a2522c4e8443f9836310421f85a718192f7631286470f6e1a1ca434bdb895e115c22a812d17a70d3401b4bcf912e0cbc1618bdd160e276c2958c270c4a13848e48c3717b62f4ca7d8429179e1dcc1d08761236930de7ae84291609309e61b842918792f7644b852b1ce22bec5828f97160527a68dc8c26912f27a433584d70a560cbc05f8bdd112e310c44c8c6709c218c471c8c150742539c9858c5b0b6648ac61ac2c9058e185c306812d006e0e0c2bc49e98a560cbc16180bf17ba30d4621863709be10a43d3874f245227a24f1c63d0c3614f49e9432f865e2c224eec4931b8d1f7660e84a113bd1f2625089c28f674ecc236432f8f921ecc24e84a3091e276c4ee952d0caa1f744ec862109ae10bc7c98455025a0cf498289e30c7a0cba4edc4a3092e276a3d9cb0f160e1f2458a84e1239218944d98b112916191c58187b329f653bc1d08b00a80b191c938c4e124e14f363d887af0ebe471ca3384c8a6ff138431292710c8d4a1e2708625243d49c63d787b9238e1dc4924851105e607549e647c38c4a1f0a8add15b0a9110fe32387b10e860cfc21f84489f2f10847ae4e71892e127460c47c9817e19ac94387c90c4210bc63384e11ce205c42708c6117ba14ac3188f97048a0ba417986690f8e1d7c7b683a11c7230527cbc4e123a63194a7d8c1507423e5c7b64e7185d60bbc93882f3048a188c31e86690f8e1e2c6308c5b0b7e30ca3e4d287017e4dfc3e481711ce11f2627082eb05e654cc3e48c6117ba30d4295842924654dfe05f8c669ce330d42148e70a50f02fc621522b895e3e4a8dccc45084630f67ae8bde8cd746e405f8c4f017e30f46338c610a5648ac3028bdd1886108c91987610f1a1f24a6b866b074231942d38c14a45702fc6338c43084613849158171251a1d843a2821513d148ce16286310ee548ae1758bdd05e60b14318927b2481474e2db859724fa16728dcc0bf0142314a34dc7190d35456e3bd937e8deb09ec37a50098b0e2e8a7aec62b1eb93f462d9859c9ce339c42958c609ce350145ee89d70ec130f605f8c249853190c8e992c4981712842498a368b4f169ca6848858c6e050c4424bff8c6e0b142fd488f911e03724f5c429110b532426440bf814202fc62380bf189648dc05f888518a230e4615852b09da10a46078bd70742275c7384885817e195426c950318a214ac61c8c2b17ae221462649dd80625022442c62f085213b444249d7858a18dc3b9492da6be2922442c2c5187910e69439232817f48dc05080bf16150b2e91582be817f028427f80bf08722c3c442852b125a2774a6989d705962c14270862f08521e9c4d98afb0e9e48a24ebc4e113ae302c1d0822722b5275e27082272212456c1d08bcf0286275a4eec61d0b625414614492da032055401882c929fd2216631852b110a30dc5ef89eb08520b1431b8753245110e605f84ff08722ffc4968c6309c21874a6889dd18622f644f28499028648c489584bd184133463b7850e97ff02fc27f843901422c54270851309c214ac32a84d92a061874a6889dd17fe0b2c5888b0515f618bc8dc4c3da4f6165a614c4e113662c1457d923116052ffe270822722122c144d98bf382862bea4eed01902aa055c943922b00620b2406b80d929d5221626f8c36817f311405f8c3f110a30a437c8c3d29be1f343b889dd0932143a5e6c4d92a0522168048c1a887310e45fc8c0709c22fcc60083a129ce2ffc37c8cd0887302845fe84d90caa540c21c8c028cd7138429585b70cd63f443324439980e136421c8bf9180214ac71c8bf5179a108c21d84e10c62165c3e3875f0f4e4a341618171110910e621c81710caa1364a818c071806475c5fb8bf9180218bc9fe85b728fd1f8631785b70fc21442a19c4e109ce36da05fc4e1017d46e62cb842924f510e621c860d059246e2a15c4e109ce28d28ebc4e12a4d46e68dc94a109b212f4a8591d701ae070c9174439887251ca617d433186510e626c82eb05de1954a8184390c3a49c431c82f3048a301c61787c70f16300461985bf17fd30ce295859c88731364a9294ff006a00c421c844d280530be9d28c33285630ba938c65524e253faa85c4d926a6475a442c88529fd5326a83846c9f0b0ff47c254c39e2e520698d859a956701c4559547381422ff2a21c3a1077150be1d0833f27f2510c3a381710f0e5324177527f85b249fa9e8c42909be542c9fe52eb866a0512919c48709120fdc2824c1f803e00c460f4fab9f561d8a8ebc1a1034646be02b8134a2a30a7c99e51478a9e018411250f5874248ca604c42125d5279e08a81549103451c287478381b210722d1d507236916363b68c1682e70fcc1d740a1814205cc2d1858d187e30845ec8c6309c248dc618923113c9163660480a102e6168c91b84ff0b1a27645e88c271836306427083a10852542c8da458da0120e842c68c3717be51744f5458d88461384958945329ce1d843a8858d17b6279c9148c328b1b543c32085410caa) (ReplayFast.packedGroup 6 0x49486549078a2622ee42d896909ce22ea476c4751163216c4358513116224dc45dc4e1123d22c627388728ffb0d748bc447588ea169e06a80d1095e169a3f9c49d243911d606a80d108ea169e28291b688eb18f431d862308ea169c4be87d191620b1442d8997122a01c403780250032201c09a8951024a138410a842321b643cc60287408b4f188c247885b0c8e18ec31e87fd12ae1f442d387b10e8649c448d82151015169e311848f0c8e1ec43a186090bfa241c4a687f3024a50e419e88bb22f2169c49e833f11d91f460128019026e034406181f10fa20b7c49447fd921e1ff4a45894292af188c247885b0c8e1ebc8e389571236517c270890692af188ca15880b2916255aa15c623091e50ac32351eba3d61912813d02700f1512e6198219048a09c2a1bc5a9056e17b27d1d2471f461ec2a17c2a5063150ae3db86872a3d50261ae9300981b02946064f918b563e42686c1d11a19011607280449e73038c79c51478b5a451a73dc1091cf5312632a8c48a7d70a349f54d4f80ca353a024c04906461514220834a913f159444f934ca80b1b9c34a93f7816e001411953d79ce202829e9c2b5055e03729d9c7770a994dfe25c8524a63703f49c752b9a1d241dc0ad9118a55b1384920529f813650da92cc0d701b2175a1ecc08b01220f62924c60b0c1a046a913c0cb019a0c2ca9440ed81da02aa1aac53906aa153a8e4d2b900f947163668690a38715cc30d51b983da3b5a8dac423088d451e29d82210aa141960df92509bcb069c0d1810b208930eea808c3b1bc9415606c83af00f93fc629d8dc69f2f00dc0bf951c980f4f5c6034f938946355a782d4f7189d1fde3fb90631fe2414a738c65517b9390631e944a9bf3023404782ee9b8f16942a84dbd83a20baa6dcc3ed0a0d1cd619385990aca1cd212bc28f04ad36de33093f70345361e17991ca9afb01842a74d7181ae4ab26b5d47b292652426b2c6170412451a694c1c924a133ee0188f0493a336e44e88dd499331d747b64c83907e068c0d3808d1892042c9c2805f00fa0cb401b4c63876214e4196855498ab3154869905502be432a62fc1030291316e15b827693ef12744fb4c5598a641740b2910298a705640ad906498a30b7c8934c4d8532096a625c5990499312601a803124a24a7c06c8c47a54e01f2441c0c51105310e14e823c8bb70a842ed417b82f606840e0811a951f016c5474c3d853e08f2346c6250d19110e2f884429877139c6dc4c279ae2309a61ccc830b7e32025ecc2d923d125a64b4895709be24da50acbd9142930de26b91bb006e04ac22b4c35942e049468f4c279ae613b46be4c23a85629042768a369843292460fc4df147d306e27384e1170501de03480769823017c09a4c0f89a633e2446c6251119303626c8eca980f189c6e94c058ac61a02600c2ff1c812f762698660942b285468e4bd997b2124c5ec84a1140d2f6e00c802900d601c41b4839897b3344c24d8a04942b34a424a8a14878b0f143304bd78c6e10a41d084ed0cd6541c263498d89a626325eac4891cae120a271c89709c5278631286291bb1138e271862113c12f4e122839b0b412f3e06380c5061527a6295859a93a30e846af44e389c6225e20a80a089c7138c44b8cc318be162c32187b11842221c7d2833f182119ae2768bce8a97108c2108db689c7028420a84e30a5602840f688970cd646e42a5862508463d744e8466b8a56308c33589e88a973104622858b24b2152c17991c489c7225c5fa8c0717f218942714bd185260c2a2a5c5b723f2152a5e7c429244d225e0508415112e18144f0c0a109a61954443898c93130b643274897912e48dc6308897110e48dc4c48c43285e30524c6c5b10cc1262644b8887246e028426986551b4a356c6c383a10966105420185b1075e40a433044b58c7612d43854897910e26244c689e11baa35ac7178df908420cfc27684430e821d742648171112d27864f0889702e22f3ca178c42979f35946af841109da13243b08745282628824f0cdff285e35ba4c6c887131230146bc8da51ab614ac4c681711b0e10448e8876113ae32624c6c0a103da134ca7f81a3003e3eba4c4c0a109a6195467c84150b61225e05084d3183e53fa332c62f0f661992446c62f0c62327a445c639297922162148884911318bc276842923861992443c4090141220e06485088fff4a2c67d47df82fa0baa208c423085235e21a1c41107fe0372197c4d708ad0486525849b1b7902fe98d91d08143048405f80a1188d02fe050832f02421f7c0508121065e0d0c61d8c55017e4dfa3eec4970fb91f7e25189e08fbb128c51c443f892e35d21a1c12128e50cbe0508121017e314a090c1211896048419782c9058e18641a184d7087e123c22b8455025a22244458bd2887f10fc1a184d70a560484197861911122f5c61c8c51111618ac7ae864708521ec4615878b0cd63134a7d8c0f074252e42cd8c490b6612bc61a84568cd7162c9c3443f817e04846274343868619ac09087dc868710fc3354121865e0b241638619017e1f7c09084d70686123c22b8455025a220c251834d0ffe200c9484883931a26245e943438fbe0d0c05f8cc3180230fca028c6286871f7c05f8c6082431f7c3358121093a3082090c66b0fbe330c61f8c63112222346108bd9084613847ae86470a5a))) (q (ReplayFast.packedGroup 6 0x295421e844128d51326247843d0882550c302955d09ba13244d889a5277a4f344cf44c9891e550c220955d09ba10f408e86211472292426481ed1869132632e8409034e519c2648a229473550c220843d28d627f2264c09302e20efc7a084c893fb550c247861f0c0a188451c8a29088210f452f93bd2aba137452193cd13f955762fe86032aa2120aa35c62511da51aaaa2d36f10152406310954512014a2e0f6852495bf4a2c2a344fb89f60372566c62113462b7c2508accaab707ec13e8232aab31a3c05b5557a6de01ea1e5c3cb06d155561cc955381e60f4c77e5551870e4042aa7c5291ee555360dc8c5e9e4713f42924adf8c3a2b7a39acf3b1e963c9c79187351e7d552e2fe8603038a070424344fb89f64c826c6c58914b528ae6c684a31455293624e84a114992b5e0928ad68fab047432e86210fa9294624e84a114a155162fe860300da01c42444af195e2161457c5543aa865512aa4c4a11471551630e8621137e2dc42508b8eaa87123c30f95432a9212844e2858b0b0e272caa289c6aa93123caa1861d024a2732aa2c5fd0c020e042bc860309060fec24481cf0b9e1064aa255478b9e17b2aa2c06d023a197431080dd0fab3a543ea55438c3e18042fe861d0c42180c42a8b7710ae2dfc2c5858716fa2de41c084890af2120c0e783fb0b9e106406e553788ce119480e4c219846308452a518ba2de4474168918a9e6314c42da85891e611ab60df86acaa6b16d42f0553382163b1a3bdc2a50ef53a3e3108e8eaa5b0ce49534fa59f4a508aa94c25105dd549e2d68276aa4b16b42a8552389aa0d8c22a4dbd839636f2a88c06300ca01a482d550b80c603a413d897eaa0f09fc461550588e24cf2a81c2051df553fe938944ea9ef13848d952218c52137c91047b38c5e1ecc3344129820606b409454ef89a6060a4a8c4d712a103b602780eca9d701647d754e3988e0cb403e54df80be1152a6bc429257553262db859ca9730fec88c54918b56155aa43c4d708b551fe2c285bd0c5a1e6aa39c08f05364c6aa33c65d0341516e14482369183158414488c090030f944004571862a15c21a4c041064a0edc1a4944d81c201e2a25c29b04b550e626a845ca85f12ec385489fa13a424c84f83e503f60c8c44f5427a84e2ecc5e2942b8b0a2eea8f5d1eb0bcd509ea138bb10b122eb2a13c5870b162ee288cc2a10bad077e0ef86db0df94346868816b02be44629f6c03b01294e960838148a6ff133c7515355a686025203ac1ad02be01d293dc4cf26fd49c6a2682a6a483158433f522f88ce129290ec32707ba0dc28f1c03b016d47760e78156a38b4bb478942ab83fa0aaa8dbc159213146b62d6854ea33303d40e081f4a2f7073c8f15177841a0a5c96950f3a836014c06391eca1b7477483ac1c10341417e02881348ed30fc419981448b1f157c9aa86eb0ed2163a7e1cf0f06e2003e00780150f893e8ea7185c89f1b0f9c2874e6180ca019c16b4d878b5209c2673c10902a9313e14f8240984b07340ab4c1d8e86504a602c0e913b30aa403c49978c7612c4385497da4f619a24b4c96913be12744ec4341984a0d0462749698946128460e4957a396548c179942e92a346ec22a494d8aea0e623bdc52b0ef61e1ca258548928716dc6c3831d054a548a49ecf8d0b3524de1e38fc2877312441dc9545243124ce2498fa29237130c89b49158aca157c8cc490784fa4fb2476c7770e861534472c2cd088d1a16318868524812386175860505da023ca6885af245d236e12780a08ce706fc04680fd0ce519e6192804d0cf123460c88182919f018ca2d48bb807a04140738179238a02da45ac1bb08ca317a458c3e31c6922ae07c806b03a2280a451c08f052e0372405c3dd064e0dba403c3b71cc11fa628681b11f4d1f460888ec68f8702a401083ac8d6700f43594623836605222ecc1bb19cd144e06880c3235911d61ae85ad2601035623a88b10a26501c06a45698d2a02da06ac48f10b64dec3d791c701aa0344283806d0bb215a440581431176446a2ecc48f10b603540688507116a01c403784e70d1a465c8b685b3123615f4455456980de139c31193a48a2722c423a848f126e216c92387b90ee222ec28745118c5e1a149d2447588ea24dc289880b0a22241c4cb4511926e0354068850710b601b49bd87b90ee222ec82f85112255144e42d8499101511d606a80d10a0e216c45d851308ea24cc2ec85688c4724548b645d9914624f44a64569927a1f0a23ac8bb08ea144c435447590b6125c317921e85bb11d416e86410ad10b7642d82dd0bb2128c4a145d985ba035406886230a0a1762311c85b0932201a16ec47505ba15a22ecc623126618f48db897d095e1f422b4c85b11c2144c31d88e509ce233a16ec475004a006432085d909ba1fa42b488cf236e12bc16e813522f515a623a85d910b6137c468422f845e15a22ecc5d911da11d44a180c301a207d4320806f004a006416e9075125204d4467863d11b612bc48d916a8bb311d44a180c301a207d432080d500da01ac22f850705ba446c2ec9078928711d43f4491f87ca07ec44f48ed91ca11d623a891f10b623b4311921e88eb11d4476894310b52536037806d22ee0b448954943892e24f625187f0923f11d445d446b884211aa288c15f0a21246e2b29426922b01b4168911a921f) (q (ReplayFast.packedGroup 6 0x19e2489cea7037e070c0e28e791d263a8433184c31bf5241615b817b04920dec48980e1120a4a22489c61d0c420b8c822889502d2056c7f088f51dbd241639a82b7120a242e30e82e31d2124161da873506f60974414861d056e0ec448283b705c63f5a482c61d05c63f721e5c057026d0af602d861f0c420f2a124c2b1056e092407380e11e3e0af473e43cb865a0f2a1bdc2b706f51f6601e8c111d651cd615b826706f71874a44424980c618042fe82b1056e17742f5890504923c7c79b8f4b057a09740208e7d10523c9c143837b1e86102c1c683b10af23cfc93483b70e690dee2f58f4b050e39f479b848f0bd63d2c30f8621081610141d88bdb0cf23cfc0d483e1076e1f62124c9050bd618042fe82b1056e09242bd857900de0fac33c840b06f60e344858f5f20160af40b587a31d2d242e0d480630082242c12f82671ea63dc47b48287105605ac7b292e5016d242e30e890b040a3b8c02e83b105c622547ee8e9102ca201e020880692173da4740816b0f45092603182b1121601bc934823d0d9e00d40fc8f530bd63dc41438087081610141d886791eca06a42cc83e10491242e48285eb1216244c01380191dc5244e2f589051216097415b82b1057a20a40318605081610141d686790352207c4899011208e3a948178f9500820edc1f0937c9227187448990131d4e40cc1a483b7167a161c5b64913967a018c427855f071a3e3c7428f751f1605ac8f1828725c9242e30f86211ede3dc47a78f5f0abe2eb45bc840b067e2d9a482c5eb0c3e18042fe82b108160e1c2bc8247047a51047b88f611e9e23f61458800848f187c310801f048d20e61458cec8cf3187c15c85a9119a3a1c045929a82f7187415b82e3004a00ac33c88cd02f6042476f810b1e0e20e430f8ed31eb200c415c82b1056e2414797815f061623f2482c40703e919e641c861f1da63d6401f817b02123b7c012802b0062188415880d90cf2057c0998f2f2436065c7e98e9125a6038404a8f7d0d3e0b449b993d48cf303640bd81091dbe042c78381b30c3e3b4c7ac883900c60404019801d004a00ac0188621056223f40e8921b1fc604cc78380850cba187c31081a304be02947d08369075a07f47eb8fdd0cf205e626192d102f123f676f8fd325a63df40fd823a82f720e415b861d05c6225430f8ed31eb205ec454cfe1056e18741718fe71152056c0b28edf1e5e23d60e093529153187c4e2854507263f5a44ac61d05c63af20bdc839004a00ac32e86050c3a180c15c82b1056e101406e817b05c63af40b4899a90f321e421e4839803a0ae415b883890f3187443c8a2309262ea243cc61d0c42124424b8b7e90df2ddc5d9885f89262e1a42bcee920363b0ca9b843c909f213c2af85612049213e7cc855d1f0d20e68f6882e906b0f9c3d6482f8c3a0b8c728482b878e0eaa414c03500424a82412c01306dd207e17781c905d120764d5812515a120562118f63098d204e02f8109026920161c3854e8ff716a496747e38fc6124c24e89248fc7241424b890a888b108424984448fb716ac427422d8fb608b4045808d0ff6067c3f147fb845a00ac00d88048fc7207494e88148fb708b4045802b003602343ed8135033e204a3edc86f0fc616243ed87fb107200ac00d812f105220d4417947505a60d7440f882b26020e8432f8c13216e2092416c35d1f9e3c423fdc86f0fc6162c11688c910591f6e43787fb0fb6128442b47fb90de1f8c2c5802b003620e4097885f0ff6128c24d895d258e249a42fc85f099e197c06780c1109e107242fc48f1f35213e26a836307b120e611688c8900b232409747e3845a232441c422d845a1f8c4bd884f045a02440458895100a244c26a8962900b25ec427886f100a253c2508423024a11143a487b9248e25d2427c22d10de162c42f87e38b56032c06083590812445c1ec422d845a213a3ddc35d216d0b4e26784b91f3508b611681ed102508b64238879019603040fa81f112f621bc06780cd0116023c6fc94d90586183430b82f306261414964826f11fa3a5410c85d712ea23d408e857b045a0b3c31287010e0a1c1c3dd82d3248e1f8c25188a890f3032c06081f1014221e24bdc0cb018210540fa81f1253a21e494e80a092eb21bc4ca858b12e925e61d09481098d25be30c8df892c70d5c765495f8b5e47624a2c60d0c2e15e24a0c03b103121be437884f108e032c066808f011a53649e7860d0c9e0c44464881291fb022c04785ad04e523de8488545213923d62e888f7128223d42c288fc928302444a0899512c6261c8d8894e928316144ba895d12de1e5c4a048f792f6257c4bc8983128a1e5c47b47a58f4a4d0493343658b560d927cfc5ab0a9d30d62d48cf8959b53cc9874a3f8caa33c251cc5ad1f3d27f62d6836721d526c630f85ad262d269619f930e92031814016808f0036022c6fc92a110f11f561df92ff0a9913ee95f8756887b550c21e81671e92123c21e95431362128448084a302d2059c3ea811d0cb627f438980b901ea288c4d28acd2a9613ec0f780db14da4f4c13b4a238c422dd24fec43d02d2550c73549b1824a188430e8b7e934b18744d282e31fcd26960f691b90e2638fa21ec43d0c3a2732447c40b06d110f6310843d137913269e9888e887b27f4264843d0882550ca358a3e899312744fe95430992) (ReplayFast.packedGroup 6 0x7148458677213508de05e8027212615841f18237214a073c0e8908b0ae70b4484d4571a54a4b8405e8027212615cc2ac8233046e00442b8908b05a2426c0e181d1211e42943c784651d8515c606c81cf0ae242922b9d2e10162009c84981a90b96426c2b990a5039e07148458677a7e2423a2e5c1c3039a07240e8908f211640c4852878f07be117c3b490a08ae703642b8c3df21420ccc953421181d603a484780f5209508360d481cd039207448459031273a42920fcc2811a89074e0e081bf21161c8c8464027804e19dc8254027804e035c73a8e7303a6084424590a904823a242b9950483a7074c01381c1211e039c0e6909b01ae02dc34786ed25a645dc0fc85ca83a7035c01f8eb4804f19dc10690a92116412c108802703a5083e8ff86952819083606b92d3018a007c8f6820d004e422a106c205041a083c062908f037e070c17890990ae209bc57e45cb9e3a42520e9c0d725a6423c0e181bf041e08342e54027a096039c0af883521524cb41029091007e02dc34792e103a606a40e480272062052241ad04b042220d233bc0d725a6031433b45cb85e226da245d0a323ce05ac0e0908e8423429c245908f038208448f3448b82d6428c108c7930b66035c2e590930916422c96982411d12084423c94788f270f9462745cb8abe0a2c0d485cb2116070484780e71071172e145815f211e07140e190a521360b4411b86e7286a4faa245c15f211e071485283e7213204ec8f390a71356122c3c993270b96313e1c6909e8b9711a41ba448b8386426c14681c5214a198c1f380c501ae26ac2e585dd0bbe122c84b49ab81ae15641204835818a035c9699177040a42548488087050e26ac41a8677209526ae06b92d3003e03148f681d3a14e26ac0e990a92096039c06c80d71cea39cc9e09091007e313c96985590ae615d4927909f1dee3a82761c38d214526ae06b90970f5b412c84d827f01ce506ca7f909083a7412c073909b01ae074c84b85df1e261beca0d9361289e42420e9d04b01ce074c84681cb13561eb275ad41b21211eb685283e7278242443d68eb3a2ee021c84a447d84ba0afa0e9c9ab0352412c04281d3213e15741f2932883a7075409d817103a602144d580d9209639d4739932d006a081423e9091028a15dc3d6924f07c23a86a9690a09a8b177c1564abf870e42724d5c0d7050e425410692d28e2f01c411680dd20720a7414990952126425c0438201157e03a438b935a906b070c0e8908f106a4292013c20d212a0814848802d004e3a842ba8d451356427a750c45f006a3a5484f846908ce42948518c1383a2304a74bc5751d2b0fe40a24e9384f603fc84b4e91a2ee4252744d2d300620552675c29f07f21752393c32706e103d68f7801f214e0e5405c88f701ea45dc960823f299e27622c7c2d10e4e1bac396846727d103d684980f51d1242a42c790970dfe47b48488055071e227a2c7cceb213e429c2ef80b90716424447b858e9d13424c744909712c633ae853839721460e5484e83230ac209f407a91ed017200e484888f703f633aa744c29501ea265475a4abf845a15842af909f157e42a20f0c559052e42540438291212e0a7c854806504f249bc34987670daa07842e58e858bbe429a0f0c0db01ae198c85285070a16147428c908f214605840f047e58a124292006c1b900ca0b44005932b26b24dcc00882388017002c00687e48d07117c2ac8381213e01a43414e7f84f20a441499093213608041688e7d84724a649994e799a2607826a2cd4501f2412a6a2c1fd043215d484f90a70ab2037c064803f00f23bdc34890a10dba087c47b832d07820eb2555c30f1555344e0af81512115288e22f8469144533de06f80fd01f20e34847904b214605aca0640f780d603dc06e4cef835e09fc3494ce5810e0a149954c1387de4e9a5edc1cf02a52eb61b88ad18ac2429a511c153211527661378b0a935738eca654995862a42624c3c3f5075d260e043937892f74254807908c92ef25dc07580b9211d25de85385df051625d437d82ac92eb15941f2932726e60dc400a934c9157140c84e4717815a157c98486eb0e2e22ac2cc8969a41a42824b1c38f213d22ae2ef822d04fa35141f390a519de00141009095053222ac4ec904a873f177c1cf800d19dd0e7e13e839e9073157c41c895d8002003473f494f8372422c493c4812031249684591e7202908ae84c81a9124a423c115811102ae42340da909b06222f3c8df4925835627fc8464913820208aa485c56506460f941bb41df860e06bc0ef490584ce2a3a454c4a10946362a23fcce5093e33da23ec47d08fe493a44ad14920c6058c87f488f82c605a40b590c6868325a41a0482f933a04945484829885225e233ccd151a1e535c68942e3806a08446e3836884930c8c80f417b82f6092415b8397105d05ee0bd82b70cf2188482f861d05c622547f0841510f105360d68467029919e612482b7105d092630e82b705c6105433c824902f6188415b91af112a21e44544735859a3af233cc249007e0adc48580e1289a4d543484401a08e40842b28f9486f7119c21e406180c20da2124c73506f60974414861f0c420924030888e84931cd41bd825d10520924482867908023a7233cc5eb1d4e09743008ea51d12187c94985fd0562166448987951d3215e42ae8977080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x429205ac3db07ee0fe493790a5215202d499a439f9a8e4dcc0a78ccf264905e61418115211606e4032817924de1d9c0188ac521520bc42ac920d214e42842ef85990b910bc6018823e82f300c456290a907c225a208ac283020200cc088908d010a05e41e482f121520a5414f9097212608440338115073e427c24090a52632515c850439f82f20bc4854829f21260e7c14d909504020a0c5688232873f05e417890a9053e424c0338111211a0a5484b82110792036c042828300664dcc73e932a822b05e417890a9053e424c14d9095052a425c10882a12136036c088908d022a044c73a8e730ab215ac744909e85e305e41cf9097051e0a4484a90930ade1b8c178855926110bc62b786e302f20e7c84b829121260a3c84a820105e24d3484f42f182f20e7c84b829121260444149909b051e044c17880db0066051490990a5214e198c2af8d068adf05e41cf9097051e425414890930402036c1418033267609342cc8cf6873f045408980311cea39cc1cf90930dfa427c2b7823e8dfb0e7c84982110dfa412c088908d022604541418031118208fa37ec179018e393a209c2110aca4eac4bb9090873f0844141839f07ca427c1c3838f213a412c85385df05530aa4770439f879208441cf90a6879305e406d80c7022242341418025005602b405d81b7035606d4852908f213638ec07a829d2152412c84983c91002427a1e4c02704571c5c853417982f24284115949882f305e485483e100560094013822b01ba037c2eb909300ce0444846808502260a0c0808413213e0f2490986fd21490f260bc90a907c200ac01280270456037406f85d721260444846828302020f243f2441382f242a42eb90930aca104a0bcc22b02f2426c08a8113006639d473985db0ab215ac84f8cf7082700ac01280270456037406f85d721260444846828307ba3f0c0d5908f01ea19fc82543c980ce021437e422b879208ac84a8111211a104c84f83f707e20fe485290a12152130c2cc8b988827175c84983c9045642541ed80670222423404282830202104c85483fb07ea429485086fd836e4af2209c20107b604448468283269a159437589830e5a06dc39390a5064e0fcc85043c98bae0444399908d07d242841f690a509860fac854857d21260fac84f8565172d08ae11583db0bae424c0338111211a02141418e751ce625fc99592d1264e104c85486fd07e2427c2b2872706464274019803104aa0ec42d783c88e4f0f6c1b846fd82224234042828307b6175c849806712fe4b4420990a926564c9c08090a124ce42941fb909f0aca1c9a209c101175905e6088908d020205e437e92d108262eb61fd83f5175a4292209c1790e66044484682f30bae424c08a8113006239d473984130ab215ac84f8d451d1306d41418033130639f61ee8cf7a54e4282209c03302f21ccc088908d0bae424c03381130056009401380dd08260bcc08080310aee3a0c84a4bada4ce4282209c413214a0f7c3d4d3192141104e240909f08260f7485044138baa104c29a448189023a5237ec11302f21a54088908d036a021414185d72126019c399897f0056009401383db01ba1ea485286fd0dce0bcc0188b37212e0ab42ee85d50ab24c246a247a987c633dc84f4733804a00ac01380df271d05e6088908d036a0bcc0898101004a00ac018802721522eb406f80dd07d60fb41f4909f214a428426181790e661ea46a2c577212905e61f690a507d205e48504c4b9f0a0eaa5d6d0a9022242340da82f30bae424c0338113006215dc84a82011e3a0214141933b281e26ae1f283e112d2427a2bbc2eb04b515be2b785770c3523067398e750ada42a41f28559010a08ac9944839806208f2141c28304f2175e01892d28adb15b48e1428384f200940158031004e424c145827d050642a484b90951072095446685d69073424c141909504f200c412d828b21520fd485083f9213e0c9c1fd90a505064254144909b017a0404172908d24ce1b449938bac906b06ec0db81bd211642349c1909a8f1f0a2c23485651cf91c8e1f283e1213e428404887948cef0fe4013829501ee188e11690a68b970a842b9c02709170c3c185423b852a4e3a11bc0e702d602da11ac28718950836941932483a71e8484e414d82c2428a013c1d3209603d484785cb214608d436182372116258c0b08027212605341068572846f08dc84b81d32096122c85380272126073437f909b21220a240fd823b0465172e0e983972095122e37582358e5a429c0e9904b004e424c1cb838f072a428c84f909d0ac24fa42318467046a429211bd0a703a6412c07a908f004e424c0d4827d01d60e5c1c783952146427c84e856106463f0c11b83e30dd6429439681cf06e6119c845423b8ac2258a11ac1cf2115074e85380272126122c073908f038206fc0e1908b211a426c168823503a608ec8ff80050ae31a5403d4235804e424c2b8848b01ce423c0e0908b038a42940e1909b046a19dc84f423585a2158423488c1002a08d2245c571004e424c0d4848b213e15847e182892136172c107820c8b97070c0e6908f02be422a245d20d2142022401390930b9642942b8838d2146122ca06868f26c24b8492e909b039a0724845908d08ca40c431145718162172c85283e3213e15c4347940d0cef0e3424545cb804e424c0d481cf03a2) (ReplayFast.packedGroup 6 0x3740d680f92096057c03b845f08ce0bf203bc001213e0a0c03b4119804a00ac01380df1405002e018800b21264b5484d800b2126093484b8211022a422c0dd800109ba00548468119006208fc969938103c1002e08a908b00160b440e9909a8017046c84b8001213e052c854856502f2045484581bb08d20a0c080822b00164d620e9c11b212e000484f814b215215940bc8027091642620bcc001213e04548458101051e0a4c84a909b05a205e42ec414b8236425c08a908b0376000484f8469002a42341418101004e0a54399817726b2052c168908f21360c4c07d830302fe07ba0bbc03301121ea20a5c11b212e0a543998115211606ec000909f08d20a0c080817726b246dc16885cb213504fe2b2800e8237084408a908b0376000484f8469050602d6568800f9e1e003c1bb40158002427c08a908b00ca0a0c04281b3002a425c0e982110ab202d4a3090a4816b02d484d802b002a425c09f8025004e084417b80dd022a05c4019801d061a4a4408d40b5802a425c05a9093022a422c168814a802b005485480250056009c14a87331d360bde00a90a9022a422c0d980850002427c032828307b60fd41fd86af21424294396839083a700548548115211606cc0428001213e0194141909704220bdc357872d03a60fd41fd90a1214a0e46193846906dd074e01380152152425c09f802b004a074a17bd097027e005485480250056009c1ed81d3a67e03720a5c13f042202d4849814b022a422c012802b004e0f6c06e80f901fa412c3c4908e827f084400a90a90002427c01980db0542426c73e813e802b02d48498115211606cc000909f050615941f280150722425c10882f705a2074c84d4391802a036c000909f016a424c2b281152116009c1478293212a426c1008e7f05a21e3c22f8467214a0bf69d390a2802b000484f80b52126159408a908b020200940158027002a037c06e83ed07d242943d290a0802b000484f83e5016a424c2b28115211606cc042806505064ee435792830e5a0bdc17e909708264d348258015000a0ddc0a192d885fb045484580b521260bdc84c82d10ae6426a17bc001213e0f9408a908b03660a0c04280650d5e1cb49dc9283016a424c2b2823084734ee435792830e5a08c66fb82388457000484f811521160404012802b004e037c06e83ed07d2429477390a0816b00c405a822b04224f2484b422b816a08ac118829d027e426a118c0b5107108ae000909f00620f9461e90a88237046c21b888282970454845808503660a0c0328ed8827f04548458085036604041418065281e1b3472240f782be1eb205ac115000205c405a829f0bad02d692489450af2185408d4001871e412c000855901ee04548458283016a424c168909b2132052c05681ad036604fc847908d0622403c84a820104664a94347940c8297045484580f7016a424c84c82d12136052c00085590506009c0e9822b0916425a115c38f2096052c0008559050608444ae8cec83a70a4c14c9097212a08444c140b580621c3c8bb92d3212e425414e8211016a426a0a5c14b071e412a0a5c3db01ee04548458025005600c4013814b23ce057c3c9908f21522b1484982d121360a84989414b829602c4a06414b87b6040405d811521161a3c970814908be03dc013838d2146429c23290a5022e425c0a584170a0d052e34b92ed0d1e4a9405883db0002052c849857503f242a20a5c0010ab203dc08a908b004a009c1689309213640e484a4117822a422c012802b004e045a000c1152116040401983eb028a117c1c6838f2096479c00080bb0162052494a81d2800300cc1f5838f20960e1c84e8041071a04548f3814508be422c0808001214a06ec0a491ff0ae100061f580f7022a422c012802b004e000484b81179c7a03fc84d902b05a2424a000c3eb071e412c8538115211600940158027042200040d681b9211e426c07e8e3b0e2e42a2000c03307d6051422f811521160a0c0808117029200040bb411781ee0454845815f2132423c178909305a22b2484d40f787d6045408b91ff0d2a0e3c825814b212603dc84b822b23ce0e24770909c84570844a0641d3871a0e1c0e940f78062009c07b829105ed052e1c7904b022e47fc34a86c125060a0c0a6814b212e02c407b414b8506052a0e9d1e703a5052e0a58078829b3b740a5c0050461045e08a908b0066009c73a8e7305fa426c0a680bb037606b40d990a5211e423407a81170232412c0a581450ad603f411590a882970454845810108be11cc8f3814a829b0454845810102990bf608a908b020206e40a6c147029a412c1c691e6829b03d41c8814d211d03de08a908b020203dc14a829105260a3c8549093213642541c690a70abe4c94941838f0d82412c8f38ec082f34a6499240f7822a422c1418101004a00ac01380dd01ee037c07d904b211e057c0d681471a9e00068ff80010ad102d605a909702f2093484942f78e46410c854424d8522175a0bcc115211606e4043806505060b440bc83db07ee0fe44bf90a5215250d499a4179822a422c1688201016a425c0dc808700ca0a0c0808033004a00ac013839f0de21c44995824d05fa171485482950cee037482580fb211e057c94b40b5822a422c0dc808700ca0a0c0808033241a42840bc909305a202d41cf871126560bdc1ef908f23ca)) (q (ReplayFast.packedGroup 6 0x158484a93090dd64a94396868f06e6001c76e40038162046c849827d01ea412c108908b213200a42ac813f2152429c116867f07c64294005851d0296000c84d85131c75000e168945b0dce4a948ff868f2646000c76e414b88be062209fc0f5209602c408d909304fa08444004029a11602c408d909304fa03d4825821100c600a4854856507ca04fc43187c50f821a4c00281432ab100a684580b10236424c13e80f52096084401390a70ac2218c48387bd0f6a4284852800b0052425498492a50d1e503477091e707264272014d47327ce00a42058534828f2b4433f411b823602c414f90a91d0a09e414b9095053a426c06d8211028e352c043821101ea412c03180270d2633bc0de908f214a14742824147853e26ac854411b80de009c54a90a1028e046c84f414780de009c1f58146823701bc013811b214a0fb40a3c62301b9046e03790a7016203d48258027045a03741f790a90aba0a0441a87bc8163425c05890a6822f0a3c23e40f7864e247a058c0f520960004013822d0162156407b9093022e49a40bc9091007e0fac84f855d215201e41fa83fb0d1e428485292bf1446202a07bc0b1045a009c2af85612152427c14a8ab28163426405880f701a615ca07bc0f5209601bc849806d01ee422c000802721360a2408081b90b02344c84c908f062a4d4a058c11b215208b407a904b004e051c0589092828f052c11680f520960004013902b06fe427c9e09091028e05da0a5c22d004e052c8498117052249a4848817902ee053a0bcc0f52096000407380f705f6423a0bbc0f5209600fc1ed8001004e3bdc03c90a10d1e0fcc95f90a514460dd20a5c11b215208b407a904b004e02c6145814b1d0e037484a80b126124a943478177213e0f9433f417781ea412ca068079008202f484e838923cd052e145822d01ea412c01380db07b6052c33f814f8f2a427a0a5c0f520960004013814782a203da08dc22d028d03d607c811b0ab20e3c84f80f52152429c116806b0002009c1f7839501ba427414f829b05420c8c849909521360e5c98490a30dd6163c396908b1c1a0dca08dc0f9071e427c853811b2126158407a90a9045a01ac000802707de0e5406e909d05360a8484a909b072e4c2485186eb0b1e1cb48458e0d27d1051e013800c80ab01548f6411b81ea42a461e801f24e90466029941081eb429c07a855d12c503d61c7839501ea046444f909082330e3c84f83e5072a427419183710e564a0c07a909301f201ac0138977212e0464984909482333a1c147825d080a0afa07ac0f50d9e4ffc9fa826f161903d61c7909f07ca429c1ca909d06460dc499380690b6608b407a908f00d60004013857d0232014c10280370a7a4f2c84593c122ee496c0d69097212a426c1088ce4823316cc1c7857d072a533c8bb90a7072a23dc848838f213e0f9484e832306e21c9499d80f9045a009c84a89d903fa40ac1f482352141045e01380ff205504561088001004e4d84a06815123cd040684581b9124903de07b908b045a084484b802700e602c43ca909f01ce423c06f81011cca07d49a990a5090a11a43f891cc8203084484b80e7132a423a07bc0e7211e084484b802723ce26549a940b1a09602c405ec001004e0542058c0e7211e084484b80272116426418a80b126a6479a058c211212e0a44849829321360b4414a90a90abe0a3c84a9309254a1a3c37391ff015a051c001807a80ef06c492f400fa14e08b403880271895003607f823a8017423c825815f0016003484b85eb2132003c555909a801f01c484f83dd214202c405e806f2126034c06183db1cea39cc1688d0921220afc13493370a2e0f0c20e400b8c46009c0058295166d00360af80b101760004013806f21261e2484d940d0d2a1b6c73c850b27c5002e847904b212e0034849800f0015005636c9361046d002e825800b01ed003e847904b00164f8c01391cc801b002c0af80b1017602f400080270f12426c9f1850b1e4239e46f986db0ab25012005c29f0542424c3c4909a800300cc000909f00160f6c73e400b802a423408a908b05060404012802b004e002c852811b001a003c854817707f6037407e84ef01f2423c84b904b02be4e8a007c001213e01dc8498565001642940068119023604548458283004a00ac00781ad1dd6423a006c11b00ee424c000909f022a422c1418117029642a42b2800d21360a6484a93090dd61cb4931890b1156428208bc0db023601dc849800b214a000484f8115211604040568211212e045c14a828f029e42a484a86c10aca08320a5c11b00ee424c08a908b05060404150829b213642540dc82d12725046e00590a50002427c08a908b004e117c23390a30236046406d93a68237000484f81152116119c851845f00164294012802b023606b48478eeb01b63fb208dc11b00ee424c0a5909b0002427c56880772126005484681152116019414189830f8a42540fd82e52122094c93590968297000484f8115211601dc84982d1029642a40bb8ad1022a422c141806526564dcc993807721260004118909e829701dc8498001213e045484580650506159411c811b80164294019808923fa428203bc07705e20a5c84a808705060a4484b8211022a422c14e909b03721a0c0f040778016429408c8001213e045484580250056009c77583ed211e) (q (ReplayFast.packedGroup 6 0x11446084c07896e12fc06a44278a52109a5d6c05f1e592cde30b860d0c2618642bf915112892b5e2d5836309aa4e2a22ec4d708b92b46304860b097a3dda564c08d28512afe6138d1e9567020c04490ae95570e84a7248018c522002529c4b9149b133c22e4a3da376116a08dc14f023528ae7028e211c3a386c9588dec944f16d45e14a2588820f22511c44100960d2a50cc493093a2e12501c5310b6a25e24ecc6271e6126be02c8228935735dc7098dd7092236a2107c163041e05224b0c08f12c1265623286fc930703a4154497fa9f2381a4bdc587150125de7158e310b0a38824b4cdad093e385a2b7d2010df915ae2b7856a92c738d4020955691ef16b447b914725ed257619f94b3046115ee30686170af5253e05285af233d24dea9186151f21249624e923c923f149c3d3490b82c2413a47bc54f1ea2088c2ab48d1a28e52c245dc8bb0db1230607482aa9177351c37e48b5836a06cc89048b1885e04e2455cad7135d228e2508f92913f47b41cc48959c26127c6d4428585120a148ae48838b7e1a3241cc2dd210120d61c9838726c52006315862519411fc6446863719911f9661d8dfe8e1f06ac387458181fa16021fcc1ab07f1005602080148f8318bca6247bd810e542a3dac6551905138e2a084e2874b0f741d245f7899e17da2bac57519d51eb607091e28f530adc6c347a5807651323cac3e9126d1e4e1fa935c8f1f057445a478988c622c2037c06f11451cae017872a8e4f190439347678b52316a141c19705050a2e0c5828a86670ccca2a466b8c5e19aa3a8c0e91ded1cce0ae8c528e57006c91347278c4a301a391c0ef1df91c5e07793ac8e230174922470f81c6077237ec1b327491bc60e490388dd70a7412046e7867e12747d246c989ce4daa360c5a91d1d1ace33f80a08d074c54305864c8cff16bca6842118286084211ec23d24d214ec2a846778b520adc23e8c5a8ccb18e4a32936526da0a7ca0d46238ea233422fbc4bb08ad17667fb8f888baf16bc74745cba3f219122e4c3810c7a10bc24145c589a64a2a2c7c5af262d16061f780068ae714d409c457198861b3c174456f8ade389c2df8e2c8adf16dc2de8e228ad738ac71885b51c5d15a68a7911f02be41f22a9c415098115261ac91788a7b135422a4535a3c21492289c48902122f52277c241053a0ba2245d1432216057c83440bf874202fc2cd4481892e4dea23ec227045216a4a0c4473835a077221bd3e307f6105488c441382ce335a1fcc16511750fde1ac94908233097408c43c987c61434231836f09f612921cfc54500f645d41a54015802a1fa21c8c1050d650dde1ef904886e7068c02b81a0861b017402c81a486073bb440542fd80c609f496c42f7821e5232178c2a30bb60ba214dc54f0a72467a14bc10b03050a2e08581bf03050a0e077825380ae02a2126cc3b1c2d08ee31794c50cca3fd43e68159235508e63bb87030bee1522118c33f0a8d08ae29b8552842319240b686c90f7108361c0936483f316bc13b41ef87020786259848483a700cc010812e829f4f1c0a784a1094635ca0bcca4d145505de04883f32421053e9e38dc5278e127c6bc414d89be37620a5cdb309ce377a0a3cde3286637f208dc11b14a628c42488a3c827f4ae409f90c902d2416209fc16302ba414a08dc11b1816289a08dc49d1449045650c8a1b093a2882080d1332112056c87d40fb856e0c6207ad083210e198c83f40bda1a2225205ac357287102c62d68554805318243058f76804f124ca55400f83c6063c0ab924880171954747400785424852001c10b11a100060039093000600047498e90800f42640018289213609f484b830f05b1000e00080fd0006000400390a10016427c063800e800f02f484580f507c20f7c003400b817a422c00080f507ca0f8c07e8007a152002c8524003817a422c00080f52096000c00080df000e425c938800101be03d4a06904a800f001c84c830f004e021c042897a804f02f4845800101f6423c0d680df01ea412c0319448800f009c0039096804f000406f80f52096018c05e908b213606e4014932b26e61a4c347802721260b440a6402781ea412c013803f2122081400080c725a5009e05e908b213606e407a904b00c6000406f80290d261a3c0134029817a422c84d8eb321260b44421402781ea412c00080df00f1000e0af8002800f03fc000400381fa423a000c0070002427c03880b10236424c13e80f520960844031802707d600a4853822d01ba0a6c84a8087016a4cac9b08002816b00a4000909f00e20fac01390a7045a0374150909b037a06d4852894f211900a68548001213e02c407a904b04220e3408a90a70df607e2003c001213e01c4058811b212609f407a904b0422009c1ed80bd000e04048f3909b2072425401490a9070e427402080b70d1e429c952855f261100a601490a50162046c849827d042203d482580bd000e040484d8001213e01c43118e3a805302c408d909304fa084407a904b017a001c080909b0002427c038802707ce0f7c85490a105422a52003c001189d000e7708abe8003000401380070176000a003c0f5209602c4108811b212609f40a3400380063834001806d00520f7400390a0805302c408d909304fa084405a4007804e2a54058811b212609f407a904b0422200485490a70536) (ReplayFast.packedGroup 6 0x181459b4f4f8c7a36f440f82510fae12340e689ff05d525164a2857d22ee207a29fd4790afa14fc8bb89ae9d0b121c1c4848c8cf319e468c443fa97610fa6dfc5a5045a135c3fe835d06ce18547428c3c8297052c2708dbe9e9b108c95d4f4b8756140c1cc4caf8942271a649ccaf093a324a798c60f09ea0e548bc4f2da0122e82793c4d71e4318f41c084af085e144c9154f1f882a38b2718ccb5093a326a716ca6d17ab028457e489f8bd6531c2bc42e3870218f47168bd50c2a1f5c2bf801f05c6227a674ce3119d1083631e820c8e230d8c3884f1d90d60c72787c5af1d513c2616f8f888ae713f42b94f07a366475c5a74eed9bde137c6e74eeb951e46e2774c2cd24953b8e2f693c11dc53b9e16f8e789dc70e1c2be4ed9a80e39e2765c1250942191c76087b10a8a1d0c8874e9b83da02826c7c10917b5333e08592a895af0d4c7cf4a5180b201740d3471189ae16ac56b949102561c42517ca511b1e128c5174a69882e25524f0d3f91382333c5c1444993c2153c19e8e9b14d204942244a69937e24cc5344ec38e863f52760c6470f621d0c381946d059d112632387b10e86153c19e84489d6b2de42c48b7c9d673f6c81f86669d433a6c5b8849b13793a6e24984a1137d3a267448b5691a316b44684e9381ae031415f4e91938e16244e54e898b122d4a743c0c701b6107273ed265246a10721b3c01d06ce39f4388c3550c3e08b42a786150c1e18243884e858256521a6aec49d0926357273fc17f11ed364e0508be08f931f245ba84a313791f2624e87c89af7364c24b8d7a9cfb08b42ab855106ce30f26b2c6171aca154273cd127045a3836a1b858101f5220e6a08d3b141a349469e849b11051dee32a877a9aeb3834aa48d749ceb0d344344e739676161c59e4e659ce64024732921e9ce72e8490f849d16ed2e5e5cb8e658b0e402424e8b7892f725ec54c4e4f9c9e2ed25cbc5872012393c9438b9692ff25fc6ee4e4f8b0e2ef20bcc1790b0e391645489c49c7b0eac03e4e3b845a0aecaa380dc9c63126c4fd46e18c42186c32c845680ff01fc370468d9002105450c868d243e2eaa715c4051c55286650c8e30887f10fc6c54e3196e2125c5ba4e2d803a13e444f4d379a6e53dc6964e2b883203724d7c271135e09ca6b8c17b1ae1389ea6f84569c47197c2f647118e22116a710c1d101b938764e58b9b291618945e34e0d8936124c5144df789c237aa67bc4e7247e4ad24f1c4d7245500660958018886b10d44f14cd18c4a33dc1798cd1275137664358c0086a313641a8412982b204a22b9c42f099e15ca6d9c33d116312b44584573a58e12b42b94d8785be17626bbc0a509b2068a288c1430a2135ce0a184ed0d0903462db80d08bb307b495585d90b8933de67b93769a9f10a473b4d4b8d8202826a3c7750f0a30ca6a2d44b04e5347e0e0815680d701ac0d24d1385be4ce2684c9ff21b528f60e495208033006451e496180322582564c01915911c4600c871091ef006447b48d1803223422c0c0190b011bc600c86f08bb300642ec4177803205da17bc01905ed278e00c89e29a0f00649164a9580322a52006c0190019001e00c8006899300642644c3d80323d4261bc01928a1254600c8950980f0064a394c01803254c2494c01927a5233600c931a8ce70064339487380323e5a435c019180121a600c8c36868700641a1486780323e12430c0192521217600c951c86cb00641b2485b80324bda42cc0192619215600c903890970064466484180323c2241fc0191e9920e600c8eea9043006471d480f803238f215dc0190575037600c80dc8fff00648e64037803200da3f9c01923751f5e00c91c08ef74dd427145a78b1e221a2a3c5290c661ffa1a8c019014a3fec6068673034908c62fa823085bb16bc67c4211867e1b9c2f785f125be151a06ad4dd284501b6250806c81a716bc052827481a31a1c3bd85e281870e847df406da9ba51a2035d065034d00a61a8853c804b0a0c0cb812f0266043c386402383fa02549f08f1c8033030c01184b50fae006442a806b10b1006601180d110961c2c31c860b0186009400c93d9025e171426e841500522184439886928fe2172035c0d11096030c036806b004a006421d8495026a31540f6882126d2432a068cc070045030e011923701a901c619183468047008c06a802300e2009400c85a70269008e038811d0fae21ac42582dd10aa030c0ea81ed01a22174420841510d2008c2c5885909360842061c2dd10aa133c425886b107220fc06980c3082a21a415f8a3910ba219c2c5894310e50b760388025003210ec09a40718fae212c03882df125207b4407407185be216c43580d510721f5c2518c3d095e2154038806d12520754420862b23be1fcc3d884dd0e860b7261ec84b00da01ac09f831518a920e6425806d00d6009400c82df10d61f5c61e813f017a04bc09a81ed107130f63eb884b004a00642478c3d026a203c42a8929267204940ea8f5510b533de26e85c499db125c91042dd85ba107ca6d42dd85ba123233bc0a90ced33ae0a1911c99a30a948f540d1804a006409782d28047034c06880230a3a4c82667c4952431320e2df8c2e98b702ac0cf4c538b5a3a3a483c3dd120d20e641c80d483f302940fc4c4f8b5a303a056c0ad016d312e94a86fc987b12bc25c80d49817)))) (q (q (ReplayFast.packedGroup 6 0x2d2c216842b06da19ea56bcc39190d2b3668783a11a292b2608e924a9427284ca458d30957f014c31586430f621d0c5068125247a34b2559c1d924d52866614852b159a086419e80d293c3055c80c8ce720e91a260ab901919ce03140e08c5a8b831a2468b45678a623dca1b6c5310b820db42b3422f8a62170c11749af8fe609449ab498389ae26c2403c0e1100d1fc60158f628423127410845a789b2169a314c6290fe1251607093ec86cb20b41b247b58cb21ed2416c53915ad208e0428ab290032004997444f8332113c0994801803a061c32c8655009e014403547dd80d24ba2007c199001d19ae32a8c368c8f018c813439f807e0e7a17ec0e905f908f6148823c8adb0104181429b8b560a6a1c8c169072114ce0758cee83bf03ac0ef4459a9b23002224cce71a11034e0698bd31819028e01080a300be467a1b3c05f06d10d5641f81a084570e0c2c1409d813a4f0a106c42d0a6504fe26091a480a7014c3ee820d228e16b409f845906aa0d9c595862b1d6a08ac4e543678b122c9c3158b791d2208ae09284a11d82208c1154355845a0d7426b835506ce006401b422b88922cac75a822b139511262c48b271d222de4115c62b0942492a09fc7dd041a16b409f864108ea0b8c9808459067a08ac50c856d163a11248de420d827e1f74029864108b22bf410680a10457241c16f822a8adb27843a487b90ad911263d887af0e861d344f089bd16ea2dcc7928b70841b2c442c48b0c827f1f74029813f15fe16b4744882d260214dc171833d041a112468d420d90021f7410686470f621ebc3a1874d13c22c744de8b71170219ac5b9413f80a63a243ee889f00a651d47439311027d227e6c98a6c8fbb014c3ee889f128a1164320890716fa0b7c4e585d90d1212cc5c6494580a62d5c44fc7dd00a619042c58459175e2d4444f8b87120e2ddc34489c4920f12e46c3489f8c82509c2c584b31e4e10242e28b77172a2ed45b284dd08460e84a8b47dd80a6227c59587dd113f014c320942700a6116444f89cb174e128c8ef87af0e9a241c5c68f251305241e8ef87b10e8618ac7938b7d1d9608546f5489f88b2162c5d089c5113e477c3d7874d120e2e1c7928b94920f162c4e291df0f5e471c3d8878b0e862cec31583810c7a3c9c4838944930718ac0a3921e92e348f47d48715251925166bf8def1bd2536c2cb85b71fb6107c2fa84dd0b3a0bcc2468245126727fc17649078b1608549438d9a8fbb162c59241218fba048244fcba10f93128c4e246e38b6e1f02299c707028648e416b81fb051208cc37186710a6610ac340420d8b12014c750820d195e3ad2346ce1f0b0e38a233cc9851e6a25c2115c4d328ea07b499c867926da08ac8018ed70346042c09a46799bca294433bc2671ffd173e0aa8ce708664f622e4c157184a070418d457b895e17222b6d37b237a2c7a1a5c3a12251005e00b87210695116622c8a6c841b1094106853f853e4c4222cc53f0ada16b441684590b1215ec1718a808af729dc53c8a89150251bc499456d8a7e15eca3a856c8af7014c29f8e87262204fc2b6c4590b122a0229fc4590b1629fa22cc05315090eb6257842f0c7a0e042e4848922f60e8e2678f2085c70e048a385370746083209fd1470a6e16b496988050af9014e09f80531ea636fc20a8e73058f19546a5423f895e1162102c35d10f904fe2058f1f00a61904102813f09ae08fca6682df00fa39e4182423f8b523a8a09fc2050832102c0298f1f0b52502411f82b7286e04fc00f8676847f2cbc102c41500a63c7c32a8ed91a9629ca029c40b00a503dea4b897e80a73c7c3208ee71e3e08b402988f7006610141d6864105b6081407b8f1f045a23dc20284191e3e08b42ed8f63165d03de1168f1f080a014c47b82c700660eb432082db082a08148a3823f0f9203dc59782c91ee903de43e8387072646548ce91a722d603dc8ac42059e62451c30f84150b52156429b94f110fe20141ca8393166e1f5c30d863d040a17ac2b68a19232a467483b9183120e45aa102c5a91dc5014e78f86411dce10540298f2d197a393c73284e104090b1e78f85a90bd908165cb8b9480a7101420a8f1f1ea608b4029884b0bd60b1c50c8205278215ec7ba8b2e858f18f41c0889e840b533478f864105b61054597894502fa0b1c1c6838709fe46748ac913f2322468c26185451729014e20c8405045a3c7c7a982050b9e03742d982e300a62cba09fd44b135d014e32082db082a16a40be82c7242e1a344d7822904c6014c02e819f0382154c09f8c2085c7106420a853f091e0b8c50c453f9e3e3d4c1028b2f299a1064202822d0b9e03742d98f1f082a190416d8f5302fa0b1c400868d0c8e1ebc33c91c722ae44d478384c3173d0b1e1c08f4e840b10542d4820514320e0429f42058bba16a420a864105b62afc5978f771c46101420c84150b5217741168ac908fa08a41318035058e08141b4881f282a03748c19077232209e44c14ac9803e0c3452889af11b62b2255fc27122ee50542be8381070e0e3c50c8f548cf3200469b86470a8a1ec43af8ee9157e19e269bc8010c8e1ebc8e38d371a8127766bd849d13b93dde1c790f30af93dd6425825d103d3d8e019801d18022174127818101b93d568d39183232241dc14089829ea73c7c32082df1cf229ca7a7cf4f1ea3) (q (ReplayFast.packedGroup 6 0x2bbc3304b2f987e255c6224ad595aa2a6a579c641120d2bbe307952495cb1ea4a1b8ad787de0a8a56ac5a50c3e2f743078dc6954f0e845b94a9b9536006420c887d1dfa1d9c5364a9b96322a9c56b8b1915aa2c6457982c500a62a6c2d68ae508464dc49b68aee9633014c00c8a831512255e32085b705be255a56cc5ad26d92b5e1ae936714d92b360e88508952326742508a909587072c06e4ac18c7a19aa502c49d14092afe19f8c2c8f0703143c149db93b63c1255eca15139a2e3c24c8ba8957735a46f683a11c350c36186953e94e745dc8864753a7fe0c7233bc6370ea5016602c867693ef128c4fb43a396162c0458183a3160929ae5b88b7b16ba535c5b946e796662ce43738b3093f712844fd4a219ace356c24f8a2093f327e46744a6796822cfca9a8b3c942f30940ab81c11e8d083610684a3142d293e15787fe9427284c6b34a199b9a36623a9c7531e4927e6251849713f1285e24d8ad893bf277c64f86331975277e31a86371ba1276e4ed89df093630aa50aca150946125c4df4a15970a126c4e14a138922357a508cdc10936293a507cd91067e359a4a7c4d9129d0de603583791f8d28363a383a125f525de6cc849f1c090df61be841c86f3016c4bb41e186f20782505ca5f1bde49346cd4a0785d2207c185497780d602ac062925092cf036ca4d4935926a367c6ce49359b5636846d349199b5216dc6d645898b1225da346c58514cd162634685890b1638620a5d3fb1bdd051e0a581468fc71f8c48c8967092224d24fac4ff13e905d62b58174940b128452a49f5849a468a4b4c96914d5225644a8a6692ff365c91e8dea8fcb41ec8a6815f2239052e3f2814b0b0a525c776414b829637d426f8dd28fcb1f942c2897e8fcb052c705424d987609343f284df1bb50e0e1c18f5093ab06ac0d685cd24da19ba21ace41086a00da4d0c9a11391269e7118581863e160418c49a38b6e2dba441c883224d26864e189bb139627043cb89ce92bb130c6d748eda2d6058c88548d991b2157c2b0919a91b3459c2ae9170913f454c842815f22590ace159830f04aa0ba2441d29d1c1921368c4911b05a245b2424c0c701ae07c23c0c0e904fa0a9c37d936126e64fda0a6c3ed0a49051e0a681468cf72db41d08b9c8c872c740a18b70828f370c70a84ed028d0536a19814d028d170606d934e8927466c8b88561235111262c2852912b911166e7849b14bd10b612787fe846308c4476442b8bc2145428785e71f1a0a040d892b68747124c06a436d811e022c13a42979aae125c6a9422f8a562b7a069c2ef103e0a5a00cc0d31422034c00c84a11a3208bc00c84a301a634e41d184cf1162350c3dd833d260a34f2117c0190936349c069c22f01a627b2117c0d30032128463b80190946126c069822f18f231f426787ba845f0064251849b01a6014c63c8c7d18fe22c471c83a3067a31d456b80c318f5086e19e811d08b9034e11780190942086c0698bf48437086c117c0d313a9086e10d80190946126c069822f099e1eec5fb422f845e135c560421b8032128c24d80d300a62fec31586450f621ddc5fb88b1067a4c3c5fe420d934e125c4d140d3841a034c4d0420d81a600642508abb041a006424d80d30436133c3dd8abc8437083400c849b01a6014c3158abd04362b0a106c01909462b04069c20d13ea0834162862b0032014c32080d3140a28545048a1708464ef49b887b1141e1e9c29582e31419034e32a820d058a18ac00c805306da314c0698a0c86db135c5058497140e1eec7bd94f51419083600c84a1041a333400c849b09ae0db43dd8b4a86db0834162862b00a60db40698cd486db083400c84a319a508be3dd8d22841b00642508b490032128c24d862b00a6135c5a78b4b058a1eec106421b9b66481a106c64501a63494458821b1a81034e32287b10a56481c3d3833d041900665aa8b1914e60db400c80d30c56284c68d40d38032034c117836d80a618ac32187b70d0e52145ad422f980616b40058cd8841b107c78841d784ea525413b40d394e60064029862b0c861ec43bb8aff0f6e1a1c3c587af13722d5c4268b51258a286410e81d72a6a083200cca7301a6169430f864105c2014c00c8e7117c2187c7f49374827f04b40958c3c8033227c32080d329420064117805305c20db421584d900a6034c32082e111ee00cc1d891a1159a18ac09f442b80320b8447b8305234a130417193f523160424684401989ae081447b835d228e088c00c436da34a0cee1c9887c845f034c4c1862b169204fe4dc948b1699034e539805315fe04fc0698abf1a2e034c31586431a8233547bd821b91b21ebc8e387b10f163c9c1a6835f1a76218419d40d38c56190c3d8877715fe1e2c29592c5261e086419e80d303af4c3c19e862b1ef62d2406a8b46827f16a4315813f03ae283410d800b19a9075e2d480530c861ec43a18777258a4c3c19e81d7059a2d242228b4a83af4dfc3088f10827f26e4029864105c2075c09f421b8b8234920ebc64105c2014c26b844903ae15646758d250c56190c3d787b10f161ddc79a92c5261e0134106c52b0e0e18ac1628f5d1cc208345a541d796a6014c31586430f721dc45a785150c56014c0ec81d7043634946a084e71105086e3d88777258a4c3c026878b1e6a1edc3c0822f0a621ebc7b9821b1092) (ReplayFast.packedGroup 6 0x2b8c0938ad31c722b7479289ac824f189424e8423251a2494a29897127f21a040828127064a1b44297867490534ef43d88a6d156e195411885af09a24c5c7878ad3135a4f6c0998c1d09423b242598adc8fab4ef43db8687290a2fb23bfd1d522b618ac25189f28e07128c28a45cb8b96322a118c05304622a843158629043247542958aca8463014c118862904322aa431591d50a562bda118c6250c52086402993bd23aa1ec429587770e062a942a6948f04620cf408e8ad3047e294c5718add19da2baa3bec4ed1051111e19f84468c53009c00c443188be18a2014c43100511936568864c8e6b13fc20494cd00fa100c56646e7893233da1aac4d306a9009602b80248d9318bc36445f3a61e44c471245bb8346069c0858d288b7307a44ec44078a5625e206ad39b1c1101b61628b16804f014c0368027080e03541d1cb45058e21d44388bab17862f1c1d184a3139d0e8e32493ef0f6e1ee434387710856178428785150b7616e40d88ab281ab009c03689a101a908468ad91d50c5638c207dce110422369a06ac06d004e02c47038d9b093a19243d887430162297c10a8dee804f101c579806d168a101c95580fb00da0e8c5b78b81178626943be8749004e03545c8848f0b8a13f44594443867e08c42a687b10efe191438285f3059e1f5408e80932371101e0368a8881f701b407d8af300da02c4680806d01620e8c07d86e70886101c65c826b0c5646e408e8a0a8887110c373c6411a2503ee0588aec80db1b9c07d806d0162210439a857ba77a1edc34386250af6481c19e948513962e9c2518f7b120e2e322bdd3bd0f721dc43db8687177e2e942f085bd12f6143c94384dd1b6a15ec6f8497b9422128c7938a608e6b4ef43db868712f652143128e0314b61cd4251921e92f7380452c84a3250e37a2420c0fb0dce25ec420897fa77a1edc34387b1046225fc9de87b104622dea4bfd48516f925ee31280b112f628746ac948b1ac525ee9de87b70d0e1ec43a1897b12fe5214701953b1bd525fe700899f14b125ee6cb94851b291cd66fb8e028dcf01b4579806d03da03ec9de87b10dce1cd411888408e6b2dec4a18b7c8dcf1b9c03681ed01f602c467f894319f91b9e07d88410c8201b468982a50dce03ec9de87b70d0e1ec411885e716f91b9e05880fb074601b49de87b70d0e1ec43a186411a260a94221840705be09ac2ec91b9091e04742f3897e88871904533440789a64c5c13a860505de0ba40c8830f0e6a3d6207dc06d074616a415b80fb0d82533403e82f3295e472a07dc40701f601b41d184430c4a1b9a203c0fb07461ea4122806d08864ef43d886250c820b1c203897b16c24a1c251811492f74ef43d8878b046225ec5538f1a92f7360c4bd8a2c880f2dd41188a1b2916358207dc0fb01622cea07dc06d074616a422187a9056e02c41638e4501f64a1c6b193bd250e35fc3d8878b0e86101c4cf824529b617d47e885ec933f37a410a8d94880f290c52c953b145103ee3128d8b1bba522c525406d880e01b41d186410f521d9c16f912701f6480c077885880db01b42034841a77a1edc3438b6b290a2da2203d3bd0f6e1a1c5429485150508c63bb823080db0e8c3d48767080e2cc442083a30f521d9c2038ed10b5201b49bf94cd167e1aac1d08a7a80db2abc036899e90830e8c3d48767080e02c455a44078c82093c16f912703ce101c4204a3b8c56326a459c8b3149e0bfc9d44a119422125c2518a3a95232e945b4821116f5299e26981ed04be068c78a8f0893b30b7c18f444383da190462840d5867e110c06a497b89464a1a483c4e7243d0e8e029897b120e0e8c58a8a6d16123c9c5828b07092e4a1a4d0cb81175608445b7497b816225ea483c0b1120e25ee58a93bd0f622c2c3bb8b01160608c619f8230874738b41d189078c82241c53643a3874638b2457c2df06310e8e32082df07463e2499c82932556105445743a3816225ec0588cbd1522268425983a29347090414e8318934304cc32082df105e43a24abc2a1063924d615d8f1c827f185409f948691674aac3ff48af9d261ffa456d4cd239121fe26b801d025a01aa439c07d061e13d242dc61f1f66154229ccc6300f902c654d8053016214e41028ad5130631bc638938718e5172e6448943191d14e6058853915aa16b44ab80530b96216c718936d277a324c3db85bd2a29216e05889570a72172c02986490f621edc3dc87430d0e1dc442d9485196a326c45b88b3195a0854215485b915a32544578cc3195232c4a45842a8b97325c65f8c8b1966331ca9d8caa8a73006443f8ad486c30d841a7887281632b5405885cb040a16b429c8b408b9702c400c8ad512ae16b4572853980a618ac32287b70d0e17749b68a6681632a6c56a85ad0caa3a3c5778a9b12ae2b5400c85dd00a618ac32287af238e16b42e580b1299e185c29d85391bf247ac152827704e2027c122887305e6216c75989d91779216e5d28bc3255a2e622e5c0530c8a1edc34387b10e5e0cf42e580930bc20efc4d18b688b970cf42ee80530b5a09d413b808f04a20a942e5885b06c20d3c9b6817f10e624d44d0831309422b240cf4aef92ae2b5400c8ae590fe2df45df8bc716d62e6ca9d8ba690ff21fc5724ad592ae2f5454d49579536187c2698aef15aa014c00c8b11161e255c58a4aef8b5a))) (q (ReplayFast.packedGroup 6 0x459c084803b135a45a4605916510160edc77c49ad8106406422f81c70212018c06f8c0b22ca38d49938379a65609e454a4213842642cc03981d502d645ac3da816521ae122c08480e719ce0de422f91670eee26b401d8e3507ff4d54392421380e607540b5916b0f6a45b40d8816521ae122c08480e700c60ffc0e681c7226e339c1bc877722ce117c042916301ae015c0458a01042600dc190836f264e4cac13f915f04be0952500d16722ba3a0c6728013278927f6083910a93f70fe489b49f39efa3dfc33047b5a2861ed483445938ab2014c2c949ad98164592416d4450f591bce1d5916881bf037c07980f9216641a401d882d0de602da4d2cf3921ad25167639136921706c40d781ad22da458c8858477182520b607c80fd018a0ffa3dac48b02ca11dc6c790d68de71a449a180f920d203cc4a290b287ff450c834848b02ca0e1486b43f19d9e3b3433043658c3a1aca1acc5d123510d4e30785ad06b2153a03fc07d24b601fa19cc9d50d3908462d6861f014a08444af860f0f6a153a108c0a509b216b430f821106ca00cc0108353181a148429183390caa4d240354365842202942d6861f07fe14849da8c46842308449a289a5105a4a9a14cc65528f6494a108c29909b216b4108885a853302444d24211905a0d941088ffb021635da108c4d90c3e16b40f180b905324be415b8661062a24a410886070c1e13dc35f91c90c9e0fc42bc890a8533029441684d90c3e16b412e86f301b60a64623950c934b0d6460646f38c3e1bcc33049a1a86e0fbc2ed4273849e09ca4cfd42723511dae5d88ba1170e267c3b591c70dc62eba4cfcba1170e139c2878499138925fe31785b72a2522ae5678127115525ee66d812719a925e631a862d199125c600c8cda928f139c4a387c092d3013c4c885168d370c941db83770d36025a4a8c3ed1c41109e31384272959253e0438e48924b2b1401a8e969217014c2b549079a0e23ae0f480dc844b294411248e9825a1fca21ac7fd09810e0e01783830869236e21484ed1ced22ce98088ad871219923d7c7fd023511fe3d7847f1401035606a896890ff169443f488f9426356a3eac3e30fa921fea3e83b090eb01a404483dd265521060d381a30216417a1bcc47902a9052e26b832f08ba10cc1bc40f7829603dc6e7483182c2058c83348299b7a14223d4d1d10ec61cf4a2143bf867e481410c94370f521d9c2d98245012630cc7c083be847712442738421047518f61c0863d0a252096a75826d0a2d1f56074827d24810f1697092bf08d20f8c412939e861b332c186414b81ee052a1e1c3c307890b0606b82c08e67315444787d50e66059c82b47d5911e242c828479b892a12645ba42c1818a0b023c9d0dd20de056c888477f9646050c5c241f383e60c7a3bbd16707c645b233ad42709ed17ce55d8a2a8a7714ec2f98f108aab0d7409f854e86cb451c01b822306c914ee2d6853b044215522f9c61513fa1fca2f7c4e1247e48f22ebc4dd0f35172e2d2861f115a19822c4c4e70a1e3f7ca2f457b93760cfc4de452d8b1217ca24bc4af0746086a221c4d7025a2eb4a4343a3825a0d7ca43435b9ade0cfc6d642979aba0a5a11cc08f011609ca10dce7512a1049e0378018822b05fc17740fba8021e9206aca05146501be029806e81a34abc18d406f81a2150407d821b022a0354204806e81ab029415b876729f64be4103887f045101be07d821b06ae034411c81e903c6075407d84d90436045409387b90ee21ec43c585af181a0f641cd83e9152a24a471c92f903f2091446d806f0f26086478d94a71422505433a80d51f5233c211cc0fb01a2086c08a80a504721ed42eb423981a2086c07d8115181a529c1cb84f70bad086e06880fb09b2086c96e81e3022a08e415788668473136496e854125f207e4769854d040e00dc1ad894e824f4ef432486450c56049a10dc0d101f604547fd80a509b2068c08585af290630448cf4211a4b2003208ac11501a20284108821b0faa2fc210dc40b01f5084606880a117d5045620480fb804e086406883a3091e03ec08a82110bde19143d8823904364eca108d1d50c4a18ac3bf8cb4822b19046c340fb8746125c2218115004e0864108852b01f50846a12821088870e8c2a080270a9a086424b80d109a607b45288229040e034424785c507da4aac0f6852d0886172c20b862b1bb247542958ce08a5b034429691d50a56369c6688da28a5b189451d43a3892e20a429680d10af60e8a2a6c035287914b60138219092e20a432487b104721ddc962883122b61534296852f143e012c08f812511d623a49114831804e086432487b10eee4b1407dc97f01f520a62a0802701a207b42698a510452086411886490f6208e408e91b9034209b46248e8f0c8203440138541046207b426982df1bca099c99c41158c82228c08a47af93ee27ec671442b8f721dc43db86870f621cbc79e842a8b73505c9c181a0892f03443208541092e188426b802704624a4c15b94fd115e16e42e09437000e314224bc0270432125c4d093bd0f621ddc9628a90892f190424b82b71a26034233ac777258a342a24bc5410463089c0134127996a38c424b8e39194103460298a89024e4ef453687b7046216bc068840b1509049e9de87b90ee21ebc3a687b10ebe1d0c1188aa5106220cc162882915d6) (q (ReplayFast.packedGroup 6 0xed41db94cd22d102ce023800301be05243bc9068812f025c233916700060e3c0594097802e011c1a487290d4204c404b9167076a0edc3794349802e142c00191ff0db61bf423991370316450a098c323008e142c001878906de202c8b683e522d214748b8914308e61b5c9a18097076a261a00bcf7d1efe04c41e1801682931eb40708e5c802f05248598003002e45ac1cb80b38f4641a200bc0b30262037c1d5848f073247a43bc801702e6121200bc0170235052609883e907ad04c60599165002e037c8b4814902121de4834916f07a204c402b805d069242ca1e8c0b322ca037c0a4877920d201048b4800307a242cc3d680e1076e39721e8c14907a245ac084941d22da45a40018191226e130c4e043d181be05243bc80b3091e0e641f583d121660f5e02b902d0e7e27ca1e8c0df02921de4059906922ca45a400188068293442c8b480b322ca45bc1e8916b0292015c028805d216641a41a4d1550a8a0d221e8c0b322ca000c1cb838d20d2459c1ee8963071a459c1cb90690166459422f846922da0fb41bc91f522850de602080748293052422f848f002e47a408d4149a21645a40599165000605241c7916710161c94394934323fe1bf489b8379031606448a190b3008e038c9c8437980060e3c8b3880b0e5247fc37e9137002e4e620a4d10b22d202cc8b28017000641a4020814904261a3c97086fd06f1084e834800300f5052605991650082000c40390b3032e06448a19137189608da059c00307260e541c3916b20d2459c0a4910b08ce140c8b480b3101642cc394955323fe06441094149802e204a009d2bf25c20dbc009814886f34e6489b437792aa41a20dfc1bf1b1a29720dfc5870d1900a606f8954802f00a400b916900e24594192843b0006117c85b873f2166011c1db83470e361c8495f869910161eb48b3838f20d101c600184ff184245b200bc017299901265ed916c8053140c00b80df070e459c8b4832722de11448b584530876000c0298029083a0fb41f7916d22e2118c80f84fb094d00a67be8f7f005217a43304029a2de47a42be88d900a62eea00bcf7f002e01c48b381bf07d600a48b2853d085e0e3c0a2906928ea182c328842f06ee01248a14377831245b41a2c24d024e03da038c01722d60ed421d800300e2450c1ab91650a7a0c8c21783c922da0ff428081a90396073c89b910b020e119c0a486bb0d861c743ad8345024e129a109c6fd226d01c600b8f7f00e206fe1e88ea8831f119c059d5450f5901c68b5800322ca14f42178189051639ec8b69137221611942b78788802f0ed421d80031efe0e5c228906922ca010400b838d22ce01c439086990f5a02dc85980e91d5a457a00bd165072e41a400b9142809345ac1da843b008208dc348871d068e0c94a539168802f039c0208003071a02dc8b386910e3a01c2001c00322860124834801711da45ac0b483b321ad005e00b90b3009241a401d80032286037c1c6839322de08b405985dd080a063c2f5800722be458c0dbc27f1809063e8b2916722de005c859804920d200ec070917107fe0922059c39322ca0e348b3832322de000c8a18523002e42cc02490690f4a005c859804920d200ec07080df0d1e1a4495f9343203e025c8b883b507de1072024c3970006450c059851d22da45ac1ca9165071e45bc8b387890e4a1c749f280b921ae01248aa415da7ca450a059c003228602cc9f290d681db04cc097810f08a902ce8b5839522ca000c8a180df023a0574220910b038247cc8cc845d016613640c7913701da45a40488a9507d23a1c15d89a681db45ac00b90b3076e355445184c3144245b48fd865081670474001914322d6057488591f3002e27fc0d24017802e0f5c0019143037e066c4f940178006450c0df819721ae005c834815b221605a48b5837711ea11c48b6838d0382022c8b780ed001a0c4c8b888d9282a02cc8b140ed8006450c0df819721ae005c834816922d60e348b3839322ca0c8c8b7815b22160ddc2388777031a44dc0db81c1007a0214082808b22be03a432388cf1de609e446688d8802f0ddc0019143037e063489b8085032e435c082819b01be013c1ca80ed072e0e3c8b2845d22d645bc8b3844102ba01a4191910b002e436c8af8883083a084c1f785df22e10dde0019143037e065c86b852322d605a424541bf8006450c06f871320d206fc0f8852322d623b40b4837921ad06fe389906900c6554c8b2800322863dfc0d481bf038a070c0e0913722da458c885808502b6435c756828322be0ed41e380e904fe45a419283df25e60dda245c71320d111ee25c8132836f06dc8b6847188ee13fa1bcc0572415084e51791e9112901ce51788948007037c001906900e6442c0ac895521ad005e37f924322aa4574026854503fa005a039c00320d201cc86b816702a70e5c8b54073800641a406f8778800705ac8b5838d042601cc0ea816b22d61ed40b290d70916000c0a981cd01ae45b40d8810901ce05548b191370eee018c7be8f7f08be11c423d8a0124e615da0a9c00300e607540b5916b0f6a059486b848b0212054c1bc90b3095e46ba1bcd1370eee459c8b681b101ce00ec084815308be021403180df1816459471a869b264e0de48b4400380e607540b5916b0f6a1ddc8b681b102ca435c24580e7038e000c859901908be) (ReplayFast.packedGroup 6 0x42cc027804919ae457c0089243046a457209bc06301ce4b5c0594111808645ac8b6802922d2005c86b80df03a20fb442a915d026e45940258441064a0524834806301ce02cc34893610e3a0d1c1db90b3011620848b8894f035606b489b910b0222395a0a4c01721ae010c8b5813722ca11048b6802922d2000c06f814922e2343441090b3011a0edc6828185820a44da0a4c01721ae04dc8b2804b22da074406f83ed10aa45740ea802922d20a1c0a4880f011a022c89b819f21661f3c1db87be8293457c8ae8287005245a42cc916522de177c04b82490aba3e8a09bc3d101ce005c86b803d22da010c8b582370d224d0c09b8095216504de34786ed03a2037c1f6885522ba00a4045882112a24bd413c824a8087010c8b6410f9e2614cc37b4043872600a48b4838d22ce0f7403480890006037c8b283ed072e41a48b780e71daa1e8411688d90d1e242c349827901ba073c1bc910a805300a41c68043216606148a1801721ae043c8b2804b0052000c09b83b5072e05248344043808606148a18029071a04da0c2c01721ae043c8b2804b0052037c7be8f7f030a42cc1f483c70a460e3420e9167072e45bc0fb9171031209220fbc3c707d217a419887c2831341a40019556830b005c014810f21ae0e5c83491650096000c0a483b5299904a69cf84690d861cb471a410f872600a2021c3cf079a27ca014c029250a42ca014d16b002e435c04980430052450c07183c322da043c89b850322ca11040c2910b0252142c77f418587d207dc1d7410f8052450c00b90d722d604140c286b50826043a014c02920d2000c8b5920d22ce1eb434a87310d221c7434792bf07360ddc8b6801721ae140c0c4916508be11041918e3527d2129c51183e50b0e109a014d20d22ce45ac00b90d700060e548b2916f08820f2c885802922da1e24392928f259627fc89b40298a3a47cc8f4845d00510f2e8b38323002e435c22080690086020c00180df0206119c1e5916d038a0f5c71a93e90176236462f8d0312c21aec361915d0e3a1d6c0fe8a232736129a1ebc725251e335a1e5c78f24021e221e1c39b06ee45ac00180e3036214340ee83950db245949938789012d0dde83480e106ee45a21d9c01721ae07040e389fb22850dde00b90d720d200f400183b3016e1a3c95f850322d60ddc8b243b39efa3dfc1e143778f120eac8b34213870e459a0fbd3c328e104de09b839720d104de8b380e703ee1a3c34a92bf0db60fa400180df07264594109841d22de09248b885eb121604da109c0030a1614640ee81b122d907de073801721ae00f40edc003016d061600b90d70da21c520aec003052a04de024915e821f140c8b24097871e459a024c0eb03b500a60298a30802f01248b3813722ca005c1c790690082084a00bc04922ce037c04b80170812094c85986950db600a4885850b00060ecc8a1870f226e249c014910b002e04240e394ef02ba0ecc2924029826e45940ae916b012e005c285800301be043c0859137005241a402082130d1e1a5497086db132a45b4204851d04a6450c38790b2821f025c087913703ee06148348051025d06168a1813722ca05748b58097002e142c00180b30d2a1b6c3878185216507de00b81f70a3a45b20fbc10f226e05748b580170a16000c06f8465132a1b0c8ff875b0d2a129421d8377012e000c3d683cb2165043e145810f22da05748b584650092459c09b9165012e005c285800322860e3c83480b30d2a1cc4252843b0265043e09b815d012e005c3748139026502ce0208236809304dc0ae916b012e005c2858003016610ec2678455021e01248858467245e1d5c97083c50dfa25148b64049802e02cc267813702ba115408788b108764594191916b000639ec8a183c9009102ce0598409002d02ce06f809704a642cc1b5815d22d6005c28580030166442c23383d70eee14748a181f72a6644da0fbc8bb0e1d02ce0ae916b026e459404b800303ee41a43d6868f257e1e248b687d101650f5e04b815d22d604dc8b280170a16000c2338e350e5247fc39886fd095244dc314810b27b904de0ae839520d2025caa990b3070e459c02f916b00061eb4347869525c21b6c39883d7087604dc084810b221644dc23386fc87af05748b58097002e142c001922f094a442c22f8463021239ec8b68ec7226e1c3c8a1415d802e11ec04bc15d22ca025c85981972286064489b81ab002e142c00183d720d20104073944687af0e3c00b9167081205748b28323072e45ac03480972166065c8a18191226e06ac0428057002e037c7be8f7f01560f5c4c882672486145c8aa915d22da01340fe87890e4a19c43bc89fc87af142c0018f7d1efe457c07581dd0db24c9c36f878922da209428b915504ca01348ae916f03fa337a0aec0972166065c8a18191226e06ac00b838702ba0f461ca906882bb142c00180e703ba1b6436d936102ba513c8aa415d951e0f4c7be8f7f120a098c412915f22ba1ddc3de4097812e05748344349872645aa0aec0030f45025e04b8131872a459204bc09701c2038c0ae9068812f005c04b916b0692442c1cb850b000641a42919143026211ca1a4c09722d6005c285800301be0424a0e916d0ef241a42919143036220b2098c6d926c21eb2059d137002e142c00187ad0d2a1b6c38783b32285025e04b910b0166))))) (q (q (q (ReplayFast.packedGroup 6 0x4a742d6841911ee07dc10994e303ba28e2109c1db134107dea1b83ef228e220c2d6917905be183c67c85db03bb00741f782b71e8e1fc44b98d4483b7220c2d694f105be0e1c33241cf85be220a0e5c5312585071e217849683670ac413941ada07e003451341ab8b4a22b4a784191a7fe268a0c7c5b7128d062654e80a117dd06162d18f2482bb16942aa41498292274a0a5c45d02963bac05041538bae17120a4c0a1133904de268858e81db0d7426782d30972017407641319a3e309418e412990d6006208ccf750bd904466be8550820b0d4c51c41038c5a18cc6ed40df86020c72008c2db002102de10380b6817721ac17440b784aa483ca1040118022000a057cce713ce4ec2056c49909ce1f8204bc4d70f75024e6049412811b546c1b187db027d022e12782ff05d901ee0298cec80ef015c0858191025d018625e806080e303a4811803f13010036006903e809322bc20c840510d500460088bba808731b43d24029805221f41c9802910fa10546e38387106a45eca3b402987ee02c491b8b13246e0fdc05893672a4a0cf42938537177600a40498bc1178a2db433d85b51f72166a014c5ad2a4a14dc0588bbb2a4e09d4152824517822f14a9585b50f161e742f24017883247b2009c62712f1004648a8492801b16f42db8bb680070044024801721ae004c834803d00060034348807a801b005c86b804322d61104001801320d200a48b48325007a45bc1cf9155001a450c06f871d251e0d1c1da83b7216652dc0c6818519ad010e1c6801080270e3c008c00d228600a48b4801721ae000c8b383dd0022004c021839522ca0e5c8b58e350e4a4a3c4898cd6808741a400b90d7007a004c014916922ce000caab880a8027117c00691430026148c0384013a2ce45ac231916d08be01c4006851d228500468b3910b00260044233815280230044885802922d2459c021880a80970b946264043802e435c081802922d20c9c1ee800301be1c943948eaf23fe0e9c9cf86fd2a9a45b489b9163011a208478a92f48027442c8b3802922d2005c86b800320d200f400980431015004e885916708be11a4233916d22d600348a1851b23ed004600b90d72216040c014916922ce0f74006914300060ed40089165076e42cc0099069025245b40e2851d0096117c6dc404f80a62eca025c04b1c6a010e394872d23fe1a640568c5e8027005c86b8103005245a41ee800d2286000c0278717072e44dc8b581b308ce335c00986b08023442c8b3801121660f44014916900060e4c0c7916a8023442c014916922ce0f740069143002e435c0018f7d1efe554c0c69137036600448af839520d200f4074834908ce02dc009868e8023554c02d89910661003600881b1005245a400b90d70006010c8b2804b001a01dc1cb838d20d2459c07380b726c221d203bd16b005245a4044804322ca00441ef81b1001a04dc834801721ae11041928003071e0f248b3400d8022025c0069069071e0e5c8b3846322d500360578279002e435c0219165009600a48b4801107be000c03b80b70d1e04148b38ed5078a442c04580bb22de457c116800d11b1041600b90d701be0e341f5916b22de1e3c116910b01ba02ee0149169038e246c1d94097815e025c834801721ae010c8b2804b005245a400883df000602dc3478695257e1cc471a9167071a45ac2869034812f00a48b4804322ca0c94008801721ae000c1c7839722ce28948b5408b81be09fc13d828122c645748b8808f081d01de8ff8695015e005c86b804322ca012c0ed4043808644dc046808b038e0f44014916900220f7c0d8801721ae000c06f8063007a039c05b868f0d2a4afc38c80770db609e40ee80dd07de0fac8b89167064e202c90e84df0b860ea2045c011002e435c001910b072a41a401e80e7016e1a3c1e28212808700440149169002e435c26183f907a10046014916900220f748b3804300930e1c8b24043a2da010c014916900220f848b8916b002e435c0249069007a08dc34a86db0d221c7405d83db01be11041928347076e0e7485983f9011644dc0e5815d01b90126014916900220f7404b4011802245c40889163035e010c8b5916d005245a4044801721ae037c0249069007a039c11b81310d2209fc142934322be25840d581cb216644dc12f8391151e4592024c01122e204448b1804322d645b40149169002e435c06f81490312012413f828522be258408c81cb22aa44dc082839522de45942a283250826288c39086b6829345b41fd804322d6075400b90d700063df47bf80e301d642cc8af808b009e00342f58991039645bc556839512d245542ab916524ca151405a8441145101260889163008645ac0d7802922d20224a0793430d261b540d590b326561c7c001804922be0e548b7814922c906ae00b89a48263018c09840118222458c14681af008645ac01491690112005c86b801120d2018c01e80e702634b5c11b4011826204448b1828d035e010c8b5802922d2022409b9069002206260348096802300a48b48089008645ac0889163035e0a3409b90690022038c07590b322be45bc0a4871b257e092404b4149805245a4192801721ae11040258a23068e15141da805922a900460149169011206bc146813720d20c9400b90d70882012c001932b281e3c2c35a871f26761b541a383b5076e) (ReplayFast.packedGroup 6 0x4b458b82612a72086a072cb1b02a605649ca80e5083a0fb41f780f51659039602a895508ba43c419f8b1c815b054c10982f302422cb2055c2f304261b245964099a3d20e440a9821308be187418883151a3e078c0f481ed01560ea40a18141013202b4389819b031a1ae467c826505da2c5a056c21308be47a40a981ed0c3a0c4418a8d1f07521dfc0a181d50ece07dc59480ad1659026642180650c3a02e435c83c30132039482690bd02b603a413f800124d606641ed8c350839026605c834921c2461c0c595031df644ec8b08207013245f2072c0e504f209f413f941b22e50396072881924d600e41ed847d08390ea67789121222a09fc1d49107017241741e183c7928242b21e1c26d06610ea613f8ef102a6230c8568713032e0cc4132905d11821e4a055c45f1a3e054c1138bf3220e448488a8b0904fe230c8568713031a02ac82e90fd007203a404288b5119e0f6c272850122550e4630e839112be0ea212bd27704ae0c721d4c5a715f9084ea5f8213075218742d38b34876721241204213a97e2d7c1098b8717161b4c5c4870b1722181c1d98b851836539c1d08b82876729e46278b04842752fc5af815307662dc458f8b8b07860b1419f81250a5618d41098b8287871b4c5c443b3a97e2c7c16283a9076607dc37c864d17122e1c31a83c316be2e2c29485850b6a0f1c9a3833d01862e0a1e3c41f0ee62e0c3c681ca878752fc1d4870d23b62c121d9c3a9297e135c3858607186a2c121d4d4bf14f10e9e1758a70873f105426d439d8d9e3c0427743918c0e1c2a12ac12504a90e0e375875285a7520c57083671822333c2a8428da9b2205a12ac49f0bdd08863898c5d04ed08363b58bb4827310a4169412189321b22076cea1024e03b4090848f051a0d7432089db041a27e4110822309ae086c4b7845481db3a841c180ed091e133c92a8a3881db123c14680ed02a6126c1ae81390c322fdc12a8be4870700640298127070611141c881ed1352126c56d4391882a250c52d849b1b950e0e7508a11024e0e0c1c8849b126208946184391900608944f243839b92126c52c437989ae48ac0d0901914a612e41ca873286ef4f440c284c50ced0d8e82e910d0716158489241bf837e298c52b858b17750d2688a815b20e50cde3b6876f0e861b1c7f2864302d905960ea90d902b20594886906b13fe0cda186c42f0a250b4e24c88808567169430f93d6851b24dc0584285824a29da13dcb2d16362c845938cb7165216fc3be40bd817a054e4e489b7133626cc0a989c3051a26d41628285138a18742d389bb0caa14ac13d89bd0af648dc4df84210c6e1244971427b850a271436086f904f6271a146c285051a27120a9c9b70caa26cc4cd89b9050a27140a9828d824e27320a9c4d3050a271444584bf186a271c4da81f7035a18d42c28153139d0a164db8655050a266c4d984d314710a161428aa313350a1614689bd056626fc4dd89c3050a123c169850f0eda1d7c4e48f4d13810b4e4e184df13810a1614689bd050a270c16981f70b4a52fc4df870b0842124430489cf1d861632169c2850da6270c14689bd056626fc24889c70b12273a159d23705090a363268285850a0a3455e835d1ef6266a146c9cf139a270c94389c0850b0a144de89c3139e27344dd89c92a762702142c9cd139e270ca3a89c7050a0a1e20581f6850b50c427089c084f707dc2c285290b6a24f41d089c0835706ac0fb42758e922ffa11bc54f0c1226220d5c1ab0c9a08dc59389c716f254bc13d4237891e18cc11b8b2d091e18cc11b827504f7273ca2e8b9e84eb19345c042378c9a102c22f84e70b1a1d7c53587430842504c90c89b5067a0b1448f917883ef2a145958b9b178e09ec5d88275046e07dc5be84d7177e14ac4e5863116d62e9c27083a12616061481f8f21171907de5e3827504f607dc08e8631058a2ec45b5833f177e14ac1098b9a84f72c445e381f7023a2cac162863104f60864a4787010eba2d045df85ad0caa09d45b58237174e3a3c5cd954116f909ee5a08bbf0b5a195411b827516d62e9c9b68e8f17722e6c5be853109c2108c1d08e7684eb2d0411b86b32a1e18745d88127178907de11b82750c422d0454286b304f62e345958275150a272c0a18237174e2d0426b89e10caa18845e384e7173613fc9e890cd059a05c40fb910884f709d44f18a8484eb2cac13a8bc516fa18ac4e58125249a2e6a13acb2b178e08dc5be8ba7139654bc91b8b8c817737e405d422586ba14ea089c11302a9040e3138102830f1c9c4ef41058bfe061c32b8659189208941338db703924fcc114810520a909ce150931084bf0adc159424b915225da11bcb57046e092c25c8b7c846f2a142ec82df150a272c139825f046e2caa139c4bb04962df212fca850b8a0fb41258b7d285e18344148b4084ab17141f68828849709545c689cb04962caa12aca851c3a2f145df84210c3a2d0458886550cfe313c5958b6b17620b1431b833f0a564b8c24a89ca84972a1411bc1ed09a608dc8dc81a10e2627fc3fb93bf0e6508de08e824916fa12d45e2823709421d2491e8b9a849312b42ec84b505bd08de3dc8bc5094246f211ac6550a6e187c2d6914702220e0c560421388464b6c8da41f7861a06920eec25d15ae17b208cc30512ce0bc46fc811883b7076ca1b83ef228e)) (q (ReplayFast.packedGroup 6 0x173c87b84df14f9005e109845f000a005c53b8153050a04cca0987410e0e29bc5388143058a48e486582f300b9005e0a980050426125453b400582a6084c22f8005092a005c3cd86430812134c0f685c5082a222c4f084dd03ee2de400e948314d239b404c846116ba2dec5018b72803b084c22f84d313c207b48dc87130e65005e26b801708ae112c22e4017a71204b400b821302a6001437c8499003a21945938ba304360b142e284dd0e1618345de8685161a0bcc59e825105d100768f48213025a054c0028499003a0c440f6818b051a086c01a885d1671007600e80170426117c26b89e10cde3a3c0a980050df2008c326849911920e0c023806d08522e4a036cba100da07dc2d48b0880db16141628529025a02540368ade813344040b5905a812b0b1420f854704322c244d78b3880db0cf49a340479192007400b821308be135c4f08153000a19342e2814d082a13740fb870b0c1a00e42c28bb5058a1a141798b0b16760c743ef8928807341840b59104803b084c0a980050c9a12645928b230b8a105426e81f728fe2cb200bc21302a6001437c864d0932117c0a1816302c21dfc5928b2703da105420b837903ee25542c29066800b0014326801716661b4c0a9839d003a0474023806d007205948a2406d802e2dcc58e82c50426117c0a9864300da0bcc6b98b8080db084c22f912d00bb406408982ea808f47a400b821308be054c321861d06220c5468f83a9160500e600b8b1d058a1b4c5bc821308be054c321802300710076369839d002e2c741628b790426117c0a98643004600740238039807210a45b94047a21a339c86c40398ac2156c75b401da25a339c87c401784260014369802302a6108400e941300da0b143a0839d164e04ec3a6801708de44342b0912c802f084c0a98017000a1b4c011801d058a01b40928afb0caa117c627877f164243d459440238c6618dc593401d824a504c3a58705059e1d2421085410bf607fc00e8143027a2c5c4d88afa803b0494a09874b0e0a0b3c365816d02de039c01f821f0dba1a4403c40178722054c1098b1b16ba0b1431b81430842049460e86c50e121d3c0b6816f05ae11b423780e709ba23f45b785c504762d8a002c3910426117c0028017184a406408982eb1661005e0568391000a0b145b282130c6e02ac04c9103002e07dc00e8039067a008c2c2870b0c722d9a011cb690a562b7c2148b60803b0b1442888530c6e054c5ae8421024a307436287090e9e1e740b7923905ae11b423780e7035e0a241f1926b265649044ba85e2802f0e44055800516023bc400e80170d82054c09a890f16b9005e1c880050da600740558ef102a6084c22f802100ba2d7409290cb20be0d9c570400581560e44109845f000a008c7788017008e0176360812d0295011e00b8005003a0e44055809902a60084109845f00461b4c38586090832011c02e905f00ae0b4a023c7330e2601540724017800a0074109845f0722008c04c8153002e011c608873308320152023c0ab0426117c1c880231de20264369838311921b04113870b0c1a182410d889704ae085a00bc005003a084c22f83910046026400b8039a8064d1a00bc153026a005c399401d8426117c1c886d301322324018801d006621a427c801715c1008e0aa8a1701e900161c8821308be00140ab89e1026203642699264800b02ac04c91e92206008c187911501d600e40029107012a1c4c0a0826505564442002d1e901560c3c04c9103222a03ac002925b18ba443482e814104fa09b41e34005a22a031c04d90ad012a441ca0d910d04fa20641538005008e00ec37d912326e608cc1b1912c812b42b488a8219125629cc137403980460bcc0a9821300722c240908b14807302ac77883910c3a2632011c09907220c74011922501fe499401c84d30e2625540d3403980460e442d881408047026418e80ab22063bc40a982b50072038c8838023033241740a080e704d609848569111012a07f49db419982a601544aa845d219604945bb402381320c7415a80ad0156054c10980230e2601544aa90ad08ba448c8dc833f076e2dcc0c28b74804702ac0a980991de20c740719107056a00e4881912120ba039c0a0826b04c242b40119110828302640a9873301563bc41c88e8f19f2520c1b3819d01cb448c85683b7076244a2071c2b51da6317413487331d1e411201cc03923da417401f803b220e099c85640ad815602640a98213164a2bec09d8ef1015a0c74071821d027a441c1348cf8815b02ac109813b1de22bec30e80ad16464dd41398b29165a07dc2db912e81c702ac04c82130276440c7788afb01ca054c18e813d19f209ac85681a701c602544aa869f20ba4d843d2413d89ae134c5908b1d1646137c91f82148277117c612901902260bac58b40f5803a1a22072cafb0192031406380991192084c22f80f48157026446481530426117c0a180e5044e02ac06380c5019203d626480ad16462b342e240ab81ca153476982270426054c0a1813b0132232462e86b90e663bec02e9045040e135c7478269063a02ac5918b17029a3762072c21302a6050c1c880e5111609ea072c21302a6050c04c845f0efe02b418e80e5056a2bea072c0990426054c0a18b250722117c3bf80ad063a04f44648bf31e8e03948a08f450a2a0b3419b90d31d1e) (q (ReplayFast.packedGroup 6 0x2f40418001056e19040408048810700042d294d30186020c05b80b08107187c2d293170002534c029808901060f5486140c38002014c0448087230102f644985ad0112020c0438837042223ec4c283bd0b420cf429880bc81371ec43af808501122314465841516723db445e409980161ec404d800100de25b404c87b101361ec4397808901060eec419821111f1026e3c58089010e167c2d085f50ebe021404484cd12b102663d888910f16021c044859f1139002e00c80018002002c40d404b8972086a000c00b11c6002c04c887b11720d94a66804b0106026c0008089010e42d441182e5217603449a290b111ce034c86084ff01861faa069c0890106198c1f790c481a3012c0418089104605f428290c111ce234c27088d481870224041815902ce42ac23b90be8137030c32a804b1046064c30e809a8187195402580c3075e03641f983b1066603440d184d7290503460c98c3511aa034c06840c3a68a0eba03bcf171219012e02588dd014a021404480770d82239c07180c311e623c44778f6d0ec61e1c79a88f88187030c46b40e38b520214044808729a644e41318fad07264d9a061c0850112020c061893b16ea3c5c19f8faa8187234c042808901063db43b1873d0f0e0ef479a833f122101de0528077010a02244b5895911fe038c79e80230e6e50ec48e407791be029446a8089018602140448083077601dc39b8c991291038e04280890106256449c83bb1e824ff2069c8e711be022404183bb00ee1cdc3ae892e81a3022447d88ff018723e495888ee8097065430e804b0137132c330409981860264025c0890106021c32a88dd00963a2c04d8e9e809723746248655014a4bc4025825b00fa036c1d740c38112020c043809911ba4e84758400b801621b4056c4bf0009026ea4982988133132c607400b8132002c40480990016254c0428089010e026c48b883b13323db43b18787118e0b1c4c9859f1315026e092849f1ecd002e04d84cb015a030c3f787e700161f4a061c0ad000a022425e84b71206061445040bda602218a056c089010a3c5c3b1873d0ec21d1430e8083042a1f9c3e986b307761fb204dc005013612dc490409b917a1fd404d89090caa209c2658e8e81371874044808328261d1c45e873d104e1acc1dd88ee8133259449d896b000a123c4538099124612c45ba8fcb0ff10266002848f010a13b444287f881170a140a940778112020c043941e8057437c889815b20e1008e1d6802b245602641af80ad025e042c086899700ee008c0378bbb00260d3419e86211572034ca7e885d048a15ac179804700de2eec3ba8af12261011e8e387850cce30cc717402b805602b44cb8077004601bc04c835f069a022c04d8037008e2ae2045c65f132e01dc011806f015a02641ae8e39011609dc39189d881170adc045409b806202641ae835f045100ae056809906be0d74016802b013502b605686c1132e01dc011806f01320d74045c56b0ba20b7c4cf402380ee265c0e7809906ba01dc4cb835f069a12bc71c842f0046022c915832f0cbe17cc4d480530c522ad457484a3017a08e44308ed301c502f606891a48117174403b899701320d740568e390c42114c04582df284e46a42b58e4b004d022e011899701320d7471c85f30132022c011807706be0d3405684af1c7210bc31080bd018621a406584390471030e1058026817b022c30680bd1c72008c4cb8077018622bc2e083111cf9030e03b899713b102f60958077132e02641af834d1bf2039416f828b063d022e04c899706ba008c71c80bd0be5008e04c835d00ee0d7c257842f258e133c29a8573018604bc011802b0ffe022c55a40c3849201da05ec7990c5101de04c835d01861fec2d4899706be0d34257842f003202f419781c70256336c430825101ca281c03b81b2818702641ae8997067a38e400c8d49177635346888d3f1a6616d42c280c281a30974187845881333dec05e84af297e026485b82df063e03f40f94099847e02647bd86ef116212bc71c825d01a603d4a5f82b705be0344901926481a31e0c06840f59ef602f693f8019158d026605e927f1c723dec04c80bd817a38e411f88b1095e0adc15a895506fa0e6205ed0b70cbe3dec71c823f095e09dc7688253050603141c294bf05be02f2072c03710c254a2071cdf9008e00da056c4af0caa38e432c90b72a1201f418294bf0b82181c21786130c1e1b8492a863d061a176c1c594370ce902ae2a681d6813704bc915865f04520db204cc629158d00e644f88310071025614f85d480db3af475f866080bb22342188dda808f082410394a9242d008e3748e27131e115a00ec9e70226186a00bc1330e264f9442040058426054c002801d0932005c2048a7c802f084c00b86f9004619340028047058a29fc5408a7514f62a0c29483a111b62a22023c00514dd0076002804714fa084c0a98a6f0286117c00e8ce714f6137c27f912a808f001453d800514da005c267821302a60014537814308be00746738ef103a60b7453a8a8307620d2a00ed1e9000a29bc162821302a6005c22f8a7b003a048c08f804714fa173c2fb8a4d0c3210cc1ca87330622079c0c183a6808f050c31b8811101a3c941bb81850eaa0ca4345923905ae0a24101867d250608cc294864d14fd007653d815314de050c22f90cb23ba) (ReplayFast.packedGroup 6 0x3f8c6de897a819f033c76f406d8cba187c30e86210cb604cc036410d9ae20b02085c6050c3a0a4c14782e919b5040632e954b1e4503d630e8b1281b718742e8856b208d033e728815f1e5d033630e94268177187416f406d915601b203fc019162501662119232805f134c96e4029852e223a00dc29512ad00462d280290022102c02c864d0036172c05d802f0dfe169430f866110fe01fa05dcde510b5006e0808405003600a4008800506764a8c15d864d19f6411410c85a50816016420a861f27ae078c0cf8171246e123c0a98be717c6049491e87410e962ce43ae870527fa4a34a478ca0805f00442d28d65003600a47f88dc70c12193c12f8a8c8037169400d8236805300a40028bd8805300442d28d650bda0fbc1c994f1054610642a786090c9e0b6405d8afc802300a40058609246e1c2c00885dd03562cd2014c1db235a006e16c839323d1004600584151671002e8a381db082a187c005801101ea002c6de801b0c3e10540ed9147002216b411a83ed10960bc42f6401b882a002c00d8dbd1b71006e00584150c3e076c8a380f50023023c00d802f019a004406580cf0a0d002e00580290016036c96682350216093c086803311ed0436966822303b616b4430811908b1042e00580db259a08d42d681dd259a076c50380f5859223da06dc223228e076c30f82b104ba281c30c860d0c2e46b4008832b091a174c4994011940e185c306866b08b2032c185400b8b5a004408891ad0aa20d3c005925b22ee1162005c00b002210543fe85490c3e136ca7e400b802246b400580db0c721b4c1c4857e81b716b48d6834f0222076c395886111ee05fc177824f228e0d84202841501b6031409482db0f5e10d44fa40db83b60c2a005c011235a0d3c2d681110aa2076c005872b11ee21840bf81dd05dd002e00891ad069e1ff42a485ad0222451c0ed841501b6259c5e781451dfa06cc18580cb10c203d400540dba35a0d3c2d6811129b2217422c88f7049e060471540118b5a185c29b801105d2077406d810b03b608141fb80f5158d042e0ed801881b7185c00882eb1bf239fa008c01101b2036c30b8df91c55040620a864d0816136a008c6170a6e182432a861f25d60042005c2f11bf2031409485710015004629b861705e237e430481db0b5a17b415c823d0252262400840f58caa0e7c61a40f18032347202cc05901e249e42ab40ef9b0616dc6c240018002043a071c00105f9037e00087dc81af000446740d380024972068c0010d5d030e0008692817b000499540b780021f1205ac00125dd026e000926a80e701cc7f04099853a0a4418b40898b5a0d4c29c4085811237fc0428001195a0b140448dff091e12dc25f84bd1b76379c5248d8926be18dc0a18421024a48c460e874909d2139436287090e9e2ffc0b6816f05ae48e423780e70512158c9944089988a014c5738cf5011237bc04c8d890b5a187c32086551bf634d45ee8de7093a19243db8687013636ec05a8dfd0bc254d42d984251be902d615b88af05c6268204dc7b10e86187c2d6865517ba24b46f34099811237bc4ad8475044a008c6fa8de71b7612043db868715ce05746fe95351bf502260378d34810b001469a4073887a3af2030c31d18d501560e08c0680a317742c94043837e01cc0bc942b049500ae021800f02a6018418f82b5055e1bfc015805523da007c028838f072e02140928089004e2a1c22e8b7e81130d4405a8284810b435487290e90a8a2ecc01384a309421f5c204853d16e9018603081528087054c0218061a29a0c7c15a91ed00a243b40b383972349010e0078883284e0c7c015c2b50dfe01549b3400f9106193c97380050c7618242478085001e0c7c18d82f30086194c37f952503ee054c10685850055010e00284bf0c9e18ec2e4800f06360bcc18f8085000a123c9738883008600ac0a94043a7fe000c2af81530ba215a2007c085000a123c32786090c764b9c441800f063207dc17980ad02a600ac2c2820d0b5a0e4c2a7402b964e2ef45c48ba30286144427385f90f65003e3278085010e02249738883056a045c2e883130322000c015863b0b92003c2af907d223e45fc8c690b905a2010a007d2e7177a193c0028085010e022413486070c3a198428f91fb0c76172430492e7110617441898191005608b403088d1089e003c356924880c3001425e851f0c3a153422790e3103a257c0a383b100c241b44268c5913dd0226973864f0c1218ec00288832a4a07dc056820d097a16140a98bbd17122de45d181250dcd00ae389888325ce193c303808503ee02b4304863b0c3a17240a9802b03c6070c18c82672a4a08342c28a80805703bc0f8819b0662065c51c826b0056174427f81470bbe0402042c087010a4b9c44181ad06b1021e1cb8004810b021497381910c9e18ec44185c9010e1f94189918b164d021e5328a6314c216dc1ac4085a0f64b9c0c880030c9e18ec8c28b2717121e040a181312239020e1f68ac28103035c180817d01be06840d188e124ae0bb203bc2ff0ffd012605291b8801709344528bba8003000400580490002189431588b68093191402980008017002c3d8878b0132012433c87b10ebe00040428089010201bc03b893e81031ec43af878b000201bc0428087127e22fc4b694fb11e647442fa92b28093026c3d8878b0e5e)))) (q (q (ReplayFast.packedGroup 6 0x32c066901d10ae1fa479d825900aa100c2bc8042819b0fb404183550839032e3108c1081530e1c3108f610fb2025201dc05b00e2042c0108387005e023c0548f611d0200ec04a40a9807e3b743489343012a0be474c40958c3e187408b8750811f042c010802b0c3e18747de8f57007e045c77b404580b601c40858021070e0094048822d0056187c30e8621076a10241fe83d310ce00bc0d480451f7a3d5c01f83031dee117c4d58585019d011601780451ec23a041ee803b01ae1d44181828104fe15642318f711eb637cc7b54045807e3b743489343008a3a643a885590aba1754753405b80e2042c015805b076a0f041e98f651f82032c74e405b80e2042c0108387004a024402b822d0056187c310808f01e6555415e805b202e3d947e08369007e3b74190868f0d2a4afc36d901f20660fbc20e80dd0a1620fc0d48fa71e7d023e038810b00420e1c01280910056187432d8277011e00bc01580951eca3f0474e8ebb28020be204ac65d0c3e1884196810d06ce02a2038c10b00420e1c01280910cba187c31080711cbe0cb415e83c1021a0d9c04a80a9975a19cc0d340918c0217f414f8579019901c603880210056393402b8387012208b432e80a901e6555420e80dd0a1620fc71f852503be074472a40a9870e396c0858e4300563934010861f0c3a38cc17c869f264e045c90e40958056196c13b861d011f18a454e4071870e396c19380570122042c721802b1c9a009401083b507a638cc022869f264e407c90e8e6f0ab20252036ce430a8a396202bc38d004a14fc1c680210c3e18042fe861d0af2509a01cc0cd00410096010861f0c0217f430e81108043042c015802500420e341c9804d202239ac7e690211dba1a3c95f803908be4fa471a855907c60f948208df3208d00e60108e6b02160e4c026802b1f9a3b7434792bf004a187431080390a32130201cc38d20420e4c808832320820f8c1b8836f0ab211a477a9307039a1564302811f053a27fc36793ce804317f4301802107d60fb4201848300da40ea010d03b1cd6042c010803900ad017e01580031eb2556c7da405780563f347b78399204203a401f80790d1e4afc90e8503205d00e60108e6b004a042c01583871f9a3dbc02680e900f21a3c34892e1254a4d0caad8f9500723ec4038857500ae411c2cc902e80730a747b7802b1f9a00e407982f91d4900e604789511cd2216437890411dea00e44ca8f1880af00ac7e68f4b10560ed40228ea4804339ac012810b0056197432d855900be0e1caa88fcd009a03a403c86910e3a015c3b48145205e008419080db07e211041a383b5076e3a9407980a91f5e28f442a827081b71884a4140578216017c1c3804d1cd600ac7e680e900f21a5c976869126861564012865d0cb6117c21e83f101f6015c06d40fb9ede00ac7e6861f0c3a196c13b8ea515fe2c4c11883b50089036e06d81131f29036e3018c4300624d2202fce6b021600ac32e865b1f9a3dbc1cc902101d200fc06d845f087a0c0c1f8902f00be043206dc3990ab200940368409048e310c66e811e8123396c73185fd0c3a180c1f483ed07fa397c733848301da118c4e840259cd6036c0128559005618042fe80fb071a0e4c2bf902129aa40447e6829f064603a475d868f0d2e4afc9768371243a0f8c8179041012220e40948f4881f7042c7b740db82163dbc73580db204200fc01280db0ab200ac30085fd025e3f34800857f29aa03a413f8121053e01e407d80fd0d1e410495f8177243a40ba097c0db073103ee0de80fa81b7009408580da824724646d240db9cd640ecaa8838100da3dbc01f802b1f9a03a403c86950e621a449a1865d0cb6142c204812301b60fc422081690c5212aa06dc0db0a3a39ec82084651de9036e01f80db2001048e7b7803f2002197432d843d07e2048c14180db81b63d22091cf6f00563f3430f86210cb609dc7528045157e306207dc3e301ad038601580e9005e3ef41418463087a3ae2012c0250ba2042c0158e6b1f9a3dbc8009041208e03a401f827f037a0f9c06b40cb81f60112017c02b01d2038474640258216187431083ed004a032c2828409005e18a441e402587da1374085802b024601348088e6b1f9a3dbc80080e904fe04bc07e851d083a0ed403c868f0d224d8495f871926861c740228ea50f2a40bc1928347004a123c1c6902110ea15b490e83a5037206d431989ea804b197432d903b088200941f8412f80563f34735810b01d24004091804d1e9201e434b92ed060d04a60158fcd060e400206dc16b1d89013606d8e59009a390a091c387021600ac7358fcd1ede400481080e9007e048441c851d1d0e01e41da83d30d223a949a18044824339ac01f802b1f9a09fc7a481af02420f7481782bd2a0e3a92090ce6b00563f3407480d6823f213c200410b8176042a08cc5611775033630f80cc822f1564a13411384fa0a9a086c61f0c420cb41e083688217187c9498fe700563ed40fb85df1fd603d430e805316b103d6015858081b7010401f8f5e8057240401540cf887e2862036c61d0c42046a015c02b0176014c7f3402b81b60434015831503c601b2015c0db021a054c07a80bb00560c6c0e680ce81b7187407f861f162605ec08580dd0226509c06d411386fe0fbca6a410b855e042a088c57f284d043e30f86050c3a) (q (ReplayFast.packedGroup 6 0x36d407694e8807700e45ce808500a64ef43db8687290a547c6f8894b046900e60008b9d03b629ec10880b1043216b4042862519e619545ee8de318a6361424e80211d8100be5ce8053165d00ae6528011195500960008136802f16b44598004802b076428a4001800219743108017005e009400a80010056197430f861d0cb60e3c2f694d5284e408477a837b07e100be0128015000200ac32e861f0c3a188432d85ed002e03e41c7822129aa2bfca1383f11ca620bc9d48878804b0054015865b0bda009400a903d00563f1481d85df03ed00961cb8000804304940a940158176000400a83971fc200042fe861d0c42180c08d845f00e6417c084838f0911005620a80010c3e18042fe861d071e3f9c08880011fce08b41ca8fd7072e3f84879829f1eb21ffc2a281010c3e1874310886e8003008420a800107da137401593df0a0a071418e8061021d000601d80210bba00ac30e86210cb61064000838d072617b400a8fc9201a03a4770869725da00949d78552804b00ac7e4803f0f563ff200ac02b0cb617b41c9838d0816105420c85dd0c3a18842a9845f275e00fc00a8fbb1f7a3edc19183e3037a0dbc39293270d9a0094073802f1e5647c4141818d1d720c247814025837a018c0158ce5004a45dc7ce4015802a0f8c01c8fef1c6a4dbc770403987c603a40de827f01bd005680380431fe5000601086030bfa00542418039008a0054010840b0076018c2ee802b0c3e188481b8fc51ff2406c074827f037a0f8c061868f073240ec27c87d500f2037c0008f8f007a11a47a18c1105f63aaa022c6030bfa00542418621004210542028419007600ac30e865b008a40ec0a787e30bda40848208fcd007e001c0748ef51e920f1428686d508e5011600a8021080a106401d802b0cb608b42f6840f000e013477790371e86406c0af80452859013600a80210c0617f42418038808b0f14347401580760084015865b070e17b400a8045054201347729551201a3eec80581bb045a11940748e2b041e07240838f0c809b0bcc2fe8603090e00ac32d85ed0b66102c20a861f0c3a1884026903b20823bd4067802908ca0cfc6bc91cb13b90136015865b0bda0a842fe8603090e10142058415083208b40038e2b035207241d5804d1f923b6c7e28f2b1e063f04232850d12b901362058603075601042fe84870056196c2f680391dde40dc7a1902902be0f7c07189251f1d01162fe8603002a121c01084150c3a1884022811b1ff101162fe8603002a121c0108387082a187431080450236402a022c021002a01142fe8603090e102c20a802b0c3e1874310804d1db63f1423280cf00520cfc0938d78809b00ec01085dd008501162fe8603090e188420a861d023640da00ac0210056196c2f68387083200ec2ee803f002a3f248068ffd008703a413f82a8807f4a0420740158042177401d8419082a00ac32d85ed002a0e1c202803f1fde3edc799900101d23b840e091f1045a1a5c0fa890725da09e4156403f8042177401d803f08321054015865b0bda00540228041008606dc7e24043804200ac32d85ed082a106401f86050c3a188402680431e91013601d80210056196c2f6840b082a106401f86050c3a188402680431e55013602081bd0bba03a413f8ee101ae1a5c3ac80510c3e187431080d502f213ac5078594808b0e1c302861d0c42402c79b8043838201540fa933108fd00561c3802b01ce0054aa88fbb201608b40b5840f281a3fbc8e28696802b00ac00a8fc5207608b4770840f0d2e47147fc403f807600842ee802b0cb600fc7da8fe3008601147978419082a01347f0850d009e0e1c7eb85ed1fce02cc1168697081e4bb47898fd2809f3f847f185fd0c063f6424184631a45013620c802b1f6a018c2ee865b071a17b47f38fd9045a0f8c20780011fa50116010803f0086070407e841503e9010e20a802b063e03f418c81cd0cba188432d81f125ba03d42f6403f8bfa180c021803f090d010e01080390042187431085531fc100ee01085fd0c0600ec0218e63090e00e2021c0210c3a18842a9803b007f0e349d7403b9cce00ac72680210c3a188432d803b1cc6154c22f84791cb601a41f18419080a0e4c2f68e6b1cb208b471a840f0e5a395413f81bd01a203ac71f88f50382233471d829f00a60464723403b8056008430e86210cb600e422f843d1c6e04248d7904504ee10541a040398c3a188420a811a804b00ac0de80d3017a09fc7bc40218216008402b8025073200e4731806d007500e602b8021004a0e64085802b00723f147ab8fbb0a8a00ee30f861d0c42509c5d98b770702217a01cc057004200941cc810b009a187c30e862101d201e434792a5007600e4a1385590702046c204803f17662dfc5b6833f1ebe556c7c1403f8c3a009c16d805e807300ec0858025009a03a401080790d2e1d6402b83990c3e188401c8559129a0e040fb85df1ee2404c2a28d750b2100ee08580571ed20084012900b0a8a187c30e804e804b015c01285032052015c0128e6300563f140858f69007e0e1c80d87510ab200e2012c021070e0094048822d005601c402d80450076023c0738f2b107203847e4403b8056196c085803b151e09c4010838700ae5554079861f0c42011427c805b00e20094048822d0c0217f430e80a9007e3b7404a86950db6) (ReplayFast.packedGroup 6 0x2a60068d10814f00346b640a5801a359a051c00d150d026e0068af8812f00346a44095801a3212049c00d175102460068bc8811f0034632408d801a319a044c00d113102160068e12810700346a8407b801a35ba03cc00d1bb501d60068e1680e700346644071801a36b2037c00d198901b60068b4280d700345b64069801a2d62033c00d1b51018e006802b00c6019c00d8e0f1c5e50fc034815304aa369401181391ba901a60068cc080cf003457a4063801a3182030c00d18ca31842db8c6680a713845ba402f884600aa00cc5b7074247442fa859a801b003458a802f00c2018c00581f700a6003400c806710e21274544864904221edc3dc8b6f0d0e1dc400a842a805f014c00c8023005e2e2c676802a80cf00345c0402f80c2018c00581f700a616b40069409004603b432487b70d0e54d45de400d80c60184033805300164ef40fb87b70d0e1784033806100c6002c0fb802f0b5a00342db940916f500be00c849d005d019e03080190a1602845364063824e2ed40158063250e0062031c019024e1f22030c127167629c400c806113ee00640178b4480c30064285809700a6054c50a86490f6e1ee43438771108e21140ae801503ed017e0508b3880330064093806100be2bf4538801b167101865d08a7f00362c2a02fc05f14da2c5415981f700a64e1c587405f8032076c0fb805f00362eac02993871749017e00c81db163207da016c01f0d81009e6628cc10f2e323200fc0270cae007c13b8713004e195c00f8271281609dc04f81f90d5213d435186a500ce09f40fd802d06720c749a58c57013621dc98e402d86221c5c03e85cd075e05cc9a8926107b6026a00fc657004e4a7c32a805f03ae00b400f94a480bf006c052871304861c4c02f86bd0c0e184434e8061272e49b4336866f02b213d4610830f1c7a1232030c02b250a0022016c6590cae19540eb8c490345009e01386ff0cb2195405c831d0e2616ea013c4f5004e01f40168659062a099c08281a2805b533432c8655005a02946b592f8804f196432a83110b760c3c92d85b90672029413186a90d4a029c9c686a718ae4d2c21b86bd004e1774a6680b507be1aaa013c201014e44641ed86f48037009c10884d31472076c2d680ad00364db405881750111006e01392ab044a134c51c81ed1bca1c4c133801a807736946ad8123080d009e013871314d246e2013c027015a344a00dd339275202b40f6869d13aa1aa462b801b086e171493d84b30aa64c42013c0ad055e0adc01386070c1e19d401d838d262215e202fc17310e500ee95585c5149e13f439a4027855e0ad495581ed09a600f413581a3004e020c2e2402789a607b401e826b034600ac0b88269015a00ec24784b9004e2ecc5bf8bc115562db202dc4b70009015e270802a803b464c8c784c32279005628785e10bce0f9c14080148003000400e405580021dea028c00126e9013e000867e809700044af404980022f72021c001267901060008334807f00042904037824a2aba016c6831c7200ac025802d081200fc016804b157100b6204808d009613541ab802d08b610cc03580a5008500b602080011c7213fc01b802d06ae02bc02594750b561c4409f8f91030e18fc20682df18ba082427a861b089a2014024824d13ea446c8cb8467171d012632287b90ee2054c59c90d10e05010671c834509fe00dc02580410b5e010a020c3571c7202bc16f911b232600d409684d5081a47b483c804100ea452c0cb919e806f0d5c02784d500920f6414d812d025600dc02580ab0085012602585af0091013e02580a5009e01262d580488087010c5f7404f9c7213fc747804f049a049c04680f6809f1c4c35e404d80021aca025c0010b4e528c2d585af0096049c54c404ba94616bc54e40498312010e0938be8807f2ce403d8ab0807b000433040158a1e145400a81b1013500ee00084d303da16bc012804912be02946bb80a3189208a40eb402fa50e00ae0179237005e00ec042864d007a001425f8b83005e0014247803f0056251c0178005091e00fc53d8b751946010c6ef80450a623782022c42104ea504a021cb39002e0282015c02f002200ac6f185b71bc100ae0178005091e139c31184e7005e00442a08043008a16f40158d850a9648a2022cca724763602021c5b30c5e00bc008946506d611ac077403f805e00445208a35148e063c522403d805e00ec32680851a422d2401e8d2b007e08ec504403f805e004469880850b6e34ba01ec02f007629eca5e8607189e2fe201dc02f007612fc8f4803b005e12fc00282d8807700bc01e8005097a123c042803b194632744f88c9109ce48fc9af403b805e00f400284bd007602145c18631058a00bc002848f007e308c27984f1184e050ca098125084230743a086c50e121a040b6816f24720b5c297852901ce0bd405b403f8c6200bc002848f007e2dd45208143012500fe5b9952f02a500f604284ff005e29ec6908d2b18f6139c5048499028648c45a484d7097a2784895403b810a00bc6968db1000a12fc25e8a431bba35fca978ca4805f2e74017801880730e8c025402f973a01bc5ca803914f600bc01d80a117cd00ee20a8c40805f00bc01ccb9d010a29ec2d6803900a600f401d8b92807b00040f68bdd128628fa01dcb9d010a014c9de87b70d0e00e4a428cf10076))) (q (ReplayFast.packedGroup 6 0x8e003824100861854a2c401d800e18dc0a182c5000a123c0928c1d0d8a1c240b68f2905a900669738006801b003460f8a54801b13b42708a36800f028c006800700d9003600680ce80270cfc1d094431f0227a2005c0c9018e0304005809c801b001c03f800701120034269808100ee001c0068887015e009c009808f0caa01240f6831d054a03fc981808d00c205c401585e50f3a1d7c3c5801880270034269808103da195402480070112169406a84e3091e035a006c0070141002e0f188ea800f009c003800d0036004c80782f3005605f40b8800b01aa2f4497c801d004a008c02e80a90742020c2db8fdb24fa27a2012c52b005202a42db83a129862d2200ec00d0036195402880b48027003400d8013004600ac018800d0036004c0118007005605c400580d5003a0ba4161805d004a009c29587730ec24744054401d801a008c003802b02e21954028800b01aa0914013852b004a011c3c887870eca1f2c8e880ab00f625fc05340138056003400d801305d2009c127801d001603542958007005605f40b8800d00361cac32a8051017602fc1a180a8803b108c5a440138056003400d80eb001a001c173802b02e219540288013004e1e7c3b0801b23a202a497c82a5013602ec2f24013801a002c00d80d5004e14ac04192330129001e006801b0caa014400580d50056001c17682eb048a186416182c9004e14ac00980470f1a1d1400e8035004600b201ac05d0ee600c62148b4a805b134c09a802d03490076269801b013e110c0d2811d01e2108c01c4007801a00940068007006a002c06a801b004e14ac32a805109ba00ac395801d083e1864177824504a2011c3f9879100761d947a680a8803b003400380350016035400d80270a56195402884dd05e600ac395803100d20074122804702a61e343c387450f9600f42f884230cd201c201ec03b024a00e622380a8806b134c28e83728063195400680510036001c0e894b900561cac072889b12ce0c2c30686170a120a74115806b004d001e006801b0e5600f40038443003a039401a8038803b00c401c4007801a195400380138b5e00fc6bb4007801a006c00380f1001a002c00d80d5067e02a2003c00d003601040f58013007a00ac39584d30caa014400580d51136259c18582e10586183430b82c9000e0a740a88027075e00745d68e8506d20cac02e80c30b06509c11740478b3a4acc0734041801a134c0d083730026006c44d82c90269004e01e82f3001a006c39584d3001603540f281cd147a0dcc023886101ca0bbc0958027048a0104041801303de034a023c00d03c200d4006801b0e5600e4020c02b01860174006801b0caa014400580d5004e14ac02082c30f4e1f1c04d8fdb0105010600580d5004e14ac01580c300ba003432a805100360bbc12280410b3a30bc3c6807913ae01ca020c0bb004d00f61798655001a014400d872b09a6002c30586150c320bbc122824f04a200f406280d924b2079451e80e906e6473c47482f701ca011c02094e0808f009c06a80d30196040c0238c2f0eea0344296403d8c32003400d872b085a0bba016c265007900360158063004e0134006802d00a6021403780a70742138400580d50a5618c402785f905864bf4175876505e61f34956400d809a014c016800b01aa009c2db800d014a0e84a8c89e9016e1e3401187390e8a03345ba9205059a46d2006c0270016035429584e10f2e016405580230166108c006824523a602c2006c4e10bba0bb417782f3058625f4318800c80b31e5c2ee84290c5e025c3e3878b0f4e4eeca64402d812600b40b8805300160354013852b009a009c270800d0c620b1402787970b6e165c44487c701561d7c01192090165013e05383a11cee037421180b90046019a016c171039e013c05481cf00a6002c06a8655004e14ac03a8761005a03c402c809480eb0e847b6949f2a7a02dc0118b7480a700ac026807b00160354013852b074201cc1628053004601c4068842328861cec39c874511ca4812029c0e100f201746a7402980f601c406880de80171954108800b00521cac015807518a6020c013809101a6032c02980a8812302a401380f1074208d407080b5200a3d3203ac02b001600a40138211012201d205dc09b0b6e020a048c0a90136020ca8c82e3169501d6015800b0052009c108806b81a6032c054853101061df406d80ec805300ac4c1802900161564065801b004e0844035809100a70e8406d805329cd00a600580d30036084401385ad26020b8c19e8075014e029403d8029031e02aa03ac0c30742510c39b875d098e02ec03a8071077201e2076cb4900462d2a075c42301e103a60be881f10b235da01bc03702a5039e05385b700f5026e05a801b0135038e25e800481c302ec03a84df00f1037e21187a881bb18bc46d408183c6020206dc5310c5a072c1d084230f1a530ca3194ec805b014401640d7829a106c49a4097814e01ec371802680d30b2408a40138026320a031c1cf00d100b601682c712e1009e0318096801b0034013403b801a00ea06ac00d17650176006805c808f003402340d3801a2eea068c00d06b5033e0068bee819b003450740cb801a15aa061c00d082102ee0069500817300346eb40b7801a371205ac00d1a9902ce0068d5a8163003464640af801a3052055c00d1abd) (q (ReplayFast.packedGroup 5 0x54c0058125000207dc0088005091e0054a1b85b300560e840098815174213845da4015803a2f52007c0070016054c092800103ee0044002848f17862ebc5418b3f00aa2e94006c5ef0055002e0128b03000e009400081f717022dec0058b75000a123ca1b85b3128e016c5b8400b800e00945c08b1d02a6001424784b5004e2dc2000c007004a000402d8b71000e00142478001004a00745ba8b7b031e2e02000c021001e054c0008007002a002c011800d0056005c541821508462a042b38740801b001c2d6801f0056085421180170e821d2c0068b668017001c2d68005091e002c00d802b084648f400b87410e962e8c006c7050051002e006800a8047005401585ad042a108c3a387410e961cf4382948f005208642ab8ad9067a510c5db4015800e29bc00d801f0056005c5918b1b165208545068b268003001c00780010036007c0a98005091e00bca6d87430eda00b402d87470d0e1d042ee800b0012192c01885e10bce16cc1528397071a3a1c01181312a2215f4019954f002a2e8a019c007000a123c5938449163500c6003805b02a600bc0188b1f16461b9c5964031800e001424794db0e961c1401882c5291e150c97180450c622e42018c545067e523c58d402d800e006c002848f1742143c02b8bb4800300041628a6e8003001c002848f02a600bca6d874b0e0a0b3c02d80070016009409980050012192c53c8a6f14fe01140a185430a4e00048674029a91e53047b9401d815a001a007c007015a001c02d8149001e017c0038005091e0074a0987430eda00a460b8bde805354bc58a401d801e02845f2400f95162a5c549952f153d002e00580250116001c014845f00160094099801902a602b400e8003001e43b454085610abe439c8778e95006605545f990c8803b006400583b3003900a6003800b00b629e200ec0990481002e00e80070016003c74d401d800e193c31d800f17ca001c007802517c6001c0078153003a2f2a005c007005a02b4005831f0052489473e402d801e001a005c00706360c7c1498029003e02b4026802d03920afc98f800a805b0c6c18f8293003e0b2c014c00700b6054c4418b0511062bec012801d1605009e5eb802a803f007c025400d800e001432594bd14f900260128655001204cc00680370cd9003604380068013196401280090e2620048f788408013001c32c805b0c0e193c4f0802b000a12fc27f802509ee1af4337800d004e1a740ac866d2906527403e93850011009e003805b000a12fc27f86bd0376019418883150b8e01f4354827f07364d4437283e308d202f4993836f06ea0c842ae8c4707ea1afa012c0e3000d) (ReplayFast.packedGroup 3 0x28019000e0074005801b0012004c000800d000648c40a94003803a123c00b80150c66504c0078741073a471c3a6800308d615943e080108013001c009801d0016306c0044007803a12fc003401da3d2001a00dc4bd000d00060008b4a802f00046404015800227b2009c001169d00460008c86801f0004634400d80022d22005c4b7000d00260008b5a800b0b64000c00700020014004848f004a054c0fb800b001e2f345ae8b6f024a00740068b62801f002c53a8001050d002e00081f7076a002c007801314da50dc2d482b7296a16cc12280111a8e0efa008c007002600040fb801114fd004e003801d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39851 : (runProg 6 (evenMask 217) (s39851,get4 s39851 0) p39851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h76 h84 h90 h91 h100 h104 h109 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s39851 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4035 u76 76) u117 117),(R Z6594 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R Z4824 u29 29) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2059 104),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2951 121),(R Z5839 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z194,(R (R Z4221 u22 22) u109 109),Z6866,Z194⟩,⟨(R u7 Z1139 7),(R (R (R Z4916 u14 14) u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,(R (R Z5438 u32 32) u91 91),Z2233,Z2233⟩,⟨Z3327,Z6046,Z3327,Z3327⟩⟩,⟨⟨Z387,Z4554,Z7195,Z387⟩,⟨Z1582,(R (R (R Z5062 u20 20) u22 22) u84 84),Z1582,Z1582⟩,⟨(R Z2449 u109 109),(R (R Z5576 u29 29) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3563,Z6248,Z3563,Z3563⟩⟩,⟨⟨Z637,(R Z4707 u127 127),(R Z7676 u116 116),Z637⟩,⟨(R u100 Z1799 100),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2664 u116 116),(R Z5763 u109 109),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,Z6416,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4082 u14 14),(R Z6646 u116 116),(R u65 Z23 65)⟩,⟨Z897,(R Z4857 u76 76),Z897,Z897⟩,⟨(R u57 Z2086 57),(R (R Z5273 u22 22) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5862 u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,(R Z4331 u91 91),Z6895,Z291⟩,⟨(R u71 Z1175 71),(R (R Z4955 u14 14) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,(R (R Z5480 u91 91) u127 127),Z2258,Z2258⟩,⟨Z3376,Z6090,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z450 26),(R Z4591 u109 109),Z7261,(R u26 Z450 26)⟩,⟨Z1659,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z1659,Z1659⟩,⟨(R u104 Z2495 104),(R (R Z5617 u32 32) u109 109),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3641,Z6296,Z3641,Z3641⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4738 u14 14) u32 32) u76 76),(R (R Z7757 u28 28) u116 116),(R Z701 u94 94)⟩,⟨Z1879,(R (R Z5172 u20 20) u84 84),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5782 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3829,(R Z6454 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z6702 u116 116),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4876 u76 76) u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2151,(R (R Z5289 u22 22) u109 109),Z2151,Z2151⟩,⟨Z3071,Z5972,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4406 u29 29) u117 117),Z7024,(R u71 Z318 71)⟩,⟨(R Z1233 u84 84),(R (R Z4984 u14 14) u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2291 u76 76),(R (R Z5504 u91 91) u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3428,Z6136,Z3428,Z3428⟩⟩,⟨⟨Z500,(R Z4628 u109 109),Z7407,Z500⟩,⟨Z1730,(R (R (R Z5112 u20 20) u29 29) u84 84),Z1730,Z1730⟩,⟨Z2560,(R (R Z5642 u32 32) u127 127),Z2560,Z2560⟩,⟨Z3707,Z6328,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1951 104),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2837,(R Z5798 u117 117),Z2837,Z2837⟩,⟨Z3875,Z6510,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u20 20) u84 84),(R Z6762 u116 116),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z4894 u76 76) u117 117),Z1106,Z1106⟩,⟨Z2191,(R (R Z5308 u22 22) u117 117),Z2191,Z2191⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6008,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4462 u32 32),Z7124,(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5031 u14 14) u109 109),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2404,(R (R Z5538 u29 29) u117 117),Z2404,Z2404⟩,⟨Z3498,(R Z6196 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z553,(R Z4659 u117 117),Z7584,Z553⟩,⟨(R u100 Z1754 100),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,(R Z5725 u109 109),Z2623,Z2623⟩,⟨Z3737,Z6374,Z3737,Z3737⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4778 u22 22) u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1993 7),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z5819 u109 109) u117 117),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R (R Z3990 u76 76) u91 91),(R Z6554 u28 28),(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4043 u76 76),Z6608,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5258 u22 22),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2955 121),(R Z5843 u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4226 u22 22),Z6882,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4920 u14 14) u20 20) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2239,(R (R Z5460 u91 91) u117 117),Z2239,Z2239⟩,⟨Z3337,Z6054,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),(R Z4559 u109 109),Z7212,(R u65 Z415 65)⟩,⟨(R Z1603 u127 127),(R (R (R Z5066 u20 20) u22 22) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5581 u29 29) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3574,(R Z6256 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z651 u109 109),(R Z4714 u117 117),(R Z7738 u28 28),(R Z651 u109 109)⟩,⟨(R u100 Z1846 100),(R (R Z5160 u20 20) u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2671,(R (R Z5767 u109 109) u127 127),Z2671,Z2671⟩,⟨Z3801,Z6424,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4092 u14 14) u109 109),Z6658,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4862 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z5277 u22 22) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z5867 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4344 u91 91),Z6900,Z295⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R (R Z4965 u14 14) u91 91) u127 127),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2267 u36 36),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3385,Z6100,Z3385,Z3385⟩⟩,⟨⟨(R Z462 u14 14),Z4602,Z7279,(R Z462 u14 14)⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),(R Z5623 u32 32),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6304,Z3647,Z3647⟩⟩,⟨⟨Z705,(R (R Z4745 u14 14) u76 76),(R (R Z7768 u28 28) u116 116),Z705⟩,⟨Z1897,(R (R Z5176 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z5786,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3837,Z6468,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4137 u20 20) u32 32) u84 84),(R Z6712 u116 116),(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5293 u22 22),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z5980,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4418 u29 29) u127 127),(R Z7043 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z4990 u14 14) u32 32) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5508 u91 91) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z6154,Z3437,Z3437⟩⟩,⟨⟨Z515,(R (R Z4635 u109 109) u117 117),(R Z7449 u28 28),Z515⟩,⟨(R Z1735 u36 36),(R (R (R Z5117 u20 20) u32 32) u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5648 u32 32) u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3713,(R Z6342 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1955,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1955,Z1955⟩,⟨Z2848,(R Z5803 u117 117),Z2848,Z2848⟩,⟨Z3883,Z6522,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4178 u20 20) u84 84),(R Z6808 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R (R Z4902 u76 76) u127 127),Z1115,Z1115⟩,⟨Z2207,(R (R (R Z5418 u29 29) u32 32) u91 91),Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),Z6020,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4513,(R Z7133 u28 28),(R u7 Z340 7)⟩,⟨(R Z1495 u94 94),(R Z5036 u14 14),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2408,(R Z5552 u29 29),Z2408,Z2408⟩,⟨Z3505,Z6206,Z3505,Z3505⟩⟩,⟨⟨Z561,(R Z4670 u127 127),(R Z7591 u28 28),Z561⟩,⟨Z1763,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1763,Z1763⟩,⟨Z2635,Z5741,Z2635,Z2635⟩,⟨Z3756,Z6386,Z3756,Z3756⟩⟩,⟨⟨Z798,(R (R Z4782 u22 22) u76 76),Z798,Z798⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5229 u22 22) u29 29),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2907 104),(R (R Z5824 u109 109) u117 117),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z3998 u32 32) u76 76),(R (R Z6564 u28 28) u116 116),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4051 u14 14) u20 20) u84 84),(R Z6622 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2071 104),(R (R Z5264 u22 22) u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2959 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4239 u22 22) u117 117),Z6887,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z4927 u14 14) u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,(R (R Z5465 u91 91) u109 109),Z2243,Z2243⟩,⟨Z3352,(R Z6062 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R Z4575 u117 117),Z7234,(R u65 Z424 65)⟩,⟨Z1638,(R (R (R Z5070 u20 20) u22 22) u84 84),Z1638,Z1638⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5606 u32 32),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,Z6268,Z3609,Z3609⟩⟩,⟨⟨Z683,(R (R Z4719 u117 117) u127 127),(R Z7744 u28 28),Z683⟩,⟨(R u100 Z1853 100),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z5772,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3808,Z6436,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4105 u14 14) u117 117),(R Z6668 u116 116),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z4866 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2117 121),(R (R Z5281 u22 22) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z5872 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4362 u91 91),Z6940,(R u7 Z306 7)⟩,⟨Z1212,(R (R Z4970 u14 14) u29 29),Z1212,Z1212⟩,⟨Z2271,(R (R Z5490 u91 91) u117 117),Z2271,Z2271⟩,⟨Z3412,Z6112,Z3412,Z3412⟩⟩,⟨⟨(R Z488 u76 76),(R Z4608 u117 117),(R Z7290 u116 116),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z5104 u20 20) u29 29) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R (R Z5629 u32 32) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,(R Z6312 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4750 u14 14) u76 76) u127 127),Z7841,(R u7 Z714 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5180 u20 20) u84 84),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2821 u117 117),(R Z5790 u109 109),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3859,(R Z6486 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4145 u20 20) u84 84),Z6733,(R u65 Z63 65)⟩,⟨Z1054,(R Z4886 u76 76),Z1054,Z1054⟩,⟨Z2177,(R (R Z5297 u22 22) u127 127),Z2177,Z2177⟩,⟨(R Z3120 u128 128),(R Z5990 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4438 u32 32) u109 109),(R Z7072 u28 28),(R u71 Z327 71)⟩,⟨Z1358,(R Z5016 u14 14),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R (R (R Z5513 u29 29) u32 32) u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z6168,Z3445,Z3445⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4642 u109 109),Z7476,(R (R Z540 u76 76) u91 91)⟩,⟨Z1743,(R (R (R Z5121 u20 20) u32 32) u84 84),Z1743,Z1743⟩,⟨(R Z2608 u116 116),(R (R Z5652 u32 32) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3719,Z6352,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4769 u22 22) u76 76) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1962 104),(R (R Z5212 u22 22) u91 91),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z5809,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z3974 u14 14) u76 76),Z6532,(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4185 u20 20) u84 84) u127 127),(R Z6829 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R (R Z4907 u14 14) u20 20) u29 29) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2219,(R (R Z5428 u29 29) u91 91),Z2219,Z2219⟩,⟨Z3319,Z6028,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),Z4527,Z7148,(R u71 Z363 71)⟩,⟨Z1499,(R Z5049 u14 14),Z1499,Z1499⟩,⟨Z2418,(R (R (R Z5562 u29 29) u109 109) u117 117),Z2418,Z2418⟩,⟨Z3521,Z6220,Z3521,Z3521⟩⟩,⟨⟨Z599,Z4683,(R Z7596 u28 28),Z599⟩,⟨(R Z1788 u36 36),(R (R Z5148 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,(R Z5753 u109 109),Z2656,Z2656⟩,⟨Z3762,Z6398,Z3762,Z3762⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4805 u76 76) u91 91) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2016 71),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4014 u76 76),Z6572,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4069 u14 14) u32 32),Z6632,(R u65 Z19 65)⟩,⟨Z864,(R Z4849 u76 76),Z864,Z864⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5268 u22 22),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z2963 121),(R Z5856 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4248 u22 22),(R Z6891 u28 28),(R Z270 u22 22)⟩,⟨(R u71 Z1169 71),(R (R Z4931 u14 14) u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R Z5471 u91 91),Z2249,Z2249⟩,⟨Z3359,Z6074,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R Z7253 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R (R Z5089 u20 20) u32 32) u84 84) u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u104 Z2485 104),(R (R Z5613 u32 32) u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3620,(R Z6286 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z691,(R Z4731 u127 127),(R (R Z7752 u28 28) u116 116),Z691⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2735,Z5777,Z2735,Z2735⟩,⟨Z3825,Z6446,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R Z4112 u14 14),Z6692,Z35⟩,⟨Z943,(R Z4870 u76 76),Z943,Z943⟩,⟨(R Z2131 u109 109),(R (R Z5285 u22 22) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3046 121),Z5960,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4371 u29 29) u32 32),(R Z7000 u28 28),(R u7 Z314 7)⟩,⟨Z1224,(R (R Z4977 u14 14) u29 29),Z1224,Z1224⟩,⟨(R u100 Z2279 100),(R (R Z5498 u91 91) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3422,Z6126,Z3422,Z3422⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4619 u127 127),Z7337,(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5108 u20 20) u29 29) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R Z5634 u32 32) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z6320,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4755 u20 20) u32 32) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5184 u20 20) u84 84),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2828,(R Z5794 u109 109),Z2828,Z2828⟩,⟨Z3863,Z6500,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4154 u20 20) u84 84),(R Z6754 u28 28),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),(R (R Z4890 u76 76) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2186,(R Z5304 u22 22),Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z5998,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4448 u32 32),Z7103,(R u71 Z331 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5022 u14 14),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2394 126),(R (R Z5518 u29 29) u32 32),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z6188,Z3471,Z3471⟩⟩,⟨⟨Z547,(R (R Z4647 u109 109) u127 127),(R Z7527 u28 28),Z547⟩,⟨(R u100 Z1750 100),(R (R (R Z5125 u20 20) u32 32) u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z5711,Z2613,Z2613⟩,⟨Z3729,(R Z6362 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z776,(R (R Z4774 u22 22) u76 76),Z776,Z776⟩,⟨Z1975,(R (R (R Z5218 u22 22) u91 91) u117 117),Z1975,Z1975⟩,⟨(R Z2876 u127 127),(R Z5815 u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z6542 u28 28),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4200 u22 22) u29 29),(R Z6845 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z1129,(R (R (R Z4912 u14 14) u20 20) u84 84),Z1129,Z1129⟩,⟨Z2224,(R (R Z5434 u32 32) u91 91),Z2224,Z2224⟩,⟨Z3323,Z6038,Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4539 u117 117),(R Z7168 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5054 u14 14),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2427,(R (R Z5571 u29 29) u127 127),Z2427,Z2427⟩,⟨Z3546,Z6232,Z3546,Z3546⟩⟩,⟨⟨(R Z625 u29 29),(R Z4696 u117 117),(R Z7630 u116 116),(R Z625 u29 29)⟩,⟨(R u100 Z1793 100),(R (R Z5152 u20 20) u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2660 u116 116),Z5759,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,Z6406,Z3778,Z3778⟩⟩,⟨⟨Z811,(R (R Z4817 u29 29) u76 76),Z811,Z811⟩,⟨(R u71 Z2022 71),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4023 u76 76),Z6586,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4036 u76 76) u117 117),(R Z6596 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4825 u29 29) u76 76) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5244 u22 22) u32 32),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u121 Z2952 121),Z5840,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4222 u22 22) u109 109),Z6878,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z4917 u14 14) u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2236,(R (R (R Z5439 u32 32) u91 91) u117 117),Z2236,Z2236⟩,⟨Z3328,Z6048,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),Z4555,Z7198,(R u1 Z389 1)⟩,⟨(R Z1600 u91 91),(R (R (R Z5063 u20 20) u22 22) u84 84),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5577 u29 29) u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3564,Z6250,Z3564,Z3564⟩⟩,⟨⟨(R Z647 u109 109),(R Z4708 u127 127),(R Z7693 u28 28),(R Z647 u109 109)⟩,⟨Z1805,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1805,Z1805⟩,⟨Z2665,(R (R Z5764 u109 109) u117 117),Z2665,Z2665⟩,⟨Z3794,Z6418,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4084 u14 14),(R Z6648 u116 116),(R u65 Z24 65)⟩,⟨Z909,(R (R Z4858 u76 76) u127 127),Z909,Z909⟩,⟨(R u57 Z2089 57),(R Z5274 u22 22),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z5864 u117 117),Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4334 u91 91),Z6897,Z292⟩,⟨Z1177,(R (R (R Z4958 u14 14) u91 91) u109 109),Z1177,Z1177⟩,⟨Z2261,(R (R Z5481 u91 91) u109 109),Z2261,Z2261⟩,⟨Z3378,Z6092,Z3378,Z3378⟩⟩,⟨⟨(R u26 Z454 26),Z4595,Z7268,(R u26 Z454 26)⟩,⟨(R u1 Z1663 1),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2498 104),(R Z5618 u32 32),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3642,Z6298,Z3642,Z3642⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4742 u14 14) u76 76),(R Z7763 u28 28),(R Z702 u94 94)⟩,⟨Z1885,(R (R Z5173 u20 20) u84 84),Z1885,Z1885⟩,⟨(R Z2745 u61 61),(R Z5783 u117 117),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,(R Z6456 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z6704 u116 116),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R (R Z4877 u76 76) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5290 u22 22) u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z5974,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4408 u29 29) u117 117),(R Z7025 u116 116),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z4985 u14 14) u32 32),Z1235,Z1235⟩,⟨Z2310,(R (R (R Z5505 u91 91) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3430,Z6142,Z3430,Z3430⟩⟩,⟨⟨Z503,(R Z4630 u109 109),(R Z7413 u28 28),Z503⟩,⟨Z1732,(R (R (R Z5113 u20 20) u29 29) u84 84),Z1732,Z1732⟩,⟨Z2564,(R (R Z5643 u32 32) u117 117),Z2564,Z2564⟩,⟨Z3708,Z6334,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1952 104),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2838,Z5799,Z2838,Z2838⟩,⟨Z3880,Z6512,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4171 u20 20) u84 84),(R Z6783 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z4895 u76 76),Z1108,Z1108⟩,⟨Z2194,(R (R (R Z5309 u22 22) u117 117) u127 127),Z2194,Z2194⟩,⟨Z3231,Z6014,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z336 7),(R Z4463 u32 32),(R Z7128 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5032 u14 14) u109 109) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2405,(R Z5544 u29 29),Z2405,Z2405⟩,⟨Z3500,Z6200,Z3500,Z3500⟩⟩,⟨⟨Z555,Z4664,(R Z7588 u28 28),Z555⟩,⟨Z1755,(R (R Z5141 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2629,(R Z5726 u109 109),Z2629,Z2629⟩,⟨Z3738,Z6376,Z3738,Z3738⟩⟩,⟨⟨Z787,(R (R Z4779 u22 22) u76 76),Z787,Z787⟩,⟨(R u7 Z1995 7),(R (R Z5225 u22 22) u29 29),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5820 u109 109),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z3992 u76 76) u91 91),(R Z6558 u28 28),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u76 76) u127 127),Z6614,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z4831 u32 32) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5259 u22 22),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z2956 121),(R Z5846 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4228 u22 22),Z6884,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,(R Z5461 u91 91),Z2240,Z2240⟩,⟨Z3339,Z6056,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R Z7217 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5067 u20 20) u22 22) u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2454,(R (R (R Z5583 u29 29) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3575,Z6260,Z3575,Z3575⟩⟩,⟨⟨Z679,(R Z4715 u117 117),(R (R Z7739 u28 28) u116 116),Z679⟩,⟨(R u100 Z1848 100),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2677,Z5768,Z2677,Z2677⟩,⟨Z3803,Z6426,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4096 u14 14),Z6660,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4863 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R Z5278 u22 22),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3022 57),(R Z5868 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R Z4350 u91 91),Z6911,Z296⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z4966 u14 14) u29 29) u32 32),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2268 u36 36),(R (R Z5485 u91 91) u109 109),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3386,Z6102,Z3386,Z3386⟩⟩,⟨⟨Z473,Z4603,Z7287,Z473⟩,⟨(R u65 Z1689 65),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R (R Z5625 u32 32) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6306,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4746 u14 14) u76 76),(R Z7830 u116 116),(R u7 Z707 7)⟩,⟨(R Z1919 u109 109),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2815 126),(R Z5787 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,Z6472,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4138 u20 20) u32 32) u84 84),Z6713,(R u1 Z44 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z4883 u76 76),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2164,(R (R Z5294 u22 22) u117 117),Z2164,Z2164⟩,⟨Z3107,Z5984,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4419 u29 29) u127 127),Z7049,(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5008 u14 14) u117 117),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5510 u29 29) u32 32),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,Z6160,Z3439,Z3439⟩⟩,⟨⟨Z517,(R (R Z4636 u109 109) u117 117),(R Z7450 u28 28),Z517⟩,⟨(R Z1736 u36 36),(R (R (R Z5118 u20 20) u32 32) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z5649 u32 32) u117 117) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3715,Z6346,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,(R (R (R Z5208 u22 22) u29 29) u91 91),Z1957,Z1957⟩,⟨Z2850,Z5804,Z2850,Z2850⟩,⟨Z3884,Z6524,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4182 u20 20) u84 84),Z6814,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R (R Z4903 u76 76) u127 127),Z1118,Z1118⟩,⟨Z2210,(R (R (R Z5423 u29 29) u91 91) u109 109),Z2210,Z2210⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6022 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4515,(R Z7134 u28 28),(R u7 Z342 7)⟩,⟨(R Z1496 u94 94),(R (R Z5038 u14 14) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2409,(R (R Z5558 u29 29) u127 127),Z2409,Z2409⟩,⟨Z3506,Z6208,Z3506,Z3506⟩⟩,⟨⟨Z564,(R Z4671 u127 127),(R Z7593 u28 28),Z564⟩,⟨Z1765,(R (R Z5145 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2651,(R Z5748 u117 117),Z2651,Z2651⟩,⟨Z3758,Z6390,Z3758,Z3758⟩⟩,⟨⟨Z799,(R (R (R Z4783 u22 22) u76 76) u127 127),Z799,Z799⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R (R Z5231 u22 22) u29 29) u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u104 Z2914 104),(R Z5825 u109 109),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z3999 u32 32) u76 76),(R Z6566 u28 28),(R (R Z3999 u32 32) u76 76),(R (R Z3999 u32 32) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4052 u14 14) u20 20) u84 84),Z6626,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4835 u32 32) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2072 104),(R Z5265 u22 22),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2960 121),Z5850,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R Z4243 u22 22),Z6888,Z247⟩,⟨(R u71 Z1163 71),(R (R Z4928 u14 14) u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,(R Z5468 u91 91),Z2245,Z2245⟩,⟨Z3353,Z6066,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),Z4580,(R Z7238 u28 28),(R u65 Z427 65)⟩,⟨Z1640,(R (R (R Z5071 u20 20) u22 22) u84 84),Z1640,Z1640⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5608 u32 32),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3610,Z6272,Z3610,Z3610⟩⟩,⟨⟨Z685,Z4723,(R Z7745 u28 28),Z685⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z5773 u127 127),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3821,Z6440,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4107 u14 14) u117 117),Z6670,(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4867 u76 76) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2119 121),(R Z5282 u22 22),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z5954,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4365 u91 91) u127 127),(R Z6961 u28 28),(R u7 Z308 7)⟩,⟨Z1217,(R (R (R Z4971 u14 14) u29 29) u109 109),Z1217,Z1217⟩,⟨(R u100 Z2273 100),(R Z5491 u91 91),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3413,Z6114,Z3413,Z3413⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4614,Z7291,(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R (R (R Z5105 u20 20) u29 29) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2524 57),(R (R Z5630 u32 32) u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,Z6314,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4751 u20 20) u22 22) u76 76) u84 84),(R Z7852 u116 116),(R u7 Z716 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5181 u20 20) u84 84),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2825,(R Z5791 u109 109),Z2825,Z2825⟩,⟨Z3860,Z6492,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4147 u20 20) u84 84),(R Z6738 u28 28),(R u65 Z64 65)⟩,⟨Z1070,(R Z4887 u76 76),Z1070,Z1070⟩,⟨Z2180,(R Z5301 u22 22),Z2180,Z2180⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z5992 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4439 u32 32) u109 109),Z7078,(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R (R Z5017 u14 14) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z5514 u29 29) u32 32),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6172,Z3446,Z3446⟩⟩,⟨⟨(R Z541 u76 76),(R Z4643 u109 109),(R Z7484 u116 116),(R Z541 u76 76)⟩,⟨Z1744,(R (R (R Z5122 u20 20) u32 32) u84 84),Z1744,Z1744⟩,⟨(R Z2610 u116 116),Z5708,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3722,Z6354,Z3722,Z3722⟩⟩,⟨⟨Z754,(R (R (R Z4770 u22 22) u29 29) u76 76),Z754,Z754⟩,⟨(R u104 Z1963 104),(R (R Z5213 u22 22) u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5810 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z6534 u28 28),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4186 u20 20) u84 84) u127 127),Z6835,Z141⟩,⟨(R Z1126 u94 94),(R (R (R (R Z4908 u14 14) u20 20) u32 32) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2220,(R (R (R Z5430 u29 29) u91 91) u127 127),Z2220,Z2220⟩,⟨Z3320,Z6030,Z3320,Z3320⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4531,Z7155,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1553,(R (R Z5051 u14 14) u117 117),Z1553,Z1553⟩,⟨Z2420,(R (R Z5563 u29 29) u109 109),Z2420,Z2420⟩,⟨Z3522,Z6224,Z3522,Z3522⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4691 u127 127),Z7601,(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1789 u36 36),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2657,Z5754,Z2657,Z2657⟩,⟨Z3763,Z6400,Z3763,Z3763⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4812 u76 76) u91 91) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2018 71),(R (R Z5236 u22 22) u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z5829 u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4018 u76 76) u109 109),Z6574,(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4071 u14 14) u32 32),Z6638,(R u65 Z20 65)⟩,⟨(R u26 Z873 26),(R Z4852 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u104 Z2076 104),(R (R Z5269 u22 22) u109 109),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2964 121),(R Z5858 u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,(R (R Z4249 u22 22) u127 127),Z6892,Z287⟩,⟨(R u71 Z1171 71),(R (R Z4934 u14 14) u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2252,(R (R Z5472 u91 91) u127 127),Z2252,Z2252⟩,⟨Z3372,Z6076,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4586 u127 127),(R Z7254 u28 28),Z436⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5091 u20 20) u84 84) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2487,(R Z5614 u32 32),Z2487,Z2487⟩,⟨Z3632,(R Z6288 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z693,(R (R (R (R Z4733 u14 14) u20 20) u76 76) u84 84),(R Z7753 u28 28),Z693⟩,⟨Z1871,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5778 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3826,Z6448,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4115 u14 14),(R Z6694 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4872 u76 76) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2136,(R (R Z5286 u22 22) u109 109),Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z5964,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4390 u29 29) u109 109),Z7003,(R u7 Z315 7)⟩,⟨Z1228,(R (R Z4981 u14 14) u32 32),Z1228,Z1228⟩,⟨Z2280,(R Z5501 u91 91),Z2280,Z2280⟩,⟨Z3424,Z6128,Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z4623 u109 109),Z7349,Z493⟩,⟨(R u65 Z1704 65),(R (R (R Z5109 u20 20) u29 29) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z5638 u32 32),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z6322,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5185 u20 20) u84 84),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2829,(R (R Z5795 u109 109) u127 127),Z2829,Z2829⟩,⟨Z3864,Z6502,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4162 u20 20) u84 84),Z6757,(R u65 Z68 65)⟩,⟨(R Z1075 u117 117),(R Z4891 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2187,(R Z5305 u22 22),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6002,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4450 u32 32),Z7104,(R u71 Z332 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5023 u14 14),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2396 u109 109),(R (R Z5519 u29 29) u32 32),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3472,Z6190,Z3472,Z3472⟩⟩,⟨⟨Z548,(R (R Z4648 u109 109) u127 127),Z7554,Z548⟩,⟨(R u100 Z1751 100),(R (R (R (R Z5126 u20 20) u32 32) u84 84) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2617,Z5715,Z2617,Z2617⟩,⟨Z3732,Z6366,Z3732,Z3732⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4775 u22 22) u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1977,(R (R Z5219 u22 22) u91 91),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5816 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z6544 u28 28),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4203 u22 22) u32 32),(R (R Z6846 u28 28) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z4913 u14 14) u20 20) u84 84) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2225,(R (R (R Z5435 u32 32) u91 91) u109 109),Z2225,Z2225⟩,⟨Z3324,Z6040,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z368 71),Z4543,Z7171,(R u71 Z368 71)⟩,⟨(R Z1578 u32 32),(R (R (R (R Z5058 u20 20) u22 22) u84 84) u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2432,(R Z5572 u29 29),Z2432,Z2432⟩,⟨Z3547,Z6236,Z3547,Z3547⟩⟩,⟨⟨Z626,Z4700,Z7631,Z626⟩,⟨(R u100 Z1794 100),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2661 u116 116),(R Z5760 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,Z6408,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4819 u29 29) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2023 71),(R (R Z5240 u22 22) u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4028 u76 76),Z6588,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4040 u76 76),Z6600,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z4828 u32 32) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5245 u22 22) u32 32),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u121 Z2953 121),Z5841,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4223 u22 22) u109 109),(R Z6879 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4918 u14 14) u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2237,(R (R Z5441 u32 32) u91 91),Z2237,Z2237⟩,⟨Z3333,Z6050,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),Z4556,(R Z7200 u116 116),(R u1 Z392 1)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5064 u20 20) u22 22) u84 84),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5578 u29 29),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3570,Z6252,Z3570,Z3570⟩⟩,⟨⟨(R Z649 u109 109),(R Z4711 u117 117),(R (R Z7695 u28 28) u116 116),(R Z649 u109 109)⟩,⟨Z1817,(R (R Z5158 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2667,(R Z5765 u109 109),Z2667,Z2667⟩,⟨Z3799,Z6420,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4088 u14 14),Z6650,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4859 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z5275 u22 22),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),(R (R Z5865 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,(R Z4342 u91 91),Z6898,Z293⟩,⟨Z1182,(R (R (R Z4962 u14 14) u91 91) u117 117),Z1182,Z1182⟩,⟨(R Z2264 u36 36),(R (R Z5482 u91 91) u109 109),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3382,(R Z6094 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z456 26),Z4596,Z7274,(R u26 Z456 26)⟩,⟨(R u1 Z1666 1),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),(R Z5619 u32 32),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,Z6300,Z3644,Z3644⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4743 u14 14) u76 76) u109 109),(R (R Z7764 u28 28) u116 116),(R Z703 u94 94)⟩,⟨Z1893,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1893,Z1893⟩,⟨(R u126 Z2809 126),(R Z5784 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3833,Z6460,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4133 u20 20) u29 29) u84 84),Z6708,(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5291 u22 22) u109 109) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z5976,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4411 u29 29),Z7026,(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2313,(R Z5506 u91 91),Z2313,Z2313⟩,⟨Z3433,Z6144,Z3433,Z3433⟩⟩,⟨⟨Z509,(R Z4632 u109 109),Z7419,Z509⟩,⟨(R Z1733 u36 36),(R (R (R (R Z5114 u20 20) u29 29) u84 84) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2576,(R Z5644 u32 32),Z2576,Z2576⟩,⟨Z3710,Z6336,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1953 104),(R (R Z5190 u20 20) u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2839,Z5800,Z2839,Z2839⟩,⟨Z3881,Z6518,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4172 u20 20) u84 84),Z6789,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z4897 u76 76) u127 127),Z1112,Z1112⟩,⟨Z2196,(R Z5310 u22 22),Z2196,Z2196⟩,⟨(R (R Z3232 u61 61) u64 64),Z6016,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4466 u32 32) u127 127),(R Z7129 u28 28),(R u7 Z337 7)⟩,⟨Z1487,(R (R Z5033 u14 14) u109 109),Z1487,Z1487⟩,⟨Z2406,(R Z5549 u29 29),Z2406,Z2406⟩,⟨Z3501,Z6202,Z3501,Z3501⟩⟩,⟨⟨Z557,Z4667,(R Z7589 u28 28),Z557⟩,⟨Z1757,(R (R Z5142 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2632,(R Z5730 u109 109),Z2632,Z2632⟩,⟨Z3739,Z6378,Z3739,Z3739⟩⟩,⟨⟨Z788,(R (R (R Z4780 u22 22) u76 76) u117 117),Z788,Z788⟩,⟨(R u7 Z1996 7),(R (R Z5226 u22 22) u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z5821 u109 109),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R Z3994 u29 29) u76 76),(R Z6560 u28 28),(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4049 u14 14) u20 20) u84 84),Z6618,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4832 u32 32) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5260 u22 22) u109 109),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z2957 121),(R Z5847 u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4237 u22 22) u117 117),Z6885,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,(R Z5462 u91 91),Z2241,Z2241⟩,⟨Z3341,Z6058,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),Z4567,Z7223,(R u65 Z421 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5068 u20 20) u22 22) u84 84),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2461,(R (R Z5585 u29 29) u127 127),Z2461,Z2461⟩,⟨Z3579,Z6262,Z3579,Z3579⟩⟩,⟨⟨Z680,(R Z4716 u117 117),(R Z7740 u28 28),Z680⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5162 u20 20) u84 84),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2687 u36 36),Z5769,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3805,Z6428,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4100 u14 14),Z6664,(R u65 Z29 65)⟩,⟨Z917,(R (R Z4864 u76 76) u117 117),Z917,Z917⟩,⟨(R u57 Z2099 57),(R Z5279 u22 22),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3029 57),(R Z5869 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4353 u91 91) u117 117),Z6913,(R u7 Z304 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4968 u14 14) u29 29),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2269,(R (R (R Z5487 u91 91) u109 109) u127 127),Z2269,Z2269⟩,⟨Z3388,Z6104,Z3388,Z3388⟩⟩,⟨⟨Z484,(R Z4606 u117 117),(R Z7288 u116 116),Z484⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R (R Z5626 u32 32) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,Z6308,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4747 u14 14) u76 76) u117 117),Z7831,(R u7 Z710 7)⟩,⟨(R Z1920 u117 117),(R (R Z5178 u20 20) u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R Z5788 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z6480,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4139 u20 20) u32 32) u84 84),Z6727,(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),(R Z4884 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2166,(R Z5295 u22 22),Z2166,Z2166⟩,⟨(R (R Z3118 u116 116) u128 128),Z5986,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4420 u29 29) u127 127),Z7050,(R u71 Z325 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5012 u14 14),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5511 u29 29) u32 32),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z6162 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z518,(R Z4638 u109 109),(R (R Z7451 u28 28) u116 116),Z518⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5119 u20 20) u32 32) u84 84) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5650 u32 32),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,Z6348,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1959,(R (R (R Z5209 u22 22) u32 32) u91 91),Z1959,Z1959⟩,⟨Z2857,Z5805,Z2857,Z2857⟩,⟨Z3885,(R Z6526 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4183 u20 20) u84 84),Z6815,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R (R (R (R Z4904 u14 14) u20 20) u22 22) u84 84),Z1121,Z1121⟩,⟨Z2212,(R (R Z5426 u29 29) u91 91),Z2212,Z2212⟩,⟨Z3317,(R Z6024 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z4522 u109 109),(R (R Z7135 u28 28) u116 116),(R u71 Z361 71)⟩,⟨(R Z1497 u94 94),(R (R Z5046 u14 14) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2413,(R (R Z5559 u29 29) u109 109),Z2413,Z2413⟩,⟨Z3517,Z6212,Z3517,Z3517⟩⟩,⟨⟨(R Z569 u28 28),(R Z4679 u117 117),(R Z7594 u28 28),(R Z569 u28 28)⟩,⟨Z1782,(R (R Z5146 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2652,Z5750,Z2652,Z2652⟩,⟨Z3759,Z6392,Z3759,Z3759⟩⟩,⟨⟨Z800,(R (R (R Z4800 u32 32) u76 76) u91 91),Z800,Z800⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5232 u22 22) u29 29),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z5826 u109 109),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4007 u76 76),(R Z6568 u28 28),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4056 u14 14) u22 22),Z6628,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z4836 u32 32) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5266 u22 22),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z2961 121),(R Z5851 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4244 u22 22),Z6889,(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1165 71),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,(R (R Z5469 u91 91) u117 117),Z2246,Z2246⟩,⟨Z3355,Z6068,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),Z4582,Z7244,(R u65 Z428 65)⟩,⟨Z1649,(R (R (R (R Z5072 u20 20) u22 22) u84 84) u127 127),Z1649,Z1649⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5609 u32 32) u109 109),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3611,Z6280,Z3611,Z3611⟩⟩,⟨⟨Z687,(R Z4728 u127 127),(R Z7750 u28 28),Z687⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z5775 u117 117),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3823,(R Z6442 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4108 u14 14) u117 117),Z6672,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R Z4868 u76 76) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u121 Z2123 121),(R Z5283 u22 22),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z5956,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4366 u91 91) u127 127),Z6976,(R u7 Z309 7)⟩,⟨Z1222,(R (R Z4973 u14 14) u29 29),Z1222,Z1222⟩,⟨Z2274,(R (R Z5493 u91 91) u127 127),Z2274,Z2274⟩,⟨Z3415,Z6120,Z3415,Z3415⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4616,(R Z7310 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R (R (R Z5106 u20 20) u29 29) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2525 57),(R (R (R Z5631 u32 32) u109 109) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3668,Z6316,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1924,Z1924⟩,⟨Z2826,(R (R Z5792 u109 109) u117 117),Z2826,Z2826⟩,⟨Z3861,(R Z6494 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4150 u20 20) u84 84),Z6744,(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R (R Z4888 u76 76) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2183,(R (R Z5302 u22 22) u127 127),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5994,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4443 u32 32),(R Z7085 u28 28),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5018 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z5515 u29 29) u32 32),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,Z6176,Z3469,Z3469⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4645 u109 109) u127 127),(R Z7491 u28 28),(R (R Z543 u76 76) u91 91)⟩,⟨Z1746,(R (R (R (R Z5123 u20 20) u32 32) u84 84) u117 117),Z1746,Z1746⟩,⟨Z2611,(R Z5709 u109 109),Z2611,Z2611⟩,⟨Z3724,Z6356,Z3724,Z3724⟩⟩,⟨⟨Z758,(R (R (R Z4771 u22 22) u32 32) u76 76),Z758,Z758⟩,⟨(R u104 Z1965 104),(R (R (R Z5214 u22 22) u91 91) u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2874 u117 117),(R Z5812 u117 117),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R Z3976 u14 14) u76 76),(R Z6536 u28 28),(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z6841 u28 28),(R Z162 u20 20)⟩,⟨(R Z1127 u94 94),(R (R (R Z4910 u14 14) u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2221,(R (R Z5432 u32 32) u91 91),Z2221,Z2221⟩,⟨Z3321,Z6032,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z365 71),Z4532,Z7160,(R u71 Z365 71)⟩,⟨Z1571,(R (R Z5052 u14 14) u117 117),Z1571,Z1571⟩,⟨Z2423,(R (R (R Z5565 u29 29) u109 109) u127 127),Z2423,Z2423⟩,⟨Z3524,(R Z6226 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z621 u14 14),(R Z4692 u127 127),Z7615,(R Z621 u14 14)⟩,⟨(R Z1790 u36 36),(R (R Z5150 u20 20) u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2658,Z5755,Z2658,Z2658⟩,⟨Z3775,Z6402,Z3775,Z3775⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4813 u29 29) u32 32) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2019 71),(R (R Z5237 u22 22) u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4019 u76 76) u109 109),Z6576,(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4072 u14 14) u32 32),Z6642,(R u65 Z21 65)⟩,⟨(R u26 Z884 26),(R Z4853 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u104 Z2080 104),(R Z5270 u22 22),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5860,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z288,(R (R Z4251 u22 22) u127 127),Z6893,Z288⟩,⟨(R u71 Z1172 71),(R (R Z4935 u14 14) u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2254,(R (R Z5473 u91 91) u109 109),Z2254,Z2254⟩,⟨Z3373,Z6078,Z3373,Z3373⟩⟩,⟨⟨Z440,(R Z4587 u127 127),(R (R Z7255 u28 28) u116 116),Z440⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5092 u20 20) u84 84) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u104 Z2489 104),(R Z5615 u32 32),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3633,Z6292,Z3633,Z3633⟩⟩,⟨⟨Z696,(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z7755 u28 28),Z696⟩,⟨Z1873,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5779 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3827,Z6450,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u14 14),Z6698,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4874 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2140,(R (R Z5287 u22 22) u109 109),Z2140,Z2140⟩,⟨(R u121 Z3058 121),Z5968,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4391 u29 29) u109 109),Z7005,(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R (R Z4982 u14 14) u32 32),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2282 100),(R (R Z5502 u91 91) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3425,(R Z6130 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z497,(R Z4626 u109 109),(R Z7354 u28 28),Z497⟩,⟨Z1712,(R (R (R Z5110 u20 20) u29 29) u84 84),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R (R Z5639 u32 32) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z6324,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2830,Z5796,Z2830,Z2830⟩,⟨Z3866,Z6506,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4166 u20 20) u84 84),Z6760,(R u65 Z69 65)⟩,⟨Z1103,(R Z4892 u76 76),Z1103,Z1103⟩,⟨Z2188,(R (R Z5306 u22 22) u127 127),Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z6004,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4455 u32 32) u117 117),Z7114,(R u71 Z333 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5025 u14 14) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2401,(R (R (R Z5520 u29 29) u32 32) u127 127),Z2401,Z2401⟩,⟨Z3489,Z6192,Z3489,Z3489⟩⟩,⟨⟨Z550,Z4652,(R Z7568 u28 28),Z550⟩,⟨(R u100 Z1752 100),(R (R Z5138 u20 20) u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,Z5718,Z2619,Z2619⟩,⟨Z3733,Z6368,Z3733,Z3733⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4776 u22 22) u76 76) u109 109),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1990 7),(R (R Z5220 u22 22) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z5817 u109 109),Z2878,Z2878⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z6546 u28 28),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4214 u22 22),(R Z6847 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R (R Z4914 u14 14) u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R (R Z5436 u32 32) u91 91),Z2226,Z2226⟩,⟨Z3325,Z6042,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4544,Z7184,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1579 u29 29),(R (R (R (R Z5059 u20 20) u22 22) u29 29) u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2434,(R (R Z5573 u29 29) u117 117),Z2434,Z2434⟩,⟨Z3548,Z6240,Z3548,Z3548⟩⟩,⟨⟨Z628,Z4702,Z7639,Z628⟩,⟨(R u100 Z1796 100),(R (R Z5154 u20 20) u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2662 u116 116),(R Z5761 u109 109),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3782,(R Z6410 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4820 u29 29) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5241 u22 22) u32 32),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u121 Z2949 121),(R (R Z5836 u109 109) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4030 u76 76),Z6590,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u76 76),Z6602,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R Z4829 u32 32) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z2064 104),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2954 121),(R Z5842 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4224 u22 22) u109 109),Z6880,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4919 u14 14) u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,(R (R (R Z5442 u32 32) u91 91) u127 127),Z2238,Z2238⟩,⟨Z3335,Z6052,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R Z4558 u109 109),Z7211,(R u1 Z398 1)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R (R Z5065 u20 20) u22 22) u84 84) u109 109),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z5580 u29 29) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3572,(R Z6254 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z650 u109 109),(R Z4712 u117 117),Z7701,(R Z650 u109 109)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5159 u20 20) u84 84),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2668,(R Z5766 u109 109),Z2668,Z2668⟩,⟨Z3800,Z6422,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4091 u14 14) u109 109),Z6652,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4861 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R (R Z5276 u22 22) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z5866,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4343 u91 91),(R Z6899 u116 116),Z294⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R Z4963 u14 14) u91 91),(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨(R Z2266 u36 36),(R (R Z5483 u91 91) u109 109),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3384,Z6098,Z3384,Z3384⟩⟩,⟨⟨(R u26 Z460 26),Z4600,Z7275,(R u26 Z460 26)⟩,⟨(R u1 Z1672 1),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R (R Z5621 u32 32) u117 117),Z2507,Z2507⟩,⟨Z3645,Z6302,Z3645,Z3645⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4744 u14 14) u76 76),(R Z7765 u28 28),(R Z704 u94 94)⟩,⟨Z1894,(R (R Z5175 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u126 Z2812 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3835,Z6464,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4136 u20 20) u29 29) u84 84),(R Z6710 u116 116),(R u1 Z42 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z4880 u76 76) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5292 u22 22),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5978,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4415 u29 29),Z7038,(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z4989 u14 14) u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5507 u91 91) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3434,Z6148,Z3434,Z3434⟩⟩,⟨⟨Z514,(R (R Z4633 u109 109) u117 117),(R Z7446 u28 28),Z514⟩,⟨(R Z1734 u36 36),(R (R (R Z5116 u20 20) u32 32) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5647 u32 32) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,Z6340,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1954 104),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2842,(R Z5801 u127 127),Z2842,Z2842⟩,⟨Z3882,Z6520,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z6791 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z4901 u76 76),Z1114,Z1114⟩,⟨Z2198,(R (R Z5312 u22 22) u127 127),Z2198,Z2198⟩,⟨(R (R Z3233 u61 61) u64 64),Z6018,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4467 u32 32) u127 127),(R Z7130 u28 28),(R u7 Z339 7)⟩,⟨Z1490,(R (R (R Z5035 u14 14) u109 109) u127 127),Z1490,Z1490⟩,⟨Z2407,(R (R Z5551 u29 29) u109 109),Z2407,Z2407⟩,⟨Z3503,Z6204,Z3503,Z3503⟩⟩,⟨⟨Z559,Z4668,(R Z7590 u28 28),Z559⟩,⟨Z1758,(R (R Z5143 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2634,Z5736,Z2634,Z2634⟩,⟨Z3754,Z6380,Z3754,Z3754⟩⟩,⟨⟨Z794,(R (R Z4781 u22 22) u76 76),Z794,Z794⟩,⟨(R u7 Z1997 7),(R (R (R Z5227 u22 22) u29 29) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5822 u109 109) u127 127),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z3995 u29 29) u76 76),(R (R Z6562 u28 28) u116 116),(R (R Z3995 u29 29) u76 76),(R (R Z3995 u29 29) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4050 u14 14) u20 20) u84 84),Z6620,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4833 u32 32) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2070 104),(R Z5261 u22 22),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2958 121),(R Z5848 u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4238 u22 22) u117 117),Z6886,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z4926 u14 14) u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R (R Z5463 u91 91) u127 127),Z2242,Z2242⟩,⟨Z3351,Z6060,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z4570,Z7224,(R u65 Z422 65)⟩,⟨Z1637,(R (R (R (R Z5069 u20 20) u22 22) u84 84) u117 117),Z1637,Z1637⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5598 u32 32),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3608,Z6264,Z3608,Z3608⟩⟩,⟨⟨Z682,(R (R Z4718 u117 117) u127 127),(R Z7742 u28 28),Z682⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5163 u20 20) u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2689 u20 20) u36 36),Z5771,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3806,Z6434,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4104 u14 14),(R Z6666 u116 116),(R u65 Z30 65)⟩,⟨Z935,(R Z4865 u76 76),Z935,Z935⟩,⟨(R u121 Z2112 121),(R Z5280 u22 22),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4355 u91 91) u117 117),Z6926,(R u7 Z305 7)⟩,⟨Z1210,(R (R Z4969 u14 14) u29 29),Z1210,Z1210⟩,⟨(R u100 Z2270 100),(R Z5489 u91 91),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3390,Z6108,Z3390,Z3390⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4607 u117 117),Z7289,(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5102 u20 20) u29 29) u32 32) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,(R Z6310 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4749 u14 14) u76 76),(R Z7840 u116 116),(R u7 Z713 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R Z5789 u109 109),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,Z6484,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4140 u20 20) u32 32) u84 84),Z6731,(R u65 Z62 65)⟩,⟨Z1051,(R (R Z4885 u76 76) u117 117),Z1051,Z1051⟩,⟨Z2175,(R Z5296 u22 22),Z2175,Z2175⟩,⟨(R (R Z3119 u116 116) u128 128),Z5988,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4434 u32 32),(R Z7051 u116 116),(R u71 Z326 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5015 u14 14),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2386 126),(R (R Z5512 u29 29) u32 32),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z6164 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z519,(R Z4640 u109 109),(R Z7452 u28 28),Z519⟩,⟨(R u100 Z1741 100),(R (R (R Z5120 u20 20) u32 32) u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2607 u116 116),(R (R Z5651 u32 32) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3718,Z6350,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1960,(R (R Z5211 u22 22) u91 91),Z1960,Z1960⟩,⟨Z2858,(R Z5806 u127 127),Z2858,Z2858⟩,⟨(R Z3898 u14 14),(R Z6528 u116 116),(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4184 u20 20) u84 84),Z6825,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R (R Z4906 u14 14) u20 20) u84 84) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2213,(R (R (R Z5427 u29 29) u91 91) u117 117),Z2213,Z2213⟩,⟨Z3318,Z6026,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R Z4523 u109 109),(R Z7136 u28 28),(R u71 Z362 71)⟩,⟨(R Z1498 u94 94),(R Z5048 u14 14),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2415,(R (R Z5561 u29 29) u109 109),Z2415,Z2415⟩,⟨Z3519,Z6218,Z3519,Z3519⟩⟩,⟨⟨(R Z570 u28 28),(R Z4680 u117 117),(R (R Z7595 u28 28) u116 116),(R Z570 u28 28)⟩,⟨(R Z1787 u36 36),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2655,(R Z5752 u127 127),Z2655,Z2655⟩,⟨Z3760,(R Z6394 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4802 u76 76) u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5233 u22 22) u29 29),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2939 57),(R (R Z5827 u109 109) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4011 u76 76),Z6570,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4068 u14 14) u29 29),Z6630,(R u1 Z18 1)⟩,⟨Z859,(R (R (R Z4837 u32 32) u76 76) u127 127),Z859,Z859⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5267 u22 22) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 Z2962 121),(R Z5852 u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4246 u22 22),Z6890,(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),(R (R Z4930 u14 14) u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R Z5470 u91 91),Z2248,Z2248⟩,⟨Z3357,Z6070,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R Z7250 u28 28),(R u65 Z430 65)⟩,⟨(R Z1653 u94 94),(R (R (R (R Z5088 u20 20) u29 29) u84 84) u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u104 Z2482 104),(R Z5611 u32 32),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3613,Z6284,Z3613,Z3613⟩⟩,⟨⟨Z689,(R Z4730 u127 127),(R Z7751 u28 28),Z689⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2731,Z5776,Z2731,Z2731⟩,⟨Z3824,(R Z6444 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4111 u14 14),Z6690,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z4869 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z5284 u22 22) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z5958,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4367 u91 91) u127 127),(R Z6998 u28 28),(R u7 Z310 7)⟩,⟨Z1223,(R (R (R Z4975 u14 14) u29 29) u117 117),Z1223,Z1223⟩,⟨(R u100 Z2276 100),(R (R Z5495 u91 91) u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3420,Z6124,Z3420,Z3420⟩⟩,⟨⟨(R Z491 u90 90),(R Z4618 u127 127),(R Z7322 u28 28),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z5632 u32 32),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z6318,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4754 u20 20) u29 29) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1931,Z1931⟩,⟨Z2827,(R Z5793 u109 109),Z2827,Z2827⟩,⟨Z3862,Z6498,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4152 u20 20) u84 84),Z6749,(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R Z4889 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2185,(R (R Z5303 u22 22) u117 117),Z2185,Z2185⟩,⟨(R u126 Z3197 126),Z5996,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4447 u32 32),(R Z7097 u28 28),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z5019 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),(R (R (R Z5517 u29 29) u32 32) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z6184,Z3470,Z3470⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4646 u109 109) u127 127),(R Z7525 u28 28),(R (R Z544 u76 76) u91 91)⟩,⟨(R u100 Z1749 100),(R (R (R Z5124 u20 20) u32 32) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2612 u116 116),Z5710,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3725,Z6358,Z3725,Z3725⟩⟩,⟨⟨Z765,(R (R Z4773 u22 22) u76 76),Z765,Z765⟩,⟨(R u104 Z1966 104),(R (R Z5215 u22 22) u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z5814,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6538 u28 28),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4197 u22 22) u29 29),(R Z6844 u28 28),(R Z163 u36 36)⟩,⟨(R Z1128 u94 94),(R (R (R Z4911 u14 14) u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2222,(R (R Z5433 u32 32) u91 91),Z2222,Z2222⟩,⟨Z3322,Z6036,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),Z4536,Z7167,(R u71 Z366 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2425,(R Z5570 u29 29),Z2425,Z2425⟩,⟨Z3545,(R Z6228 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4694 u117 117),Z7627,(R (R Z623 u14 14) u29 29)⟩,⟨Z1791,(R (R Z5151 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2659,Z5758,Z2659,Z2659⟩,⟨Z3776,Z6404,Z3776,Z3776⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4816 u29 29) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2021 71),(R (R Z5238 u22 22) u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4022 u76 76),Z6580,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u14 14),Z6644,(R u65 Z22 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4855 u76 76) u117 117),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2083,(R Z5272 u22 22),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5861 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R (R Z4319 u32 32) u91 91),Z6894,Z290⟩,⟨(R u71 Z1174 71),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2255,(R Z5479 u91 91),Z2255,Z2255⟩,⟨Z3375,Z6080,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z443 26),(R Z4590 u109 109),(R Z7256 u28 28),(R u26 Z443 26)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5093 u20 20) u84 84) u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2493,(R (R Z5616 u32 32) u127 127),Z2493,Z2493⟩,⟨Z3635,Z6294,Z3635,Z3635⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4737 u14 14) u29 29) u76 76),(R Z7756 u28 28),(R Z699 u94 94)⟩,⟨Z1876,(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),Z1876,Z1876⟩,⟨(R (R Z2743 u54 54) u61 61),Z5780,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3828,Z6452,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4123 u20 20) u22 22) u84 84),Z6700,(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4875 u76 76) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2145,(R (R (R Z5288 u22 22) u109 109) u117 117),Z2145,Z2145⟩,⟨(R (R Z3069 u91 91) u127 127),Z5970,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4399 u29 29),Z7023,(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z4983 u14 14) u32 32) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2285 100),(R (R Z5503 u91 91) u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3427,(R Z6132 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z499,(R Z4627 u109 109),(R Z7358 u28 28),Z499⟩,⟨Z1729,(R (R (R (R Z5111 u20 20) u29 29) u84 84) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z5641 u32 32),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z6326,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z5187 u20 20) u84 84) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2836,Z5797,Z2836,Z2836⟩,⟨Z3868,Z6508,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4168 u20 20) u84 84),Z6761,(R u65 Z70 65)⟩,⟨Z1105,(R (R Z4893 u76 76) u127 127),Z1105,Z1105⟩,⟨Z2189,(R (R Z5307 u22 22) u117 117),Z2189,Z2189⟩,⟨(R u126 Z3207 126),Z6006,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z334,(R Z4459 u32 32),(R Z7118 u28 28),Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5027 u14 14),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2402,(R Z5537 u29 29),Z2402,Z2402⟩,⟨Z3491,(R Z6194 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z551,Z4656,(R Z7578 u28 28),Z551⟩,⟨(R u100 Z1753 100),(R (R Z5139 u20 20) u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2620,Z5723,Z2620,Z2620⟩,⟨Z3735,Z6370,Z3735,Z3735⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4777 u22 22) u76 76),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1992 7),(R (R (R Z5221 u22 22) u91 91) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,(R Z5818 u109 109),Z2885,Z2885⟩,⟨(R (R Z3984 u22 22) u76 76),(R Z6548 u28 28),(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4216 u22 22),Z6852,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R (R (R Z4915 u14 14) u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,(R (R Z5437 u32 32) u91 91),Z2232,Z2232⟩,⟨Z3326,Z6044,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4551 u127 127),(R Z7192 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1581,(R (R (R (R Z5060 u20 20) u22 22) u32 32) u84 84),Z1581,Z1581⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5574 u29 29),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3550,Z6244,Z3550,Z3550⟩⟩,⟨⟨Z631,(R Z4706 u127 127),(R Z7651 u28 28),Z631⟩,⟨(R u100 Z1797 100),(R (R Z5155 u20 20) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2663 u116 116),(R Z5762 u109 109),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3783,(R Z6412 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4822 u29 29) u76 76) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u104 Z2058 104),(R (R Z5242 u22 22) u32 32),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2950 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4034 u76 76) u117 117),Z6592,(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39851 ok39851)
