import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s16635 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 882806693175001126) (lf 286725) (lf 286725)) (lf 9076653869361651925142) (lf 6913040483) (lf 9150449837458353291292)) (node (node (lf 1450129) (lf 972885277557784644) (lf 1450129) (lf 1450129)) (lf 112713432342723) (lf 15906480301) (lf 131956831289446)) (node (lf 4228112407) (lf 44535388921925) (lf 761917) (lf 8486529204579442917448)) (node (lf 15906250925) (lf 1777753) (lf 3244369) (lf 891787498379329544))) (node (node (node (lf 10000343173) (lf 101166881570864) (lf 10000343173) (lf 10000343173)) (lf 4094124077) (lf 15906676933) (lf 105564659515436)) (node (lf 10537312403) (lf 8412634141899923931268) (lf 13577312605488510992464) (lf 8265096202707324796972)) (node (lf 12953297041) (lf 1695823) (lf 3482023) (lf 131955086458956)) (node (lf 16040452267) (lf 8120967257) (lf 3506533) (lf 675616915288408076))) (node (node (node (lf 42334217805837) (lf 1071961177267748926) (lf 42334217805837) (lf 42334217805837)) (lf 864796144299262110) (lf 1071983720075411622) (lf 109963645616186)) (node (lf 5972877333) (lf 48933166964805) (lf 1859763) (lf 126456051843126)) (node (lf 15235080355) (lf 62128917192777) (lf 3522841) (lf 136355548954736)) (node (lf 864788446912544912) (lf 122060556288154) (lf 3187075) (lf 7969849205141493235732))) (node (node (node (lf 1433759) (lf 130854232637544) (lf 1433759) (lf 1433759)) (lf 5033746499) (lf 1630363545496207434) (lf 131955086458956)) (node (lf 12550627475) (lf 48933703852041) (lf 136356019617974) (lf 8412634137495366893632)) (node (lf 126456052433063) (lf 119311307530389) (lf 3350935) (lf 891813890416492552)) (node (lf 1515699) (lf 15101304989) (lf 116558702215196) (lf 1071957876451164182)))) (node (node (node (node (lf 1335429) (lf 972878685722574886) (lf 1335429) (lf 1335429)) (lf 12953526455) (lf 15369789635) (lf 109961632350236)) (node (node (lf 10134659219) (lf 999907975236288582) (lf 10134659219) (lf 10134659219)) (lf 125907840311491) (lf 132507192058063) (lf 1966192)) (node (lf 1302679) (lf 100344827939109294114897932) (lf 1941725) (lf 8855473093253559795784)) (node (lf 3288719399) (lf 729173) (lf 3424597) (lf 909801896888844296))) (node (node (node (lf 1155205) (lf 8781505959779352690736) (lf 1155205) (lf 1155205)) (lf 4094009373) (lf 61029942616103) (lf 136350985551916)) (node (lf 117108525670533) (lf 1630279) (lf 140753663541484) (lf 9150611975841031946284)) (node (lf 105563720745104) (lf 7449747535) (lf 3293449) (lf 9150611997831264501844)) (node (lf 1450033) (lf 136904298930377) (lf 3285391) (lf 882806691430170636))) (node (node (node (lf 112710479126669) (lf 1071964475802632260) (lf 112710479126669) (lf 112710479126669)) (lf 175926223028284) (lf 62129454243941) (lf 125357211287616)) (node (lf 1261056275651919880) (lf 57729796874311) (lf 958565) (lf 105565599039546)) (node (lf 1417349) (lf 101553901350691461298454544) (lf 3326235) (lf 828743704423596040)) (node (lf 1080969475564880016) (lf 6510321749) (lf 3416479) (lf 882786897804951572))) (node (node (node (lf 1187857) (lf 882809987549134910) (lf 1187857) (lf 1187857)) (lf 15235326147) (lf 893005) (lf 126458065109076)) (node (lf 85837127663780156267462668) (lf 110514274869385) (lf 1693419988264583256) (lf 9150611986836148224064)) (node (lf 102816082649251) (lf 119311307415701) (lf 3522881) (lf 1071957875511640072)) (node (lf 1499191) (lf 1826911) (lf 1277980) (lf 882787995705966614)))) (node (node (node (node (lf 1597603) (lf 7969849215037097885734) (lf 1597603) (lf 1597603)) (lf 136352328261814) (lf 1035953273856082082) (lf 8855392004271011168284)) (node (node (lf 10403111059) (lf 972888577166475338) (lf 10403111059) (lf 10403111059)) (lf 125908377215173) (lf 131957436039342) (lf 8412553061706957799468)) (node (lf 12819095707) (lf 121509793800333) (lf 17249018049) (lf 131954818023496)) (node (lf 4228243495) (lf 8120901705) (lf 3359063) (lf 972852293282758664))) (node (node (node (lf 1613957) (lf 1071953475720249392) (lf 1613957) (lf 1613957)) (lf 106115691405487) (lf 131407143526599) (lf 112162400469046)) (node (lf 1237015) (lf 127007486189767) (lf 140753663541424) (lf 9150485880549023481910)) (node (lf 123158188490896) (lf 14966972619) (lf 3244301) (lf 126458870415456)) (node (lf 11216124835161333661712) (lf 136354476007624) (lf 3252619) (lf 972854492306014220))) (node (node (node (lf 774704907479523460) (lf 111063023091786) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953575601) (lf 62129454243913) (lf 116561655005256)) (node (lf 87421711769747) (lf 57729259986953) (lf 991351) (lf 116560715481146)) (node (lf 1324087980348203042) (lf 14295916739) (lf 3178801) (lf 7969669054559328321544)) (node (lf 1532083) (lf 6241820701) (lf 3539325) (lf 972858890352525332))) (node (node (node (lf 3288473609) (lf 104460584615998) (lf 3288473609) (lf 3288473609)) (lf 15235375299) (lf 7315693645) (lf 126458870415456)) (node (lf 10537312397) (lf 110514207752328) (lf 141303956054201) (lf 9150503904843137646664)) (node (lf 102266259726498) (lf 972894631594852500) (lf 3342661) (lf 7969849198544423469064)) (node (lf 105015777091735) (lf 1585320401457348696) (lf 9150359765465805717532) (lf 972859988790345750)))) (node (node (node (node (lf 4630585349) (lf 101166479114282) (lf 4630585349) (lf 4630585349)) (lf 104466155454634) (lf 13134604257418382426180) (lf 125354795368476)) (node (lf 14161240211) (lf 117111747289221) (lf 62129856913489) (lf 109962706092076)) (node (lf 14966841503) (lf 1062962225558880396) (lf 1157561459784024256) (lf 8412724216084984234060)) (node (lf 12819243183) (lf 6510288981) (lf 3514795) (lf 7453151215494289850380))) (node (node (node (lf 9664798852) (lf 104465953325118) (lf 9664798852) (lf 9664798852)) (lf 105015911309487) (lf 131407143297191) (lf 126456051843126)) (node (lf 10604437650) (lf 126457663258823) (lf 2023651) (lf 8412670160794827784246)) (node (lf 1466531) (lf 16040845519) (lf 3211535) (lf 9150666049822886068324)) (node (lf 106114751766673) (lf 14966939803) (lf 3449251) (lf 792714905257377812))) (node (node (node (lf 1216014783430770704) (lf 130854232637520) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 17248559289) (lf 66527500738633) (lf 136352864600136)) (node (lf 10537361555) (lf 57730333745221) (lf 974903) (lf 7822320312737077985344)) (node (lf 127005875364007) (lf 102762974726248130400632900) (lf 3359031) (lf 7969759126551875895304)) (node (lf 12282388643) (lf 1810637) (lf 102265050841116) (lf 882806692101259286))) (node (node (node (lf 1187981) (lf 1071961172301643838) (lf 1187981) (lf 1187981)) (lf 55530505183301) (lf 16175177933) (lf 126459138850916)) (node (lf 1302559) (lf 13893214411) (lf 136905708208312) (lf 9150539933640156676168)) (node (lf 130304007577771) (lf 5973270551) (lf 3342667) (lf 7453367386077380771848)) (node (lf 105015642841255) (lf 15101305049) (lf 7379535384781250838556) (lf 855785094605422618))))) (node (node (node (node (node (lf 548869) (lf 891813892429758502) (lf 548869) (lf 548869)) (lf 9076626847213796245654) (lf 827491) (lf 105563585773596)) (node (node (lf 1204243) (lf 107759119499332) (lf 1204243) (lf 1204243)) (lf 117111478853827) (lf 1080994217999302828) (lf 136354877866086)) (node (lf 6375596055) (lf 44535388921869) (lf 1711431637323710524) (lf 8855464086054305038408)) (node (lf 15906218125) (lf 6510288981) (lf 3342673) (lf 7969885227341442498568))) (node (node (node (lf 1122437) (lf 101166881767472) (lf 1122437) (lf 1122437)) (lf 4094124061) (lf 129757741859012) (lf 116559775957036)) (node (lf 117108525670547) (lf 8412670170696942895236) (lf 13577312605488510992432) (lf 8412670155297269645356)) (node (lf 15100780689) (lf 5436465227) (lf 3514795) (lf 8486511196778003169364)) (node (lf 12819226791) (lf 123709622493385) (lf 3359079) (lf 828753600296828940))) (node (node (node (lf 9887652997286160605188) (lf 909834889216999492) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 864796144030826654) (lf 1108012517094375590) (lf 125356808634426)) (node (lf 5972877321) (lf 57729259987013) (lf 1728691) (lf 131953610063926)) (node (lf 15235113123) (lf 101553310987325458780586000) (lf 3162395) (lf 7231754255613330292744)) (node (lf 1080969475564880044) (lf 120960373571738) (lf 3219847) (lf 8781505944386189901844))) (node (node (node (lf 1695903) (lf 7305793463174249873470) (lf 1695903) (lf 1695903)) (lf 13356277955) (lf 1941613) (lf 136353133035596)) (node (lf 837756402579759250) (lf 57729796874249) (lf 2039929) (lf 8412670166292385923136)) (node (lf 3959791659) (lf 121510330785989) (lf 3375425) (lf 101164197216264)) (node (lf 1466517) (lf 14832804045) (lf 126454307012636) (lf 7969849206241004863510)))) (node (node (node (node (lf 1597573) (lf 999900283486847014) (lf 1597573) (lf 1597573)) (lf 16711622839) (lf 15369789603) (lf 8412634117704157593628)) (node (node (lf 10403094675) (lf 108858631127110) (lf 10403094675) (lf 10403094675)) (lf 125908377182403) (lf 132507192058031) (lf 2031736)) (node (lf 1564831) (lf 130305886871749) (lf 17181802716) (lf 9150620998433449492552)) (node (lf 4228259887) (lf 6510288969) (lf 3473749) (lf 972852292208951304))) (node (node (node (lf 13221601413) (lf 891809490222497840) (lf 13221601413) (lf 13221601413)) (lf 1564735) (lf 57731273252903) (lf 1409068)) (node (lf 14295474325) (lf 6912811079) (lf 1153054011731837104) (lf 125355869110316)) (node (lf 123155906789520) (lf 6375989319) (lf 3326217) (lf 125358553464916)) (node (lf 62126769446957) (lf 123159866671304) (lf 3375473) (lf 909828289194442764))) (node (node (node (lf 112711552868493) (lf 108863999836230) (lf 112711552868493) (lf 112711552868493)) (lf 175926223011888) (lf 66527500755045) (lf 136352327729216)) (node (lf 1269787) (lf 44535120453641) (lf 958549) (lf 109963645616186)) (node (lf 1876141) (lf 1728595) (lf 3391773) (lf 7010429355525432049672)) (node (lf 1080969475564863632) (lf 6510321741) (lf 3441021) (lf 7969885233938512265236))) (node (node (node (lf 1140957193) (lf 7969885257028256448574) (lf 1140957193) (lf 1140957193)) (lf 13624729795) (lf 892973) (lf 131955623329876)) (node (lf 10537361557) (lf 119310502125705) (lf 1693419988130267224) (lf 125357211287616)) (node (lf 95669055742114) (lf 121510330671253) (lf 3547567) (lf 7231979435594699227144)) (node (lf 34638307581975) (lf 15101321423) (lf 6862963500321660567580) (lf 7969876227838769135638)))) (node (node (node (node (lf 106663500726404) (lf 8781505954281794551846) (lf 106663500726404) (lf 106663500726404)) (lf 34638576050203) (lf 1876069) (lf 8412724189696705167388)) (node (node (lf 12013723795) (lf 118754235842640) (lf 12013723795) (lf 12013723795)) (lf 117111478853765) (lf 1080995317645164718) (lf 8412580083304722071596)) (node (lf 14966579355) (lf 130305886822541) (lf 17248952545) (lf 136352864600136)) (node (lf 7449600047) (lf 729161) (lf 3318163) (lf 999873891047030792))) (node (node (node (lf 1122313) (lf 882809992917844030) (lf 1122313) (lf 1122313)) (lf 106115691405471) (lf 131407143526567) (lf 116560447045686)) (node (lf 450583) (lf 113263121064130) (lf 140753663525040) (lf 109963377180726)) (node (lf 2886000675) (lf 16040714443) (lf 3260685) (lf 136354475212896)) (node (lf 106114751783085) (lf 1117015867454554312) (lf 3375481) (lf 828744804740546580))) (node (node (node (lf 918820095555379332) (lf 111063023288394) (lf 918820095555379332) (lf 918820095555379332)) (lf 141300197744817) (lf 66527500755017) (lf 125357748158536)) (node (lf 102815008792731) (lf 48933703852101) (lf 8121147447) (lf 8412724206189379584058)) (node (lf 1324114368627269666) (lf 14295916691) (lf 3211569) (lf 675614717875765256)) (node (lf 1466531) (lf 6241755165) (lf 3383707) (lf 828753600967917590))) (node (node (node (lf 5435957257) (lf 1071961172301447230) (lf 5435957257) (lf 5435957257)) (lf 8338874188302428700867) (lf 7315693613) (lf 131956428636256)) (node (lf 14832345237) (lf 118760746303624) (lf 140754200477912) (lf 112163608428616)) (node (lf 1417261) (lf 990909030104334484) (lf 3227975) (lf 855758702970912776)) (node (lf 135802505339063) (lf 1585320401323098192) (lf 94568469331996) (lf 82470352060438)))) (node (node (node (node (lf 4630618117) (lf 972870984980430890) (lf 4630618117) (lf 4630618117)) (lf 104466155454618) (lf 13134604257418583777348) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 125908377182341) (lf 62129856913457) (lf 8412634126500250615852)) (node (lf 12953313437) (lf 1062970472097464460) (lf 3318163) (lf 8855446073854818779212)) (node (lf 16040468655) (lf 5973385289) (lf 3391845) (lf 666609716033650700))) (node (node (node (lf 109960827576452) (lf 972881985465417790) (lf 109960827576452) (lf 109960827576452)) (lf 105015911309471) (lf 135805189808295) (lf 131953610063926)) (node (lf 12215107735) (lf 126457663250626) (lf 2023635) (lf 116560447045686)) (node (lf 1859747) (lf 53331750395977) (lf 3244303) (lf 136354743648356)) (node (lf 132504104607917) (lf 14161633435) (lf 3473785) (lf 855785094202769428))) (node (node (node (lf 1302673) (lf 118759604682840) (lf 1302673) (lf 1302673)) (lf 17248559281) (lf 66528037642313) (lf 1638472)) (node (lf 12550643867) (lf 48933166948361) (lf 16712130791) (lf 8412616123096857378880)) (node (lf 100067236438178) (lf 102762974726248130400632852) (lf 3359035) (lf 792708308187611144)) (node (lf 12282388627) (lf 1810589) (lf 105563585773596) (lf 891813891356016662))) (node (node (node (lf 11879456909) (lf 891820483728162884) (lf 11879456909) (lf 11879456909)) (lf 55531042054213) (lf 16175177901) (lf 131956697071716)) (node (lf 2080595991) (lf 13758980291) (lf 140754200232120) (lf 116561655005256)) (node (lf 11611234445) (lf 6375923735) (lf 3457357) (lf 882780299124572168)) (node (lf 105015642742935) (lf 17248821465) (lf 102265050841116) (lf 828755801064947750))))) (node (node (node (node (node (lf 548899) (lf 909828290939273254) (lf 548899) (lf 548899)) (lf 9076653869361651826838) (lf 843875) (lf 7527172387765978988572)) (node (node (lf 1812111379) (lf 972885278631592004) (lf 1812111379) (lf 1812111379)) (lf 125907571876035) (lf 1957999) (lf 1884262)) (node (lf 6375858207) (lf 42336231399437) (lf 2105581) (lf 9150611991234194735176)) (node (lf 1062946280693907596) (lf 5973385289) (lf 3375445) (lf 8191246156226359771144))) (node (node (node (lf 13221568645) (lf 1071957878195994672) (lf 13221568645) (lf 13221568645)) (lf 4362575917) (lf 1892455) (lf 125355869110316)) (node (lf 14295408787) (lf 8412670172895966150788) (lf 132507192107185) (lf 8412724198492798189612)) (node (lf 15101075613) (lf 5436465223) (lf 3211529) (lf 9150593983432754987092)) (node (lf 16040452263) (lf 136904298930389) (lf 3309929) (lf 792710505600253964))) (node (node (node (lf 9887797112474236461060) (lf 107764488208452) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 860289795624386718) (lf 1108016365720617126) (lf 1523770)) (node (lf 5972860937) (lf 40136939708425) (lf 135255098540210) (lf 7379562422871689527354)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 3195163) (lf 7453115184498247565320)) (node (lf 1080961229026328720) (lf 122059885199514) (lf 3375485) (lf 7453367392674450538516))) (node (node (node (lf 1695919) (lf 882809985938522174) (lf 1695919) (lf 1695919)) (lf 13624713411) (lf 925805) (lf 1671244)) (node (lf 1286173) (lf 57730333745161) (lf 13872496543863466164312) (lf 116561118134336)) (node (lf 102816082665643) (lf 117112149942421) (lf 3408193) (lf 972878683709308936)) (node (lf 1515669) (lf 14832803997) (lf 131951865233436) (lf 8781505945485701529622)))) (node (node (node (node (lf 1335443) (lf 101166210678822) (lf 1335443) (lf 1335443)) (lf 136902151184567) (lf 15504007363) (lf 8855355975473992138780)) (node (node (lf 12013707411) (lf 972886378143219782) (lf 12013707411) (lf 12013707411)) (lf 117111747322053) (lf 131957436235982) (lf 100067101294636)) (node (lf 1826975) (lf 121509793849485) (lf 17249018097) (lf 126457259802696)) (node (lf 7449485359) (lf 8120967257) (lf 3490133) (lf 999873890375827464))) (node (node (node (lf 1220741) (lf 972874283515314224) (lf 1220741) (lf 1220741)) (lf 35738356244535) (lf 61029808136231) (lf 102266795671606)) (node (lf 14295408773) (lf 12027736546106405347394) (lf 132507124990128) (lf 8855473077860397006892)) (node (lf 123158188507292) (lf 7449862223) (lf 3178765) (lf 131955623329876)) (node (lf 11215908654132681342992) (lf 136354476007636) (lf 3457393) (lf 101164465651724))) (node (node (node (lf 112711552835717) (lf 108864000032838) (lf 112711552835717) (lf 112711552835717)) (lf 106115691389105) (lf 57731273498697) (lf 1572928)) (node (lf 10404224882845128286226) (lf 57730333745223) (lf 2023543) (lf 8412634134196832010298)) (node (lf 1876101) (lf 696403) (lf 3227943) (lf 828744803935240200)) (node (lf 3959873587) (lf 6510321693) (lf 3473789) (lf 909808493958610964))) (node (node (node (lf 3288473613) (lf 8781541996272953114686) (lf 3288473613) (lf 3288473613)) (lf 14161600707) (lf 7584194661) (lf 136353669906516)) (node (lf 10537361549) (lf 119310502109321) (lf 141303956299961) (lf 126456722931776)) (node (lf 102266259734699) (lf 990910679573217476) (lf 3195205) (lf 7305766411889671651336)) (node (lf 11437512784544503578646) (lf 123160269275294) (lf 7084324429206577840156) (lf 882787997316579350)))) (node (node (node (node (lf 872488965) (lf 828759099868315690) (lf 872488965) (lf 872488965)) (lf 11584834534455804051498) (lf 107598678076773038304280644) (lf 8855446047466539712540)) (node (node (lf 14161207443) (lf 122052770775120) (lf 14161207443) (lf 14161207443)) (lf 125907571875973) (lf 131407076245678) (lf 9150449846254446313516)) (node (lf 12819095703) (lf 1062970472097464516) (lf 17248952513) (lf 8855392030659290234956)) (node (lf 11879702699) (lf 991321) (lf 3408225) (lf 1071931485487693832))) (node (node (node (lf 1188989885118226436) (lf 891817192172601406) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 106115691372719) (lf 127008828350631) (lf 123157516910646)) (node (lf 100615985488019) (lf 1035941177416278210) (lf 974931) (lf 8412634131997808754742)) (node (lf 1368227) (lf 14966972615) (lf 3326221) (lf 8855473108646722584676)) (node (lf 132503030849709) (lf 14967005387) (lf 3408249) (lf 7010438369321756573716))) (node (node (node (lf 918828891648401540) (lf 118759604551760) (lf 918828891648401540) (lf 918828891648401540)) (lf 17248559295) (lf 66528037642341) (lf 126457259802696)) (node (lf 10671595675) (lf 57729796874309) (lf 974951) (lf 125356808634426)) (node (lf 10847144912193109418018) (lf 1728707) (lf 3244337) (lf 828753600028393480)) (node (lf 1466515) (lf 1843421) (lf 94568469331996) (lf 792716004769005590))) (node (node (node (lf 5436219409) (lf 972881980096708670) (lf 5436219409) (lf 5436219409)) (lf 1613893) (lf 7315497005) (lf 136354475212896)) (node (lf 14832345229) (lf 118760746287240) (lf 140754200477880) (lf 8265096218100487585864)) (node (lf 26941055131661) (lf 990910679573102740) (lf 3162443) (lf 8781505937789120135176)) (node (lf 101717107859607) (lf 15101321437) (lf 100066027552796) (lf 972859989864153110)))) (node (node (node (node (lf 4630683653) (lf 855785096081817648) (lf 4630683653) (lf 4630683653)) (lf 102816283967642) (lf 15906676963) (lf 100067101294636)) (node (lf 1220629) (lf 8412670172896167502018) (lf 62129856716849) (lf 8855355984270085161004)) (node (lf 15100797085) (lf 8707854107422429315212) (lf 3350935) (lf 123158993305676)) (node (lf 11745452199) (lf 8120901717) (lf 3424613) (lf 7231799293808627335180))) (node (node (node (lf 109960827576452) (lf 999903583229689918) (lf 109960827576452) (lf 109960827576452)) (lf 864796144299327662) (lf 1108016365720846534) (lf 136351656640566)) (node (lf 100066162565266) (lf 1646665) (lf 2023603) (lf 123157516910646)) (node (lf 11476983971) (lf 62127843418185) (lf 3326223) (lf 9150666050922397696102)) (node (lf 132503030833297) (lf 122060556353738) (lf 3506553) (lf 972878684514615316))) (node (node (node (lf 1433745) (lf 122058139566174) (lf 1433745) (lf 1433745)) (lf 1153027620231119024) (lf 13282196226605860044872) (lf 116561923440716)) (node (lf 10671579283) (lf 57729259970569) (lf 16712130743) (lf 8855337980866691924032)) (node (lf 126455515504802) (lf 102762974708232082422267924) (lf 3391803) (lf 855785093397463048)) (node (lf 12550824099) (lf 15101305045) (lf 109961632350236) (lf 972878684648833046))) (node (node (node (lf 1187977) (lf 7969885260326791331908) (lf 1187977) (lf 1187977)) (lf 55531042086981) (lf 15906676941) (lf 136354743648356)) (node (lf 4228112411) (lf 113263389532354) (lf 893021) (lf 9150593976835685220424)) (node (lf 15906218155) (lf 12618104422856315781142) (lf 3178833) (lf 7969876220142187741192)) (node (lf 7010591510958326464662) (lf 1153045214564942040) (lf 7379562406379015110684) (lf 828759099599880230))))) (node (node (node (node (node (lf 1204357) (lf 101166210482214) (lf 1204357) (lf 1204357)) (lf 9076653868811560468630) (lf 15504023779) (lf 7822320292945868685340)) (node (node (lf 1812127763) (lf 972886377069412422) (lf 1812127763) (lf 1812127763)) (lf 117111747289283) (lf 7584211047) (lf 136355548954736)) (node (lf 1302683) (lf 44535388872717) (lf 2105565) (lf 125357748158536)) (node (lf 1433647) (lf 8120901717) (lf 3391829) (lf 891787499989942280))) (node (node (node (lf 10000375941) (lf 7969849220534656024624) (lf 10000375941) (lf 10000375941)) (lf 4362575901) (lf 61029942616135) (lf 131952938975276)) (node (lf 10537312389) (lf 8412670172896167501956) (lf 141303419363505) (lf 8855464070661142249516)) (node (lf 15101075601) (lf 6376005711) (lf 3227913) (lf 123159530176596)) (node (lf 16040583343) (lf 136903762026697) (lf 3457387) (lf 855785093665898508))) (node (node (node (lf 9887797121270329483268) (lf 107764488405060) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1581121) (lf 9076870067985174806694) (lf 109964048269376)) (node (lf 153937533648916) (lf 48933703852103) (lf 991349) (lf 8412580091001303466042)) (node (lf 1876131) (lf 101553901350691461298487312) (lf 3277083) (lf 630578719991365640)) (node (lf 8855301943827497320592) (lf 1810525) (lf 3391869) (lf 882786896194338836))) (node (node (node (lf 113261375897744) (lf 7969876249829001691198) (lf 113261375897744) (lf 113261375897744)) (lf 14161584323) (lf 893029) (lf 125358553464916)) (node (lf 15944730714125) (lf 119310502125765) (lf 1693419988264583272) (lf 9150593972437638709312)) (node (lf 102815948431523) (lf 121510599237829) (lf 3440961) (lf 101164197412872)) (node (lf 12349489300) (lf 14832738461) (lf 136349911810076) (lf 7453367393773962166294)))) (node (node (node (node (lf 1597587) (lf 1071957877524906022) (lf 1597587) (lf 1597587)) (lf 16711688377) (lf 15504007331) (lf 112160655638556)) (node (node (lf 14161191059) (lf 999907975907491910) (lf 14161191059) (lf 14161191059)) (lf 125907840344261) (lf 131957436235950) (lf 7084387488397454164012)) (node (lf 10671579287) (lf 130305886871693) (lf 17249018081) (lf 9150666034429723279432)) (node (lf 4228243499) (lf 794713) (lf 3539285) (lf 74773770665992))) (node (node (node (lf 13221666949) (lf 8781623053369664536624) (lf 13221666949) (lf 13221666949)) (lf 11732417495893667069982) (lf 108203214782563847118798918) (lf 109963377180726)) (node (lf 954848892909928580) (lf 127007083520195) (lf 1153054011731837104) (lf 7379562420672666271798)) (node (lf 123158188507280) (lf 13893198023) (lf 3195149) (lf 125359358771296)) (node (lf 11216124826914795126800) (lf 136354006204616) (lf 3482023) (lf 101164465848332))) (node (node (node (lf 112711552966797) (lf 1071965575314260038) (lf 112711552966797) (lf 112711552966797)) (lf 12953575609) (lf 66528037642343) (lf 112163608428616)) (node (lf 1270031589472165906) (lf 48933166964745) (lf 8121147495) (lf 8412670162993851039802)) (node (lf 125355869618308) (lf 1745107) (lf 3309863) (lf 7010438362724686807048)) (node (lf 1499315) (lf 6241820749) (lf 3506557) (lf 81370840432660))) (node (node (node (lf 5435957261) (lf 972881979022901310) (lf 5435957261) (lf 5435957261)) (lf 15235342531) (lf 7584194605) (lf 1736788)) (node (lf 14832345243) (lf 118760746303684) (lf 136905775325369) (lf 7822338331533634011208)) (node (lf 102266125508770) (lf 990910679573217428) (lf 3293509) (lf 855758701360300040)) (node (lf 105015777091751) (lf 1843297) (lf 8412490002516081475612) (lf 909809593470238742)))) (node (node (node (node (lf 1409359877) (lf 101166478917674) (lf 1409359877) (lf 1409359877)) (lf 11584834534455804051482) (lf 13134604257418583777378) (lf 123155772080156)) (node (node (lf 12013756563) (lf 1071975465952804952) (lf 12013756563) (lf 12013756563)) (lf 125908377247941) (lf 1974385) (lf 8855337969871575646252)) (node (lf 14966579351) (lf 990904631520952460) (lf 17248821441) (lf 116561923440716)) (node (lf 11879702695) (lf 66526963769429) (lf 3490145) (lf 7231790286609372577804))) (node (node (node (lf 110510650499205) (lf 909831590682116158) (lf 110510650499205) (lf 110510650499205)) (lf 106115691372703) (lf 135805726941383) (lf 125356540198966)) (node (lf 100066162565266) (lf 126457260597442) (lf 974899) (lf 112162400469046)) (node (lf 1400995) (lf 16040714439) (lf 3162383) (lf 9150621013826612281444)) (node (lf 132504104607919) (lf 14967005339) (lf 3424633) (lf 828753600833699860))) (node (node (node (lf 918828892453707908) (lf 12348883024) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953526449) (lf 62129454227529) (lf 131954818023496)) (node (lf 102814874558611) (lf 44535120437257) (lf 7986798647) (lf 126456320278586)) (node (lf 127005875298467) (lf 1728659) (lf 3309873) (lf 7969741112153366380552)) (node (lf 12550856883) (lf 1810645) (lf 100066027552796) (lf 855785094336987158))) (node (node (node (lf 9731940489) (lf 8781623061066245931070) (lf 9731940489) (lf 9731940489)) (lf 46734412161093) (lf 16175177957) (lf 1835104)) (node (lf 990878240020267148) (lf 1486230763086635074) (lf 1153058410315055288) (lf 8412670170690432434248)) (node (lf 11879686315) (lf 6376071239) (lf 3195211) (lf 7305793433487435923464)) (node (lf 135802102669463) (lf 15101321433) (lf 7084387479601361141788) (lf 828753601236353050)))) (node (node (node (node (lf 9463472261) (lf 909828291610361904) (lf 9463472261) (lf 9463472261)) (lf 4362575931) (lf 15369789637) (lf 102266124582956)) (node (lf 5704491029) (lf 7822338331541218279556) (lf 62129454063665) (lf 112161729380396)) (node (lf 15101075615) (lf 1062970472097415308) (lf 3449251) (lf 8855464088253328293964)) (node (lf 12819226795) (lf 66526963769417) (lf 3457381) (lf 7453160222693544607756))) (node (node (node (lf 109960827576452) (lf 104465953521726) (lf 109960827576452) (lf 109960827576452)) (lf 864796144299327646) (lf 1108016365720846502) (lf 1490998)) (node (lf 1543675913) (lf 44535120453701) (lf 1859795) (lf 125356540198966)) (node (lf 12013854883) (lf 62128917192781) (lf 3490073) (lf 136354877866086)) (node (lf 132504104607889) (lf 122060556353690) (lf 3539321) (lf 101165002719252))) (node (node (node (lf 1695889) (lf 1071978769453793374) (lf 1695889) (lf 1695889)) (lf 5033730115) (lf 7449698347) (lf 125358016593996)) (node (lf 12550660251) (lf 57730333810761) (lf 16577781943) (lf 109964048269376)) (node (lf 126456052375714) (lf 119311307530437) (lf 3244351) (lf 882806691161735176)) (node (lf 12550824083) (lf 15101305037) (lf 112160655638556) (lf 101165136936982))) (node (node (node (lf 11879456905) (lf 891820485338775620) (lf 11879456905) (lf 11879456905)) (lf 97926681079912863791333380) (lf 15906676909) (lf 1867876)) (node (lf 6375596059) (lf 1679437) (lf 892989) (lf 123158724870216)) (node (lf 11879686285) (lf 12618104419557378146326) (lf 3211601) (lf 882780300735184904)) (node (lf 9076653869361651925158) (lf 1859683) (lf 8412580074508629049372) (lf 855785095410728998))))))
set_option maxRecDepth 524288 in
private def p16635 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x43c04880bc83970cd415c41c3839601740e149cd81e6142a4e5c5110a1527261ee850a938f0f744c849c589ba270e28684f49383022c07149bf86da26f625f842291df0d3c47749bb833e090a4dcc34f06d926de286850a854f11dc259429d853a002c15349b584ca0a7a4d9c50f0a1526c625c84f2935f0f5c1a7836e935b0d3c1b949ab87b2013c06d80f693530a441ba49a78a2e0ff24d2c4bf084600c4133829e93470f6c06d83be91a70a4446945898b120d6a2b6c27f0ada15fa4d0c40b0812004a4cfc39706b209d418f499d869e0ef20dec1b50379159e2b38248823b048c08e806693370204094499988c6142a4cbc1d10431265609b816a932716dc27449918a2e142a4c7c07900cd26361ec83c29317098c17382b28f4b01cc03580710f49262600c807105ba00d24c3c01f00a52616240831c930700c40a7801101560a924c0c05f00ba12424bfc08b020e03ac071497d829e074c0f3496184c62582023c06f00360c1c023497b82120944097497982320fb24bbc00f011a023c15d8975886210dc2624411882213124b9c3e50a1509be137826d098903360c780cc92e305fc2d4496f8b820a7a4b6c25b0a15071e0cd81c708f2129c285496b833607024b4c0610251259e23c850a92cb0f8c28549638466019a45dc11911750ab605c800f0565054e2e082a2800b054c00282ac9177069c45d4961866a0aca4afc307008925761f1836e92b70784262492980ba016c12048c98306142a461c263053d174e00882a08ba322fc0a745c984c60aea2e3c33704c60ad22e1c2630541140e2818569049117061348267098916be014818306260152102c50d09f507f60fe84bd0409169e03989288b4b0f9c464459985c2230a20cc4c908310d76265835c86b7132c1ad44e7898e139a275c4c709d50d6626583588837132420d44158992105220bc4c9082d15d62e485c68a9717242a545378b8214da2b5c5c10ae915a62b585688a8315ac2a045978b32165a2c6c5990b19168e2d785a68af716bc2bd459f8b5e167a2c1c5d30b4515862b085828ae315842b845938b2616922b6c5c30ad9140e2e885028b9f173c28145c78b8e140a2e2c5c50a0517362e685028b97172c28148e989b623a245ec26b11790bb601282ec9203042448049598a2612ca4abc2590a1611f40a749558a2e228a05bc109016d254e28b88a492a3120418a494f87f225361fd850a929704341fb812a9293141c12e45798ac215e22a1c52d0b82150a4a3c00f054925160848066928704d40a74925866e24924a0c1a1092924fe011803c921f007c487493d8046232a49dc539008d00fe012803e927312741a24937890e1a222bbc5c30aed24d60ca8066837b06f40334933810204aa498c3ef025524be24e8688925b0204495c19700cd24a616b8342924b0694492453b802a011a02cc53b00b1241e0d089068a7714ec493c527006914f629e80588b630da41d9455f8a4e16022a6c1ab0c9914de29b8058845f15342d8855f045d249621c84949247018447a49218112079a484c19b0929241608b80b88a73242402c42138a720162066c21300b22414066491f833612a248ec5670495246e03d81c08abb17242ae48b7804222da48cc2090401245e03d817f0381242e03d817f1215245601188b68acf16dc2b3451d8a3a160a489c19702b516e627385030b6a17242e345238a4616322b1c19711e9156e2ad85d30ac516de2dc85b68b0f17242c345a980f216a247dc07711f524462d8854c8a4f16c4293490f80ee00e2486c5d30ab5091603182448aa3008401d452f8b8614ba0d7c551035d242e0148050921314dc2e0852c91f7007c028451d80b2147429e45738b6215ca2abc0f10251146e28d85568b5303c447d45478b52151a2a2c5c30a89241e09b8170920b15142e185389207016c0e04901811202da2a7c51b0a9d23fe003800d029d23f60d6855180b215442e0853691f7009c02848f980ba091247bc1a311eb04d40ad48f3841613d22d6c1a30a4304d40ae423f8a4216b211ec23f00c208f2478c063048123be146814187c60db209fc13f02821312291c5230b79158e2b1824891bb23742ad48ed839e079a475c4dd041613da474c50d09e5239e45f801291cb04dc014814e8ab3158c2e9855891c701941f644e9898e13a2470c3d90a1507b605981ec8b1316e42c4453f8a4614fa46fc02d029d23762e985b291b702040e045918ba6164246cc1bf036e019a2cec143034205aa28fc5030b96147c2ce841691af06740b548d5874a143c27948d3884614241b648d1800e003c14f4139827204dc10e48cf8436087409b88cd833e05aa465c07f0071232628383df025a04ac085825c859b0b343c582c90f05231e28784fa859b230c3c782cd0f01231602f80630255230e16f82c70f0d00ee03e803a9183140c2ce85b90b9522fe09c813b098922f619782b291770ce403348b98a2213ea27cc4db09f122de03e803885db01f4176803a916b0224057413187be0c7a096c13100b604b2459c3a909f522c6240850a915f05340a38012915b134c1d084e891570f9c28548a9898e139c20b88a78b6a166e2e4859a914b1204451c3df0a15228626384d1072a13a244fc4bf0976110c21e81a502b5227626384d309d1226e1a88353002522660e6822d043e0852272c4c709c9) (q (ReplayFast.packedGroup 6 0x69409f4acb80be0fb2564c0db119d173e23585ce9587036c5614ac786760fca562c20b11d92b0e0e888ce95830eac27d4abf928e108a55ec10b137708744dd821a8b5706ac25145838b0616aa55dc13508852ae619882fc93c304dc4f04ab781ee01e402a4ab58012004414f4155880e05521c5c3a10e4d0e1619883ec87070e141c1838d07151c960ee8218870b1c941c383848e4b1c941c886f495670acc2204385870a1bf21c5c38b0df1133e26984cf0d812ac605c81fc955f131c4c94aad8a0a108a555caa70216086a554c21b03bb07740ef8012954f03dc03c812e8b3b08642ce84c4954b0a5c551c26505f91a7e234846b0d3d1a76234846b08ca1a72550c477136d2a7e221843f153b0cdc1594a7388fa29ca54dc4df081e131254cc8d70431111e25f84bb088d233610e88cd0435111e0ab8446914f229c27246e78dce0f34300471988ee26d2309c1d704720862305c61307960f3430546138e320f4c309461789be28ea307c60f0e3a0f4c30b460f87960f343074a8b87ae0d3c018802d06e527de23b8a8a8b43106c4fb85a0952f00c415145cf844a173a54ac07900a129f648f8a7c95270ccc2544a9187be0ff248fc91f0965242648484b2951f02044b481c0951b01ec25640578052015a52dc3db14b52a2e28684a8951311042568a190ac52a1e233846b08d21a6a257c333095d2a161ab80e1077d2a0e0eb822e950309ac19782fc94ff0bbc01282f294fb0ccc24a451f8806119c28f44618806119c2304a7b88a619e253cc063048529a61168a6894cb13445324a778222090248ec91d09d1267e1f385b50b0e267a53ac27104ca108a539c28f136929c6199849094df15d42da84ea8b33101c26d843c859b0b342cc4a6d80c204ba535c3a907f929a62b3889c94cf041c0334a65871a264a1a1c07306850c261e9830894c70e844ff40cd81fa0332526c07d127d04ce080813292ef0cdc4bb4a1b88ce29324bdc08112f51476168851c911b286c44649dd889627724afc06f12bd27ae0cc89ea93db04344f64a6188f212ca4f8c3dd13e128d61918a3494270f9c5094a5f821202e24ecc46713b1043e048810e8a7701ac29d48b38a1e22ca456c4c71159297617e834f04ca0dca52dc0db077e130c10e4a59867206840334a57866a262a291c523114129561d183fc94a7075c0ff4033806609d41784a51832e05820afc13502bd293e0e8821a9033214c430845f1031293613e89d88e3f119423484670e3d292e1ee836e94931354268873e8e0b115c3824a4789be0ada39bc45708a2116c39b4a45859621fa521c4870e19286626f84070879285632c844f0ca90b3650a82cc8b3328543c785990f21285650c8a149483194c382c45b0cf909ee13e827b0c9d1c0e224845708aa1c2a380c7050e061c024c3c077130d28fe09b814e947b0d3c1df4a3b898a170451cc40f002528de28a84ae946b097c18082f691af04f446b4557821201e42ab4a33838211ec0e44a31810204a409781c10392123e1f08513142d12362468065091d28be0158050945b0e241c783950e4928ae0958991025128a649f803b00be002c1594a2787c60dca512c0ed00a527464e883f2944711f44554a2183560894125487f90fe0b5c16e888a90ff21ec171887e810b0f6418d401d803a0212441c2d50f0114761648882868f14741a34a1f82c6226250ec4d109d12236446887d05ca21fa446c2db05ba223250dc2c505a20b3c4424a19859e0b2c1688892942f11ec28547898f120c143a34a15942a0b84171888c942b221c172888a91070b0c3bd44178806119c20b4445858a220a220c44509721102509c481009e0c7a508c3d70a15283e23c82fc941b11dc211420d89ba08344fd479385960b243c94a0b88fe142a504c20f13f5281e1a68358940b0f6c2854927829607122acc4070885150e2ac8248821f043c05c408580de03fc073895f0a8602121a1c343007b249c2c0401f803e00f215ac3370569280e031805f025d280602f805d0929021604280e7019d04fe09f815a849f093c10c44b1805e0a84152836905e512b62568505096100f603b803c93ff159c27545a3866609c417e44618b9a168c230430984520c224dac407084515ee211803113690c2623a80410b9a15ec18449ef8902013c0c24947850a0a540094849800e251a3b4c8490ed20b1442747e989b627ea1cfc4c7073e0f344c947a187a2027c4f7479d8fd21e84180879c8fd30c0c18287e893fb136c27a49fb8a2213d24fcc4c303cd27de2c6835893eb11dc28549f387ce0c6a4f8c3a306d9264e4c985ca89b3100c20b41ed89b207b24f7c34d07120d6a489c5cd047e1282486c5cd082b167c20a4215844208522c4c5890b950d8e0408667026a244c26f8197029e07040e28477080e108c12881cf12da13140f3820106c603cc45a4667832e14822e2c02b00a909e6333865d04f2194210ac46b02c617144868214828713140a1821c93db0fdc1f649eb810227a6085806693cf02044f2c10d00cd278e19b82b893c306540b549df832a05dc0b649dd88b211543844703889e114c225870293b7089412449d9880610624ebc03102a51e5e18183010f2d275600a83030089274e0cc82428abf157c1a249d18b2e173a4e7c031002508be206815589be1312099c18f026607ac1178154817b) (ReplayFast.packedGroup 6 0x130421e47bb817e1eea43fc2d110fd2e1e1ea83c2970b0da41514b8388fa108a4dbc47b136d11a623483d30ae92d7e5af83bc930b0a1c17d8984970308a41e685749183119c46044e789a6139a391c3a10e452dfe48484a88957122c2554b7d89be081a0f5c80d0fbe07ac41f4b7b820e24ca5bcc1ff0406045458f80b88ba700242e94b7780fa04aa484c33912112d0e0898b4296eb0f941b94b73906a10ac3ff4b7185f609ca5b7c06b00692db61f1837496d72dac33e868708921a0a5b5cb6b0cf6113c33c4b6b889611543404b69834e12425b3c01500852d9604380ce96c7064429b4b6181c611fe003847e842f073410b4b5f8226038a23fc00f0541067623f8422827b04f40ce815a865f0424553426b865e09ac15d4b5d92862d6e0e78209005a079a55cc26515712d6608a80ba926b08c44cb893504b92d5e1ce83d1155d2d56191834484e312fc1df83c304e22ae2350c3a1073a1a825a9c3e3063d2d4610488ec91fb01d419388fc969f00c40cf409195520244009442d885a10a4426416582ca2b0a5a6c10701c528f623c8481038524e603a893884ab0954285458387ae28f2217c583085d2d2e40481eb107501c6038803496931f5c1bd883495570f6c5554b47852228325a2c477167b0a444da4a6b87be29aa06cc3db01b12cde233841a93730f5c4dc43198112297a18bc3190a120c5a599c02f11a202ba2b3c1d503cd139e2b384e69213066c4f347bd921212a23b2c7bd0eca02fc3ee488d80c2018c24842b5911a1df415a8790961307cc2624a6d891612b2532c4090516108a120c119048124a626f8442803f052c00f47b187962992393c05d14d91c7621586548707004c06b8aa8838f05340e3422f839e08ba00fc477003e15fc38e401f88ee15fc1c184770afe007c38ecb3701561c741d9829b028e0ec4588471d87660dcc2bdc353115d0ece145835106e503564af84ac803f007c3454055821624a4097401f966e007c23b814d028e15ec18d801f1666053401d8ac308ee0ecc06a871908462ce420487b10f220154446869881ab007c59b8b33029a11dc4d281470af6234406a871c8af711dc59e857b08122d1238ec8af06aa2c2238bc7170e4e0f3c38e4b4581b2004a5a1c119043520b606b80a101ed1ec641687b102ea2cc440d4b41879219ba59fc081025d2cf659e84090512108a59ec8af01b3028406c80f6967722f42204b398cb6114c342495f80ca257a59bc507054e0f84599cb330102240c0974b35804a00ea481c061120525ae500896a92bf017c0e0401b8036257a599c51508ee2812598c13702dd2cb623b851509652cae0e881e6833f0994009401f803e145423b8b0c82e3067c0b84385840607fc08a80b8803f11dc2bf801e81a3068c0ae4049870a0f0a00fc01f0052051c4578993014200ac1ab80d1009204ba590c1a709290346068810901352a9608b809a94df019412047e3898e29ba00fc01f08ee102421145c585f60c5215ac2c30f05015615a84ac80570f6c1ab80d900562ae41e1402b87b60efc06c8012803f11dc00f851302962cb200fc02b00aa007c457899306ae17123e0c7e30f81171605081e702aa084200fc01f02e60a2403c85c48d93088411286c8803f00ac552801f0516051c58841c7915e264c595401f954a052c02a802b003e2cc414f804916420f9c48b81c700ca2c6a590caa50296015400f8b31095a12241598b209663098c590c2cd0d312c6e1598a88954b0ecc14b814b0b8a017c03d8aa516362c82597c4df16321312596c4b3123e246a595c0a103cd2ca6166865a964f28042564b2584c6264a591c63f0c8a08b43264b21869e2c2258fc203112b0254262405588ee052c02a807b038201842bf812e911f223c3c9889496270b24171876080ab11dc0a584b30a26141c256802b1402015414488af014203645894b1d8142004a4c9c1d303aa004a267c4c7099e264a58cc1d916312c6e1a780d49633076c0094b17892a12b2415c7d506f620aa589caa714062c4a06ac3db078603541f68b15867212b2589c06109292b1e1e58ac68e2f0f241e5871696230f9444d801301460dba3f1c7e3017e1dc2587c4e109892c3607a850a93e7013c4f94b0b89ba2c2a4d9c3e113650236046808f09892c2e0ed81fe942b04341f64657942a195a584c3db0779258e26884e6846308c44b14b0787c22642582c38907261b62581c33505e51bee1c383910df51be61c486f896030e241c986fa8df30e4c37c4aff932a265a361c2f314fe00e224ec4d30d850d1e24e834695fb017402d824295f7098c15b473d889a1cf257cc45908aa195a57bc0ab15b52bd605987dc9437166c50d4af389be10fa479c50f11e515fe28983e10a1515de2bb857e95e3136c28783a909e52bbe1f2836e94cb131c53241af893e06ba51cc40d14712bb654d801295d7036c10d4ae987022b9e05589ae95cb00c41508ae38022053a26cc46709b12b8601885d095bf090c0d381a308812b7623c831e89b313942da859b09b12b6e10881e6953304840334a5383ae2a645294ad9841613e20efc1df11992b5e1f38ad295ab1434479c4dd11e5274619f89d08d4f119423584670d4d2b4e23c89b68287050c46648c19182106a55ecabd149d2aae06d8aaa95a317041504acf81661ae228fc4c90a3d168613e85a0959b))) (q (q (ReplayFast.packedGroup 6 0xc444d4bd191360dba5e7c373179b0d4c1a88bcb8292210e0a280128f57110c0f347a988fe273a3c4c10901751d1602f806302510c16182865f8cbe0c0c18087a88cbf210c18387aa8a87197c3c48301060e1d12182c7ad10a20c1442241cd845a150c0e64bc98e0a216a197c0bd065d2f1e05584c315b52f1609380669787123c5614bc184222caa302c3d1079e18125dfc47911c12ef62698aae94b7134c2dc465588961952074c04101d1268e0a48a5b1346059c3ce413188fa04c25ddc10701d604a258ec28702811f3612887cc814f029c58e4bb98a2612a2579c15715e51d0e04480b88127024c05c465f8cbe1d0a5c4c47d12a92d2e28a89f495d7285c0a74acd8712281a4d6c3d71359235646a83a50976292a237c48708dd162e0558bb6882b162c23684490802105252acb4b0fb929160e88aea92fb02ac4fc8b7489ef136c27b488b87ba29523bfc3dd07f91286232848709411a0e32c867d089a1a0a222c77f0f1e11144454443898212f42618443159a2e223c3c03112f91dfe522877f0f0d26fe14883a709e6141428389be976f0f941ba4bb5897212ec1d388d295f30f4404f835a94830c0c29d47058e0a2be4520867a8e0b1a1c38286588e5313242658728976711ec4ac4bb187462ebe1ee83748fdf226c1b947bb87ae0dca3cfc4c50f3b0d5c1aa80128e370e5c3354097855e025c009427b8f3a09ec3cf83070fdd18a634386290356192a30ac10d07f9181e3dd875c8c07185430683cd0e3516e626385b882a303840a845fb8c0617ea152c3d3079e181a012c02505492dbe229885a885b2184216880c963f08f40ee89ba96132c6458441d583aa297a31ec6350c7a0e5c3194a2f8a260f7c259831b00f61ed2460c4bd098210fa3dac31b145e0c52354c46708d61aa22adc4c91181085e116855b042d1d2e3a580c30f69180e58f860296cf0f342814b5f845a140a30ac3cb07a6185210bc22d042d2c7e11685f4957f13040ed8abe831f06440c787fa95372d7c1e145ab87c6259a237c46f0b551c0622887008eff0b243bf498587ae261249cc329127100ae006802a95130e8c4774a7b89022382472c17b11c929ae00a8b6e944b143c535499d87ae2672029c0f100a51bee0ed8b1e8b43119c2d0402b800e00aa2e2c3d90b891be637d86f891cf076454d487d88b229ea43dc26304da0dca3c1c8bd06351e0603c8a2485c300b447342d382ea2d9a129c2530a1506860d08994858f12241588a88857f0b4c15f82cf058e0b043bd42d38f060b8416d82d30f010b8643d82e10eed1e0e3c1887c9523144c54841a3834605824b9c47b12e51fc605987f0975b14540df82a693e7136c2cc8559034a23d22e4c2f50b920bca443c3a711dd07b608689f2839b07340f647b389961eca291c3d1013e148c1ad47838f06221a5d5c34f151617424eec51513b92ea639f84870e811bde26484cb0ded2e9e1478a0c96ff2dfc25946f5871e0e241c986f4970b00bc5c24ba5847a20ea5d1c13d132e08740d188c78222090a3f3c3a5118d1de61a8857a871b1c4c1c686fe894b129c252850a8bef13040ed81d90bdb251c50645eb8bee17b410f85ea8bef089411085f68cbf1dec181877884f71e743f3427984f609e432f4ba184de0aca5cfc009001a02ba4b4c05d12d109e613c827b04ee194a13dc27b04f12bb61ec831e8dbf08b436f40f7805a00a407b494192822c8410c495b839e08be1178aec80a701e4013c02700a5229e0ea80b68e7b09bc15b473992b613d239bc35706aa22ba39ac993098919e633c844908a2194a33cc65508ae19e2380c44d0cf5114e38087370e72116422987348e731cdc39c84130e6e1cf220dc41b08b2229a569c3e315a52db623c85131145139e11684e6944f145423d81bb0965279614c8a268b13141c18f44b5896a0f442c447b387a2027c2c44723873a1c8a3b2c33113c91d36282825c8e931d943a487b3018a1d323a4c0c301821d224f9c8c507d927a6030815c93bb06ec12e4783857e0b5c3c14703851a2db22bcc29106e212fc5064359870e0d3413e83cf06b1106e22c841a8a93001c0508ab68a8f141c28283148a6712044f94105864e041429b40cf834e27a2001c32700de0c0c06785490a8e15e429982f7000601120cbc1970ac62d440e047018e022774381870e973b098c159491183c2273a01ec01905ae00f22b9c025007100160c48325059210ac1a485810ae62444002415186ae026a04bc097013210ea000c071000205425cdc2fd07b20efa21dc43508761312223c1d9088e2a6a5ccc50909652e5e1ee8372972b01cc02c4b55866e0aea049c093112928c603f8066939f17044e749d186721242444c05d00be124a3e6c10b146100d60398034869301d424f8348857f0afc3be82cb11010afe15f82c50f151f1e47686ed805a02ba36bc6ed0dae08b4360479b8d7e1bac11686d48f2f1e5c3e347998f321f34182879a8f330c1c1808798807b01cc01e86e586022d52368c21d0222086235dc6bb0da208b437245f98dbe089c10f85f88eff0b2c15f877e807f01fc01f478d8f1a0b4444448dd879627421adc34d070e0d6a44cc89d11ba22624e4c513139126f614889bd13e126a61ee83a313512e4e1d18a4a972311e42544b8f841e1fa25c6c3d50a1511862648460971712044554b89897a) (ReplayFast.packedGroup 6 0xe1e337838708b21c6413a84e3003e134427485b50b0e281c1e885e88f3b265c467811115bd188611482270c411c8e0a584588e370f5454d46d5875e0b32364c29f0bab098c1664223844608842ea46c78a262982348c21f044a1a42356c6eb0d561b540b1c16311311a3e51c843e8957107c255466985122e0a2f7c08d015d111e223844f0bdd199e1318a9e888f1194223465d88ee0a3c5764655852e2e0a329c79d0779189e334844f0cd5185e32e83d30bc1177e1e785de8c17182c22787228c171c6c339408980c2016c0e240098012022424845f78bee113c33883c90cd117de33983c90cd517be235862689231a142278688888f11ac3564009839e0024205c40709be051c0a6879e84a70c14327424182b21242044c0090296002423b840b12b2144c48f88db001211dc205844712b22d6c5a88209028e152404482410cce07f41ea825284832d4423b8b5b028e15240448bad09be0b1c0a88237048113fe003829b09fb299421184bf09722f62223c00916721c640188447001e099c4ad44478e3200c420384df153e2c640ab879e8147028c5ba440b801211dc22384fd168e102c14884bf14ca0fb43dd44fd89fa002422384e309fe0eb450189150b9117ae2f482270c9913fe23b8bad16b6051c1d684ff0a93251c4d0842289ff145400786c316aa12a227ec009088e17dc23b89b509be101c14a81470f3d12c6028890b164d12ae1af84c4888f111c59c444b88160fb2223c4e30012111c00f812c888f1c64018840709be11dc2238a65163202c2223c4470e3200c423b89a511a2256a223c7190062101c26f8289153e055c009808d16a110ce11282270bdd10c61e78aae8833144c5cc847914fa28ba1ffc69304421b1a1f8c5eb17b6088c114868e87170044005814e801300241abc3570cfd0cc62c1833104750d5e2258684849721f432a887d0ca507064d68b610b0500260048bd5144e0702120c1cf123108ee1a783d71536022c1e142398e56080a0e0c4df04122d6c5ae8a45029d054628a88d90956019a0a1c05b159502d645d84ac8057137c0ff820102b202d40334009801205440e7800909be02c40048459097e1eec1468009097e116413a814317260ffc1f489af00560e0426884e90b6a16f42cd859703820fc433b41438012050c0a8c4df039e02b40528a390161050e22c8009039e050c1a78583133a0f5c1b9811105260a3430b810f14ba05445374143839e002426f80b117aa002422c814309a20e040e784bf07fe103c20683ed0b060f5c015810f06e62df413a8433095a13a40d485b50b7e166c2b4864d049613fc11384190c31070627e84190c15050e26f8009039e02c40e7800908b2137c5ea840f0a921ecc5eb82070a12141c11c84b281630d3c262402185260bd4010837480ff24541784037870e0e2a004c45909be2f54004803700ca017c24482b1066212b4223843d14661034254850700ca017c519895f0292004c01c82f100fe212201bc00904822852012c4b105e10026120845909be2f5427183ad001212241588bd70a9210f2004c24109c60eb45ea8459004a05640ab8549006e2f5426f8459039e12b400481490f3d01fe48b831a80130704004814e806f249448a82f2804b2f5412084df09c628b40a18459075a073c012807f0456134427485bf0ad200dc2628357134500de32689db0c5500260048007006e273c17a407f839e134426f84c509d216cc2c880b0804b122c25f840d08620bcc1778a7f121e009451c803908f201fc259850706362e6c070810f14ee2df20a1cbd509be073c12084e3075a116421f84ad097e10340a1823916fa066453b8b9b078908e611c8903016a052451c4239817206f447f414389be10fc20784bf095a073c5e3823b047228c40de82f5028603844e74549886a10cc1798a7f119612b21dbc2390476019a1acc6c90c55090622c8bd50a9212242458a83048224941fb892a84832a0c0e78bd50a92122c28984df06b20904103811701720f54006800715d50d6654181cf17aa152422c851316da0f5450b83b707022b241ac43b78912073c1ea8513142e122c4958975076e233a541cbd508b215240e78a8307021224245811d16da0d62541c48b09122dfc4908945019e24945be492b95220bcc1778a7f004a2124132803904ce016c54183d517b924865bf86c28a932f5428984ad1772142423d84df1722240c4af85488e57073c0f8892101710d663958a1d0b6a19bc332858706b115260e789eb010224ac0948207021e152405c47b3897e10341b783ed815a1eca089c3ed02260f0a5eec06702462a6a5edc2270bd5116632d84590cfd2e662898b9096ff144c0408b9907f92a46289847916fe2a425ecc2e106e51cae39585230c312f5e24482b10881291600681d903fe29141014bd58cfe115434447b3814a004a1a5c34d0f6502c626f834b097e130c4948207055202c41bf4bc783ae086c087820691cf055c494402b869e239c5ba8293051a0a0c0158012934705240a289a2948b08dc05c49a38f3a256a377c0890405181604580ae854b181415286ee846308c4392411981b6074452289a3023226ea47cc10b11f204aa36fc0ab178e292a365c7130d671c1435984d30e0e1b161ca84d88d5f1b2c35786cb0dbe1b12365c6cb045a1aca486c4c9121916e61e685b897a7)) (q (ReplayFast.packedGroup 6 0xf3c330828f170611f420489550f65116604c83c7115d0f4615782f0878f0044136889e82cb0f440b2803701aa0a440a3814d113627c41e3800908b612741c08447155d0f1e1e3860308fa116222dc29106e2234c20483ec82cb0f44223803701aa002424e845b0c220d641ce8a7302ca2aba22dc009006e12741e8844708b62d5c313445b87a2111c06a8a73072a00dc0b28009093a2aba223c03701aa116c0a5844688b729cc0a5869c87a300dc2f283d108b600dc06a84c7114216d42348a890cc1116e01b835709a619cc1e683a108b50f460048037093a1794335839d07a200dc22dcaaf08ce19ea225c4c70b9616dc50e441988860abc4c943598bca113c2f141658c1a05921abc0090c7506d63eb80c30eb9059638a83d30c2100de0108357006e008406a800909c6289c1ac80d5004200dc0b28a27036a129c1ffca1707ba04b2179c1d107fd06d60108a27176604b20b2ca270012138c25681b502ca051418f82af07da2b6a0b2c4c3097a04fc4604119932e1b44121403780420bcc2478021144e00dc0108a2705e6002408c40d3949e265c069816500cd0d5e0a5835681bf037c20c83c109862d0a20cc0df07850ffe0de81770da10bce2f485230cdd00de00484e3042200dc1d6800905e62e920dbc6cf079e1b3206ec69107fd028e35c86a3143e1b8a010c021036e037423b844b01aa06dc06e80a308321a7c38b8ac30042002401b8215099d028e23b83e5168e0a4427f84bf01462682225cbb912b204944b5441981ba06dc06a800909c60f9c5d3840916961eca0dbc0d5036e037423b89bd0042106428e851317721ef419b83390bd224841c0845a836f12dc06a80dd08960e040db4433886621242ff444b88ee2d1c532844b0af1116622c8372896f00dc0db44b18c4217cc2ed41b7804203541ab85e90cee0f340db84b083bf03840ef44b18bd2116e37f869f0012133a1f8c5d7045218720dbc65d005212c2091c8c5164103761ab802181aa008406e81b7074626bc544812301d60e8c36188b715020bd41b28b86836f008406e8ae9036d0d6610882c7815625f40f382930506264a0dbc0dd004203542688b45036e2a1c56182150cee2abc1e58664836f008406e80d502430a3405589ac81bb048406e8021036e054633783cf0cc9048606e811d968219da06ec02101ba144c06a812108ee0b1c48f811c82430e5401080dd0012138c0a88211036e2a1c090877714da15ea090c4d1024106de28984791732247c244811c82a3008409280dc8223029c4c981e681bb00dc08880dd00422b0c06a800909c6054438c82850f65054654382f3036e134c090c215155d044601080d50242044423b82c702360542088c02115860854088431f895a158c22042158c560884322411181ba2a1c32a40dd81ba0084561835900422b0c06e80d514e60bcc0db81110ced06de263845b0bea085411084b70c79044633783970d19037623c80210a2a22aa010c11101ba0f1c06a81b7063e183c5478020863f11e4146831f11f60bc4157834f135a02b44c9805112ea2a320dbc0dd0bd20f44337411181aa03741e381110bbe183c01083a3036e06fc34c82b10d85044606e851d0a2a2efa06ec0d50012138c08884770e320a5414281470a92264c06e86170d5a0fc230bc0d5022229cc34f80dd168a11dc30b86bd8a26256448f88da8c2f134430b46ad919e022c5e040dd822203545a28a730e320a5414282c705fa11dc5d68151028e145425489930a921ab40f2873701ba2a941e246ad828e11dc06a89930a92138c0f3808b011e2e1c5d683ad12ee1b0a2f9c2250be51a362698aaf08ce1ab22bdc1d1096b2bfc46388ce82231a3400484e304220442179c009164504462f484b50d1a00242bd82f303a22cac46780ad147e265c0888a6d04850bce34683f10d7900861d183dd135e12b401088b7014a0bcc17a8437164a0d9451d46bd8012131c326862b0c8a11ac281822d0c7d15ee3468a8e896b1af425a868d07e21c8c4ac84630af512d6004868d0eee0fc40d484c70c9a18ac337839d013e247423584b48eef240c595802d147e274c4cb46b78d6e079a391c0090c9a19dc33783970c8a29a431f463d8012138c22d846b0c7a2aba346c5e90d1a1bfe114862a8d7b2cac35bc8ff0dd91a3628a857b08c62384543457b8d1a15ea34cc5150c2a2f12346c4d3072a2aba32ac57b0c5b134c30bc037155d182655d889e8beb002431645df8a2a16aa2bdc0090c7d147630b83d10bbd13f637083d30bfd116e004861c81ab035459c4459814a13f21d9c3e501560ecc2bd836e81ab035432d439f8b6a1bfc3048b810d310e46240896481ab116c39180d4870f21fc28e88830eed0cee589876305a2212a184c08b137503561c380d508b2144c1ee89f481ab0e441848459070e1c6414d847714ca002419d81dd01aa0acc58d879d0916265219dc45909c60c241c384070caa007c1f884d10d3e183c55740d589120352184c51508b20e1c38c829b08ee299418481dd095212242458995043208cc46c8b2c86130c242698459070e101c32a84e3003e1a7c2f486770c8a18ac110839e861311641c3871904ea101c32a84e3003e002426386b70d7a17d4346833b0611212611486928f6708440e343878cb60e1c22dc45b0d111a5e232846b0d2d18361e883cf0c19) (ReplayFast.packedGroup 6 0x15a63c8888505ae224a2aec55d018d159e24682b7112e0ad426c455d89c61be41d7854b8066216a1cfc033073d04ce3ac87570ea204cc3b844e580ba0184095439f8d2e131c1cf84e48a830d740e7839c84e710342208a7104e508e60bb89e0846f073c26f81ff046e073c26f82388a7f04ac03081c4888b09bc0094387870e1112291c9a712c20b3228ec4bf0976182227fc0c705861a2a27ec1e506e621ec25d84bf056e0acc54f806511e913a61fb899c89cf0cd44d343838706139c17182d50ebd139e3b382d7108d133e1b48151850e054225bc85910a2117c40b42c3899e0b0c25b44d994861c4225bc4cf041e1fa424687111486144410784b704ba23140f680810572217c095884f02120dec3f044b7896e083c1ae87e1118a07b442f82b906f6213a267c3a506b10b0e10788b9041e1a243f48511041e0b0c12e88c501020ae449f833b86761d9c42b82cb10990b0e246820f096e0d742678b2b149a0da416188c50571133e25b88f8820f041c2c1435b83a22cac253835a896f083c0e784dd046a08dc2908238894f1304206840f09230fb40f340c79602031a1a0c35d15ea1ac2063c341018e1a2a243c11f01750a7e5a887c709be0232063c20f041a031c14f87e913f6123452184bd10c2079c01680af001e0adc427815f0e3a203a14fc0c7041e08341ae87e9117227ec24684bd03ce293401680af001e0adc161829f17122e12161c7690586121c234c0b30d810b0e3ef87d905861f6a063c61b041a1cb43d0809f0b1e150406380b30c750d061a0820f0d150d062348713092211a41d586f510aa0d04399449d890228aa248c74108d30eac45c445388a62182122c06504890e760f3802d11690e0e42b876305ba21121adc36109890d6610788b886af144c30a899a858f09ac18a40a38706028c009424987e222ba10ac5c5115d05460a881e6813b0e5431f8033013a193410a84d309ca16fc2b48a210c55027604e8688842b052c10a422d92fa0a2c0e3421586b219fa0dbc7df017e1efa027c3e7009e05244168a130a6605140cf40e9828e074459581b71199027604e814b08ee1af4074812c836f053430241638516264a074c09d09c6007c04e84770afe138c10882c700660eb442d40a381ae042c58f409d89c608440198359014606dc0b1809d0dd60e74321409d886600cc26984e50b6a152c0e88b2b16da233c016809d019628fc4cb822b13fe10cc2ff869309fa03a437041b78192058e051812c81bb23dc09e89968193144c1ea8a16814700cc26984e306b213942da855d042211a410a849101922b0c06e80330afe2db42318a5b036e058c05183cf0d3503260198ac3019208b4321421586b200cc271846904920854108823d0f3620fa10ac4e304220524595814501420854509819f0a650856271821108f615fc26984e50b6a161c59580a1013a138c1d680b70fba2b3c10a835a849300cc26984e309ca16fc2b485bd0b2e16d42cd821101562bdc4be82c702922cac4c98275050e196c3cd848f06ae0922248c0ab0f0e25f2234c6eb06b300cc1ac445b879a1f8a116c163045a298c352445586ba1f7a227c7890fe9111e2358b8082a3130c0a8443189c61aca0e6c21f0399092e125868285a701ac1694419881e2bca1f8c4090cd10f262638728873b087c273400183120002001c0ff00050dfe1e785a0865f2404197435d9202159c05b435989a613621abc21f166e1b4c56386cc866311ec4e4423b84760bf403189c106610bbe516885a844305245684215959e0f3c05986b482cb07943f7415183a60fb44f2899281ab0a4c14183ed11362e4a01bc36d06ea0d441f6403382a2052c01b849100660354561821481c3088431540d5801203540a8803307e2134c070816506b20e5427485b50b0e2be42f440e18066088c00480d502a2053420c84e306ae051c1d688cd01c2251c00982af05dd0d662f082290c45088e11185d90452187a1abc14d05222cf428481470fde0fb4157807e82a300dc5ea40c995860372019c009019200cc22786390012035401980c902a211941ab816506b229cc3198631079e112a1acc39d0c650d5e0a880d50066113c23280c90012131c31a8639074229cc46e863085031034157828106aa2dc2064c0c902a300cc22a867e81930d5c06a80c9052229cc019846502a2053414781471136116c1c0860f08950d5e06a80c914e6054438b803308ca054431640c98066113c06a803708ca054433884d3074203245578291079a0a3c1ac4151888e03540a88165852226a44f880a506a222ba0a8c39501aa2ef40b28a7302a1059601b8490819317dc3058aae80670d5c0b2803307ca00dc06a80ab01921c7c353828d179d032606a803702ca00cc06480ab0ce61ec4330828d13590d5e0b2803301aa0aa6148828f81561de45ba40c98066059406a800909c60e8c09286de8067059401b828f0cd60d5c269839d006619cc1e488ad01922abc23186a7009e0d344cf40c9806e0d5c269871f08621982019c037073a0d5c06a8165113a16f429f85b30b2216d42c384d309c62dac004834d01660dfc1548443024a08440f3809d06ba00cc064428f801200dc24e80d5051e29cc2238395155e1c841e7872c851f00dc3138357073a134c223828f0bee2aba147c03706ae134c1ce816501aa00242718447155e)))) (q (q (q (ReplayFast.packedGroup 6 0x56c16a82d70f21056e3c582dd112504d638786f1067e1bf2067c0210a2a05c409a820f019e11dc11689b31581033e067802102e204d40ad8185041e133c4db8ae482e30d640b8418587ca0f9c14e4171819e14540108171003e065c055818506dd065e010801f019e14544b3829c82e3033c01083e507ce007c14e40cf819e008409a820f12fa056e09283aa826b0084099c1250761033e1828021019e0d6400f8515048e08240f28bb70df2285c47f838b016e196c15a8569056e0acc1b1815b084a017c56182dd049a065c4ef8132819f0f6c010ca4d004204d428a817103760d9c4fa80cf041e06ec1d88171026a289c57282570d8d06ee06781e5135e00820b8c135019e00840f2817107ba0dcc1a881bb0cb505c6067820f02e200820ddc25702b506161a8803102df16ac15041358cb6008406781850022051c0f2813b026a05bc2e983e303820dbc25d8a9f037507060108185028e05bc2e980cf041e078c18584e9076105be067820f030a051c38281e5004205bc1ba856907ba0d020b7c021019e083c104816e830b196c01080cf030a08dc01881e5113607041b783e30b860b320e0c237030a00c4067814f03c2083c10481e3090208842708021019e0614018889b06ce083c11b81e303c2053c240820908fe0a8413183b102fa2d3c0f281c101ba2a6a0e0c441111a0fdc12781c0846f08dc01984fe846f061401080cf05160a6c1f684211136083c10481e314960d0406341e3819e083c01083b106ce26420dfc7f305ae1fb20c2c0cf004207944d6416f87620f7427e8386819f2934067413193f622e425e836903cd048e2278754819f033c09880210246145c1828031058616ac572415b870e2a742564131804204c401882c3019e056c0108123026200c40b783dd0fce148c365415b8262008409183dd02b610844c8415b8042033c0918131006205bc28b88eb16ba08dc57d848d059a056a0b7c3dd06d2079c4c984cf13220a2c2414131804226e4010818502460f741b58361074a033c28b85a903c60a7c0df81470262264420e8b0e8263033c091851702de00841ee81bf02620e0c11d825314e2066c0d3825c84772cec40c84b70cbe00cc378416f82d605bc02e806100ca24d20dfc99109060c5c45e83870d950616010812307ba0dac1b083a5019e078c0c28155037e08c60e588bd133906fe246838709b2195c4304185874a0e2c5ae8237056e12341c3815b89b2114a091c15b004214542d580cf024600c41618ae4824700840918171876226e2091c8b902b61fa428a80cf004227ec25e84b903ce02b41b48a0d071628fc0b8825d024612b20b8cad3037e08ec462823082b705c4010815b030a26e401882c306822dba0c2c02102e206141a0827300620b0c0c28bc886830e4c1c642c3828e0a2c2184273804205c44dc41bb95f60b320b8c3b102b70b0c01040cf819e0c1457d833b0cb5049e1c3865a819f00840ad88bd02e2145c13981bb08f627742578127019e28da139c149028a10c400782651136145c4e3895b03021d3414f8b3b034e09ca0b8c15b004205c40dd834082e300840a28149086209944dc81710a120d6a218c99309210d060d984a7117a29c421e844109be158a0adca2702b605240a2814b00420c141a0850509021d3423f82a11136256c131829f0862110c22081a713a21dfa221c3690f5510c60ad8305068205240a584810542098c5948b8f07610d0601089c702920514010817106822d440f38b2508850d060c28149028a052c0f184e304420a8426f8263059a10c41c6834089c70a1c1f6436b93f20dca1adc149028a129c5e7889b03c60db4262831d89b60ec2182c3830cb5061628884f682e300841d8851109b6097427288c50216263c0c2835b02e1056e0a2814b004206ec0c081b312161fa44e383b1060a0c745a881e702b612f4260866708850c760c0814902960dac18d82a104c62ca2182c0210fd20ec4382890b063a0c14379842b872615a218ec3e30639030e40480c30fa501665ca805900d61eb2213c427085210ac42744279006109c407448790ae211c18387ae889f200c1658806818f031c3c84363910a2204171877c83a700bc2f7408f805e0a8a010ca4d011e121c271802104ae12b4596838b153a2ca2010c48709c6023c010850908ee1adc0e9814f0cb6002c22782cc8043150424384e306b21be40478515096612a412884e7029a0d8c0fe8a550aba0b34358802110b5157654e89e304c61c62273c6b703a6053c32d800b153a0b32271c08f075e0eac10789fb07f212f455086b6890f289c047444f8566139c46240c7818e1f421cfcae305450a7e2b188f704b9023e526808e818f02fc227408f8aba051c06384e30df200cc1d787910296023c20f829f073e121c5c487f5166615ea1cfc4d109c61be41d780330afe206c2b3839e8aff13940b54567859a22f4448845f04c62a7444b429f818e138c1d786f90066082414f848d15f6225c16684d8811f15740a680c709c61be401983af0f22023c2b384870fea216c0f2857b817e1f422b3c0c70aba13440a584e30df200cc1d78569073d023e06384e3075e1be40198b51039e02bc007808f02aa159a2bcc00f001602ba2aec0c709c61be41d780330aba2d6c01885690861157606384e30df20ebc019855d041210c42b485d50545) (ReplayFast.packedGroup 6 0x84404f802102c60e94096416387561434010874512d20fe450b8a8f162d027e010821102321434002809f02c62b4c1ff8ae482c70a745b6812c813f0794010809f175e04b204fc021025a0464002809f019223fa04fc021023229340f2809f16da001405b8162813f027c3a282b8830b1f043a580c501821d3a0b1c6510c5e09e405983890fd504660028021042204640b18b3515f600c4054839f029e196c09d821b059902a60f08031028a02a427884ef17161ea2054c185032e02a45c584ed02a5058e0108211149a07840b1865a846f2cfc03081c882c704cc2778162843713c4277835f0e71078e59a82cc8377143c45240c7800e031a093c24f0599046608c800500420844093829d00622a5c0f0839f0b8213b4452812c824f008410881e511aa04b208cc021042204642778a4d03c21cf409341638e7a0e1a0afc7010cf21a0208cc005004208440f281190a1e04b208cc021042229340f0813300ae06ec09688a502be046401085f90d5e08f437b83ef0e8a25a415c81c902c6118c5c641c98102072208cc02112d204640be8b8c8377293401088ff071602dc15b82bf0e8a25a40dd8493047a1abc26c87c30fca02fc3ba4163854a078c2818b0480af0dc41ba84bb0a0e13ca002c02104220014286814b0042015a002c005004208440b1821b09e213bc511829b156a2344488421b8296058c1d9800515f62cd40108211084226cc56186f50435058e00282370042084427884ef02c60eac0a681e106d625ba0b1c163095508de0a581e5000a2bec59a8021135e078458081bb04370b3411e848d046d06ee0108384800b008410881e50296001414781bb09e213bc1d58a4d144626cc1f0814d03c21e24149841d0e7a1ce41dd838706c61bca0ddc02104220dbc00281e5149a123409984d9149a052c0108ac3047a1abc43b87c3018a1dd2002c1e50296008410881bb09e213bc52681e1000a015e4fb896b054d001639e8387028e05341c683ab07de136424680210296070c39e815f00ae08f4357887910e6204c414800510d9015e0a5836b00ae051c0a68021043612d4032879f08120bf41ae438d87ae1fba0ddc021042206ec1b7c50d136228320ddca4d026606ea04fc23d013d06ee246802103ca052c0a681470376078426c836f070b25a425a436f847a0dba0ddc89b06e1027e0dd85fb0dae1aec155809f07361f2a1b7c6af160221da1b5c47d11450d8e3c080ce86bb033c32741cd8c5e191c0e6864085cb12ec172432b90060cac40541ab8c4a06ac33d40d189ba034218dc4dd0a1e13d2119c233111d067e0cf831a86b72dac31481c306b9089e1ad851f0c96089c2f3435d891a2ea4418435b8cea0f342f3435192660972068c1cf06a223b40a280d086a3073c47f82c3870a16b4290820100c202e2068c2c301a21bbc1c242c3840207fc4f4874283db0b0c1a5410783da041a1a5cb0b15610126087804885cb12fc2618b78822f043c08b834a81530b94588829901520dd21a5c3d706950c561f1831486970d3c024434782ae0e121a0ca710a650c5e25f8b96861700cc26886c485df0a3444589f117620ed42d4831685bb119c4544115822a0b72172c3511639076e5da89be8057076c01542df87120d2a16ec72b16b106660cc87cc83b3076455f418d831a0d1a16dc19f0ca50b6603288f0858b0d3c4d6897f00910b0e08481fc822f045c2c142c187aa0efa15ac5c1053f22fc208429381ee2ada141c0ab179e0a4c1418842853708b41d9828f03c212aa10bc21f042d0a260a48145086109ee0a389a10bd909ce58185c8849b2db41d682ee8443144c1d183dd049906fe0df8695037e088212cc47904af0a345a9416b80c205ac368421b817a26ec08a821a819f033c2a180bf04f5093e1b4824e84a71dcc43482d710e1093e2bc808e849b185409441bb849e09340dd424f90c61dac167886682c70a6c0b1424d85b60b043b6423b85ba0b8c432423980ca29e211bc6af09b221da119c78d05c61e4c3c24221844e17c2104ca5b0d7d078e43a8827102221bc002886a836b06d441d41c1877e0f142848a93173506fe11482250c0106ee3b882c510d5012602483be82e308cc527415b828a052408841518c0e1f5a074c0e90d6d04d611c8996826710ac0ad82e505b20b7c3bd4131837e1d4a067c7990f2e1f12063c00f054500865268021024a0084067820f018e0eac098897c819f008409980c786b200840b88135018e033c14481c6819f00840b88135018e054409283410062033c151800f04ce06ec4ad8b6e8377031c1ae874902e2008409a80c702a200c4151826504ce03ac4c6415181560542063c021024a07941048021026a033c06382591445031e1a08705018d04d60b88021032e0ecc4688ab5169e10844d2813516a2008407980eb078504d60dd802102e2065c1d980cf00621be42108b070d92234405b8134837700840b881970766033c01886f908422c1c36488d10412079405b81ba832f061414e85d301562f4c1b7417182e200842c586f90412056c0cb871282e305c4010858b0df2033c0e0812506ba071c1f8815b026b152c09a41c182e200840a5814d028e07041f38956838300840f2858b0df2056c06781250f1206ee0638033026b1ac409a87f0832f002442d41718042162c37c80cf0e0a15a432d415b86c6)) (q (ReplayFast.packedGroup 6 0x42405c80830036200402382e705d20114404404792c222f440580031009011606287548083066c1998944806b01a400d88010ae61d5401a82e3101900d602080e50f4601a400d88010ae61d543fe8031006a20141328a6b0a4a14bc16980450ff500d601a87d302121e8c034801b100215cc3aa83030646007201ac04101ca1e8c034801b100215cc3aa80150ffa01bc05f87b7005e203417180350a4a14bc4ea82d3100a1fec1328045826e0442020c7fd053e2034034801b100215cc3aa87fd0f4601bc02282e314d6177438885290a56146c2b080471296202c1938349068a0fbc020812d048e06c2023c20500661962022c2bd0ffa006c40087a300d21d5400a8035008a14ac4a582e70ac20cac1a483ef025603e4085805903161ffa022c7551012030c06283190f6d007600a80350a4a14bc037804506860394498401b80d2006c15e82d7127e1d5200dc7a300f601f403b8755060e01bc0cc87ff003605cc02385350a5e15842d3834507de125c11b801d126603e41098177031d007612d8173008e14b43ff807701fa063c0c98179101e142c4e6890901de1edc405801d0fed03f63ff806f0a6e040407e829a803706643ff8077060e01bc034817101ca006c29685350ac20d1424b810482e306643ff80770eaa0c1c0378069151e05d42be856102e20684082c1c5030e06540cd8537020a1fec40780fd1016117c3fb83b91009068608f806f11b206844078193020a0fac40541a1921212941fc821682e32a3c0cc87ff12662dec07c853d031e05c459841758b4e0d141f784970a7d01f603d87550ffa1e8c15183070a62160429d893902e605d40d0880e80f7008c01c407786520c9c4078909101500e601c806984c201a426084bd00be016c03e8755012627b4061406980fa1d54034880900b6030c06287430f6d01a603e80790f46201c03b8803064a098402f805d0eaa279c3fe806905fe098403c87a3100e0c0c40283071572200203bc26104e2201c52b8801101a06a43d1807700f61d543fe8989093e14a401e8593100a09ac212803308b906a60d4829283770ca40dd41a984c2295c4008807060e017c40682710352127c0e582eb0eaa01a401e8329100a203c13583b512e9072e0e58ba10e2210dc2564261900e017c02d805d10160c9c03e898f01021d543d187fd04c201a6138880700d22034535849f0abd0986130880300b6017402f8807131e1e8c17f830315022012130c05b00ba017c403880b131e1e8c1308805054a016c02e805f131e1e8c04087fd04e6016c02e805f131e1e8c03e875504e214ec151853084c3201c04087fd00b6017402f898f0f4601f43aa832704c20c0c1538a410a5a15ac17b42a780ba09ca152c2ff060e2a8c40042a38a4e29aa14fc49f10190a6e3fb810f0fa50a4e04087fc851f03143db427382e605d44ca87fa84e3201c40682e300fa1d520d0c1a10ff5094e28689fc849f093c0cd8340849f241c4f7409b8e8a25a45338945013508ee41e883506ee20ea10dc4db09e5085e28983d507f908461d48273144907861af82a2837712641a241ab93422e0a0d2c40709b62a7c47a8065034a0acc2cc41979492092c38687070e26100416e4185841600120b5c4db15aa143400284f4823306ac32440f786021b9412f856c81bb11dc28687bc81b314142c440cb958605b2064c0f7147d02a61d187028147028c2bb8a3481470c8c18085a6813f2324149405797762af2002c0210422001426d81e5013e015c20381e10192046426285070a1e248c22c8aa680af07940108211013e001405184db03c2015c01880a9029e250c09d811880af2dd402b84bf09e20322051c0210422027c00284db03c2032c06e8119081e103425f8021014605240b584b500ca2e8456f859d0881032e0108211000a136c0f089d7149a027c0f280cb075613cc0998507065e0612065c021047a084400284db03c2275c526809f0a1e03240658b2301c5032e0cb8021136612fc1f084db01b206ec2e880f7019618bc32382170c81036624181490306036451c4197897e136c28784f307c22b5c1fb83bd117a168c18f41638302070a071c25304761dbc16a876a813f0084108800509b6058c27880c9097e101c206809f01c600c415083910ba1038e0f28021042200140b184f1019212fc20387bb013d03260f084db0e72046428e88f500ca2e8204fc1e10042084400284db13ae07840108211000a136c04f87451741027e00280210422136c0b184f103c2032428e809f01ba11044c0888d0251027e1d58021039a17e4357809f01c606ec47f83f7169a0b02071c6f7004217e4152819681931474262840d0042032406e84410912122c25a847b05e612ca064c3ab16da13141ea8b8d04e2032447f871b01c6018c50741cd949a0e1a0cbc3f91332140a0b1c0210422001426d84f30a1e058a0c2c23d0d5e061208cc4c5078e2a7a04fc6db0dba1b642fe846d05bd00160108211000a046428681e5013e2b5c0cb897315ca26b20cbc1970232008404f81e503c22f0c555419782320084108809f15ae001414e81e503c229340cb84ef07561cf41f0848f05260e2c1c380bd053e0eec076835c832f04640108211013e2b5c002829d149a04cc01081cc82c70084096409f813e078408c80210e8a25a455e8a6701022c9a04fc1190042) (ReplayFast.packedGroup 6 0x14ec19e885681b31fa410686390166115206ac17d147d03461fd812c819b11942ba40cb83ca056a02cc05906b10316007828911fd030e0048962818307445d140bf861619fa05ac3890cd902be56180e8814f060c58640a38346294412e409f811603ac3764075843e2d7a036c7a500ea01b43a3403787ba035401b408f8cca0f4c2f48087874a2b9a042c915010901560ed8054806b082c068402b8e3200ac01a408595e20842041c26703c101f615e815e80f70f941414077881e239a037c0fb16c901a61eb82c480b7053413d40598752008202ac185045900d623b80550e320694145803480ab0fc40d2405188c2244c180890c80930a3417785a901b1011e09880bf0f9e0b5c3e440458faa1d6c05f87b8808313740e789d6807f144c23b803f123e12cc1fc814b12da236a01fc4770a26085c1fa84b3094a12a200ec06300b601840868a671735004e00e8041177e2b0c1ec8013007e14540e88add00a2017425a403f803a0f6401f4013803a0f64009803f80522b72009c1d1003a01045df8547008e01045df8ac3003a151c00682fb002600fc02a81d101d204ec4ca8b09043100fe00e8041177e0f6428a8479069e26b40068045007e075c545895b062a0be417d894107da015456e891b09590116020801d001a11e410a403f977e144c00e834f0a1a14540a0804115860744545814f096a22fc02e805104b200fc18e824a807f0274561873b013a089a00ec041177e145400e834f052e0a1c14c828d03ba003401f895b174628fc25a899700ca069c559403f977e144c00e8299050e0a5c14681dd0a1a08c4022899d05f22504256803f032e0ec41664045803a2efc2898299008a012202ac1690c2501260208ac307b211e43da8a010091003600681de8097109c21640478776233a00ecbbf0a2611e402080470039012623c8a8d0109011e561814300620144042804585f20bec1dc8979155100765df850d008e0f24289811d00822b0c28a801d006606fc35485cd0b3e09d44ec867c803b2efc289827500822b0c28a850d00620e2c51f872504560f2408e801d008a11ac51684b10fc5011635084eb0b6a166c20b843313fe1a4a00ec1bf0d520074022404787b22a1412440458dd21b9c2ad40418092011c1ec80450096037c0208055037a02d44cb4055808e01140bf8b1500810126023817b0089011e0238a7b0a2a144c096404780820bec1dc89ab0272029a020c04107b20ef41aa8045009a2a14421404588f20212020c3d9150a0bec5e5403982de2a5a01ac9b513e600c4461402b85ce27ca013c10b16ed007633a8ac316ce179a00dcb2f027d005e5b9883e8007201c0018017121e1d5200bc01b002e000c034801d02560fe41ef8809004e0a3a00ec01b002e000c085810900561f4c09680bf129225c43db401b80d2005c00d802b003a04a2015c003121e04243e980030eaa030c05f83fb0f6e014c45285a8803b006c00b800300d2047c00e8755005616a454a87b7000e02fc05c87d28057000c00d8517119100764c3849d11f5006e00d880300d2005c09581090fa604341bd880a802f006c4018325000601a407880ed01ea1edc3fb801d0eaa048c05f80c5002e1f4c4048109005604bc01c8035022a02ec17281ed06e60eb201cc10901fe202c4828095009100d63aa803504aa25b43ff87fd03162e5201ac0690b5d00ae00180f10f6e00743aa80c5101203d403483fb0a1600ac2d788008057000c07887b7003a1d54062880907f60fbc01580a3100900ae00180f50a1603c4076830f013d007648780028037000c4878003003a1edc2d480f100a601a400d81090aae254c095401b800600743db80530b5212040b980f10eaa006c03980690fa6030c4a5880b101a0c9c081802b061a28ac08587ff12161ff40c581ae805716a4078805312a2242c2d2401d8eaa006c40082d700e602fc3e98a5f001e203400e826b16aa20144078301146a15dc0dd401d8eaa02fc3e981090176075452f801d101a00241728069056200ac4ba8945076e27ac407823500aa12b424c831b0d0d007608780bb05ca22f415683350789006e001806900361edc05f80c50fa6202408482e714ae02ec08782e5117a0f1200dc26300a603c42d48311062628ac08480c305ce0da40a5808e8007006c400801d0006018c01a87550186262c001810d1016200c00e837b0fa500d600d880100d215ca001c01d0fa6006c40080031012030c06087550f6e154417483791005000e00d8801006a00743e987a300de01a41768755017e1edc01781990ffe00e40948b3f1776039407983f707f61fdc285880b010e0c9c00180cd100a1fec132819502f22aa40b640398036200401a801d0fa60bb43aa80bf0f6e0da4017803907f204944b680af0842060447f4039806a096c00e87d300d2006c40082ed0eaa02fc3db81990ffe04043d1806f0256039407589cd0fee021c01c880b064e03343fd819502f2032a01cc06f00d2295c4018325019a1fec0ca8a590eca203c40281930a72275200ec03500721d54023804502461e8c0848077017601a44068009003a2014020880f084e110424c870b138a1c2201cc1090172001c01c4047857a01143d18035021201dc05d8069101a002400e88050082109c220873f116625ec1a5401d86060072022c3190f6e1e8c08787f701ce))) (q (q (ReplayFast.packedGroup 6 0xe2c4a181fd004e0bc446282ba80830bc414683e3058d00f605583a700f60d4c577403b88a2196a002c007000900e619e865a805f0124054402b88060142014c021000e0272011c415140d003e56a8029001e27dc19c80dc801f00ac2868477005e076c1078a09029a016c25d84bd001e079c0e38605004500be010802b95aa00ac0a5802912d627da015c4770a1a12ca014c02b11d1008e0e08a750789007e01e875c803b073c205401b86161cba00cc33912f10006203801b033a007459884230a0a27f45068001001229cc26f801f00fe0ac41578a810872008c01481f9003222ba014c74d011224b2011c62902c6205440f845f1049007e20384df0df6156415788ae803b101c00d8a0d033a137c529801d03f6156421f82b116d10076203801b09be06740eb88cf0406055c0f3802d012e01fa00dc01b050a0a5458c84df080e01dc21080190a91006e26f8915050a0a5458c8155080e0b9c00f88ae800300740008a731502214c42b840700360b9c21188470a0a0c044fe86628037006c000829110b613e405a401b803610e415782b1080e137c50682f500462c645b481fe8037101c26f843f143210640ac82af080e10fc5398a8100520b9c174801a8053101c0ce88d71031006e203843f05ea0a5400d8947003f025404687488003000400ec07700fe24543b3842103b2101c26f8155128e025404681b6803302340f34001803a12142038a7305620abc21c800310ae0e5415e841303d2216c17382eb0846211c3b3846305fa0064039885301ee097c18084eb04fe16ec2b78571047e153c2958001094500762038a7309be10fc50c82b1055e0e5442d82e7033a235c17e881880231a242a6862a801b02841614007800e196a005c4df1252090421e40078016001c0e6400b801a001c00584df002200740fa8558803b101c26f81cf02aa23b40e785c106ca071c0e940118016137c00381cf00ee00444e780c513ad004600f800b003a001c00681f5125209a401c8010803f001c59a82cd0016001c00681cf166a01dc00e870509be170400f81f5088224a40f88021005200c44eb82a10122093c0688390805312fc570401f909a1d9c167885b170a079a00ec4df039e082c02084f906be129c262400b803a00d40e7801f003a003401781f70b82002c01080070062275c15083e3005205141c88bd107f61462014c031166a00a2017c8ed0017007c00e807d166a001c017884d0ece0b3c0058b6e805f003400e8b35000e073c0fb85c1170a0b3200fc01f005e2cd40068007039e2b5401d824b008a02ac0a9829d03ee0932022cb35000e2b54093803b807e16c4166401f8076008456a801f007e04b201dc00d11da07dc56a8007039e2cd416685c100730ec428980310071004659a80070599003659a8007059a00341058021000e004426f801d0076092c2668b3504ea0e041d78367076201141fd83f70a1622c41198463147a0d6c20d8119105501162e9847f00620fdc16d403b83c60ebc1d88b6d06622b9200ec421001a082c59a8007059a0ebc1b3894d0761004659a800d0416004400e80070da900760a3841f00620a2c44d8734802300440188b35000e0074014c5d101060b3200ec1cf13ae051400e82b4802300c40e7801102a600440038029006201dc0a74029801a00440f281cf028a1ea400e820b12ba0ec4240894e8023073c20f80b1000e00341058b350da9003659a80070675002e1b483ae800f002c0148011000e098c52381cf00621112003c263001a291c0e78021000e2e7457d82d9040e10d43cf40118016098c52381cf00762254008403b897e002c4b088bd021e0f12014c03b001500465ce8063017100361318a47005200ec006801080772e7419b826308320ada014c263008a098c52381cf004200a410e803b03ce0514488809901ae026a01dc1cf043a098c017808b108500a61318a4702ce004400382630296239406a80c705420f8c3c14011839e273a005c0290022003c0e7826d001600ec11782b900ca05740318ab100be24fc13784dd02660ebc1d883dd02c900ee014800b00760e0c0e781f304dd00a6014804580be0aca014c029008a0edc19b80a300f207bc1058a47056e0ebc1d88a9f08320fb418b40458052008416c82b2805328a409982b300c601e41058a47075e0ec401480930e860c5a014c07904160ec41f783af05660c8445e8a29056e2a7452381cf0042081c21d815701c6226c1b0801d029a257c256870502620404014804500da011c067878f031a1e52051ca4d026501e6526838280e304d412e401d8292226a00ac0150fd2289c00e8689091a010a00ec51106b206044b683f9003a2844560401d8a2227ec1ac81b9030225b403884bd09760d641d383f90a22079c4e68579013e04ac00e83c480e328144a540438086209424f88588087126424d8820802b08341ac87e90a2205cc12387890fbe028c001801500f2010c4a5885d00e2040c1288823031223f442b4071802a14440bf825c8087005428880a6802b14443f4820d122a028c00180d90ece1e243ef8359144e05cc12387af002a01ac03881b90366094441f81910202008445980df01ca046c0218a990a5a0c845b140df8f5e252c462885d0926012c43082e7065a121c49d40718ece01ac00a800310461a240c481ad0aaa154c293852f00e2) (ReplayFast.packedGroup 6 0x5600483a50cde0d341d48381001a199400a867f06fe006c015868502d61a2200ac0030012003433283a50cde0f3c1d48031159a1634265850f0c9a173c31583d51415004600881c3105d00360068009030a0002009c0090002004c0c2400d810a0022005c00900060e9c474807304420d5c59340078012082c00040038012083c000c0090006073c00588ed0142001c26e82c3068e000446f89150196273c1e8400b8006003402840038016000c012804300122e3c342400b801600dc00a89010fad005600a800308d10056004800b004a094c344883f171e072440e849f1071000e0058015004210940128161000600d40058a4d0eba109400b85c70089005e0058a4d005e1d7200ac009084a0094005801506b20814023849304720ce419b823a802b00942128161005a009421281610016005400b849300c60ce419b80bb169220f200bc425002d005621280150012009c00c83a7004a1094249888900c608e41228b2b0012009c4fd84bb025603cc04f83be802b002401283a7092a00244e184bd0472091400a80ae802f125c00b826b05ce0bac41b8833003e20e2023c025084a058401640438216090a016c003001600b401ac841085220fa016c003005a10a442b8199095a24bc411402d90c2066425680430d110096004802d034e23dc0138025171e01a4272868500120f6c5c789fb009612ec13583bc80430084002823c805f20d40238838805b0024005802700d220f403080bb0fae040c0c3806500ba00942888351122a097407280d30eba066c420832d0c0e03c44bf87a70ff201ac017806e804b009c393400b8012009c0058511045600d412e808100da002400580490012009400583db03ce03ac1df84bb13f50096004800b00420d641d3802709ca00b401286b7097a2822012c00900161444115825d0302272c1ec80570012009c005822b0a2209740108359171e00d4135893d09ca00b41d38579004900d6004800b00420d64013803509ca00b41d38057173e237c00480150015015e004800b0092079a01ac3db0012002c013803500d200841ac83a700ae027c0f384c30779015e013803500d20f0201ac00900161444115811b04ba02040338071006a0cd44fd84bd03ce25fc07983c0806b0024016800b0a2208ac12e8081004200d40e28ad7141212f448a82f11306079a01ac009001600d4024c4bd13f500d6004800b0a2208ac12e81e7030203cc4e5402d8012002c288822b04ba02040078926801b0834004400b801208ac02484dd039e2b5400381ff0402003456c8157074e2b141ce802d0e8602840888a3900c60abc005400d801201240e7822b09ba080400480350012001c0e784dd0002076c562800d073901260248b2280a3009c0964049801208ac5278b2b000a01241d3809e80930024595802d0456265c09b8a4f01160014024894713422ab427d40498456265c09e8a4f017a01240f5863e809300241158a4f017a13e44cb8205027a009c0288a550d1219fc224838f0e61009e00488b3004e012401f80051645009e024802680a724dc342404980b20022013c03f004e08f457e8b2b03a2015a022c833008a20e2013c027007f23cc00440278012143c0138037120200fc1d48a4d07f2142c2108304804f009c01bc1e7114e017a013c009009205142878901007e0e941d488a500a6009c01b404991fe02dc024805f922a0542024c009071623fc05b803f07522e1400483a9149a0c1201fc8b7036900de13c8832800b00240c28b2b0aa200240c28005006e012442640378012061401b8049001206140028760806f00240c28005006e00fc4254005800a017a03bcac30259017e00481d1165600b40108007018201dc26d82b915f6017c49f830480ef09bc39e8ba1153a018c184868e80e700241f283dd06b204b2036c76500d30184471404d885e1282024c04d006e01243b1404d809a1d9a02dc0db03a2032410e40518c721a242248636807700ec344404d808e215a024c2c90cb5011e165865a808b0b5c32d403f85c6196a01bc2d10cb500ce155865a8057115c32d4029889200aa004c0090d1500761f482168037113432d4009808a002400d8ac30066131c31585e908d6111c11485b90b6a134c061863e803702fc00e800907de00a40a5801b002600cc111860f0c56199423a83a10fc50076185867f0c8a052c070814b00120fbc08e866f0c560e5c235844a801300dc33b809d017e193401f86890296002400e86848013030c2dd823f001211bc3154037806e19da022c30b0083052c33f4037805201041d180bf028e00da020c395006613ac2da85870cde1e8409285e8806309dc32d402f8a8a084a013c29d0062031c1ef8481033d006e15480288027221c47783a3051a048400d80130089006e345802f14e6010435388ef074604841c0802700660c2c00d8501008e186200dc0330d4e006c22d8618808f082411486aa808b041c0344041805e0a0414689ad028a0fb2017c8ef07460a341f18041121e00ba020c34f051a26b401380a509c201044c282e080830a344d680ad014a06ac01384e1175500be01782f0804f009c2408257121e0a3402080270902095c02683e3051a2f3c0228bcd06d9011605281cf06c208ba017c34f04d6267419a8112804f0a34017834f135a2a2c0e780ab03ca029408b822f0492)) (q (ReplayFast.packedGroup 3 0x16c09640058006132432680010cee001c31f83cb08e201d432280770006002432680010cee0f2c003863f099211c403a8645000a26dc344833f001600f4337839907e6286c2ca400b800604b4000c009000206140048003001a1994008867f08e213245788685002a19bc00c8087001617ac344805300510056004803f0c7e2bc434284d7001a004433f80150cca0f3c13e834d071202cc56680230b0a1a242c8801d06f900460048003002a143c007821b0d0a005c0ed866f091a24dc0a583890021005e004800d0cca003c344850f002a086c342803900761354019801680330024006808e802f1a2449b84050099) (ReplayFast.packedGroup 2 0x2c1ed80030012193400080050cfe003c34480070c560894510856500160154337811d09960332003c041000b000c3268001000e18fc26480050cca004c08e800d0016119c03a804f0c8900360018001000a1994009811d0992104c32680070c7e18ac23980750c8a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16635 : (runProg 6 (evenMask 217) (s16635,get4 s16635 0) p16635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h107 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u43 := (R (R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s16635 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7589 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1390,(R u57 Z2509 57),Z4989⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z7808 u104 104),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,Z1739,(R u126 Z2818 126),(R (R Z5184 u20 20) u84 84)⟩,⟨(R u7 Z722 7),Z1925,(R u62 Z3193 62),Z5693⟩,⟨(R u82 Z1115 82),Z2242,Z3691,(R Z6864 u104 104)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7692 u28 28) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u62 Z1509 62),(R u82 Z2605 82),(R (R Z5060 u20 20) u84 84)⟩,⟨(R u90 Z472 90),Z1761,(R Z2899 u64 64),Z5270⟩,⟨(R u80 Z798 80),Z1977,Z3335,(R (R Z5751 u63 63) u127 127)⟩,⟨(R u71 Z1171 71),(R u12 Z2261 12),Z3782,(R Z6912 u104 104)⟩⟩,⟨⟨⟨Z267,(R Z7740 u28 28),Z267,Z267⟩,(R Z1603 u127 127),(R Z2662 u116 116),(R (R Z5103 u20 20) u84 84)⟩,⟨(R u12 Z550 12),Z1820,(R u121 Z2962 121),(R (R Z5502 u63 63) u127 127)⟩,⟨(R u65 Z853 65),Z2047,Z3439,(R (R Z5872 u63 63) u127 127)⟩,⟨(R Z1229 u84 84),(R (R u109 Z2345 109) u125 125),Z3866,Z7141⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7768 u28 28) u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u1 Z1672 1),(R (R u53 Z2740 53) u61 61),(R (R Z5145 u20 20) u84 84)⟩,⟨(R u109 Z644 109),Z1836,(R (R Z3069 u107 107) u127 127),Z5602⟩,⟨(R (R Z968 u67 67) u84 84),Z2166,Z3613,(R Z6841 u28 28)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u126 Z2390 126),(R (R Z4911 u20 20) u84 84),(R Z7256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7593 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z1421 90),(R u121 Z2541 121),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z7824 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1744,Z2857,(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u80 (R u71 Z736 71) 80),Z1950,(R u126 Z3207 126),Z5699⟩,⟨(R u7 Z1135 7),(R u43 (R u12 Z2246 12) 43),Z3710,(R Z6869 u104 104)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z7704,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u62 Z1520 62),Z2620,(R (R Z5071 u20 20) u84 84)⟩,⟨Z484,Z1765,(R (R Z2925 u104 104) u116 116),Z5301⟩,⟨(R u80 (R Z805 u76 76) 80),(R u7 Z1987 7),Z3357,Z5777⟩,⟨Z1182,Z2285,Z3823,(R Z6993 u28 28)⟩⟩,⟨⟨⟨Z288,(R Z7747 u28 28),Z288,Z288⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2667,(R (R Z5121 u20 20) u84 84)⟩,⟨(R (R u12 Z570 12) u28 28),Z1824,(R u62 (R u57 Z2970 57) 62),(R (R Z5520 u63 63) u127 127)⟩,⟨(R u90 (R u82 Z907 82) 90),Z2055,Z3449,(R Z6738 u28 28)⟩,⟨(R Z1233 u84 84),(R u62 Z2360 62),Z3875,(R Z7150 u116 116)⟩⟩,⟨⟨⟨Z334,(R Z7774 u116 116),Z334,Z334⟩,(R u65 Z1695 65),(R u62 (R u53 Z2780 53) 62),(R (R Z5152 u20 20) u84 84)⟩,⟨Z677,Z1848,(R (R Z3094 u28 28) u64 64),Z5641⟩,⟨Z1060,Z2177,Z3619,(R Z6847 u28 28)⟩,⟨Z1341,Z2401,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R Z7267 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7601,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1445 u76 76) u84 84),(R Z2556 u117 117),Z5018⟩,⟨⟨(R u65 Z424 65),(R Z7838 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1752,(R (R Z2875 u117 117) u127 127),Z5229⟩,⟨(R u71 Z745 71),Z1968,(R u126 Z3303 126),(R (R Z5706 u63 63) u127 127)⟩,⟨(R u7 Z1146 7),(R u43 Z2250 43),Z3716,(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z7732 u116 116),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1581,Z2651,(R (R Z5091 u20 20) u84 84)⟩,⟨Z493,Z1797,(R (R Z2929 u104 104) u116 116),Z5452⟩,⟨(R u80 (R Z810 u76 76) 80),(R u71 Z2018 71),Z3375,(R (R Z5846 u63 63) u127 127)⟩,⟨(R Z1208 u20 20),(R (R Z2293 u76 76) u107 107),Z3854,(R Z7032 u116 116)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7754 u28 28) u104 104),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u80 Z1640 80),Z2672,(R (R Z5128 u20 20) u84 84)⟩,⟨Z626,Z1828,(R u57 (R u43 Z3021 43) 57),(R (R Z5550 u63 63) u127 127)⟩,⟨(R (R Z938 u3 3) u20 20),(R u121 Z2117 121),Z3545,Z6760⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u62 Z2367 62),Z3879,(R Z7168 u116 116)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z7789 u104 104) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1704 65),(R u62 Z2789 62),(R (R Z5173 u20 20) u84 84)⟩,⟨(R u80 Z689 80),(R (R Z1867 u104 104) u116 116),Z3116,Z5661⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2186 u122 122),Z3641,Z6852⟩,⟨Z1373,(R (R Z2477 u16 16) u64 64),Z4935,(R Z7283 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7650 u28 28) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1495 u94 94) u125 125),(R Z2585 u18 18),(R (R Z5046 u63 63) u127 127)⟩,⟨(R u65 Z431 65),Z1756,Z2884,(R (R Z5257 u63 63) u127 127)⟩,⟨(R u71 Z751 71),(R Z1973 u104 104),(R Z3315 u127 127),Z5732⟩,⟨(R u71 Z1163 71),(R u12 Z2255 12),Z3763,Z6895⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z7736 u28 28) u104 104),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1590,Z2658,(R (R Z5097 u20 20) u84 84)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z1816 u67 67) u107 107),(R u121 Z2955 121),Z5467⟩,⟨(R u82 (R u65 Z845 65) 82),(R u71 Z2023 71),Z3384,Z5860⟩,⟨Z1222,(R u109 Z2336 109),Z3861,(R Z7126 u116 116)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z7762 u28 28) u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u80 Z1651 80),Z2680,(R (R Z5136 u20 20) u84 84)⟩,⟨(R u109 Z632 109),Z1832,(R u57 (R u43 Z3034 43) 57),Z5588⟩,⟨Z961,Z2157,Z3572,Z6825⟩,⟨(R u121 Z1276 121),(R u126 (R u109 Z2382 109) 126),(R (R Z4907 u20 20) u84 84),(R Z7249 u28 28)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R Z7796 u116 116),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1724,(R u126 Z2812 126),(R (R Z5178 u20 20) u84 84)⟩,⟨Z705,(R u109 Z1899 109),(R (R Z3121 u116 116) u122 122),Z5670⟩,⟨Z1106,(R u43 Z2198 43),Z3670,Z6857⟩,⟨Z1378,(R u80 Z2493 80),Z4967,(R Z7353 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7590 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1391,(R u57 (R u53 Z2512 53) 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z387,(R (R Z7810 u104 104) u116 116),Z387,Z387⟩,Z1740,(R Z2821 u117 117),(R (R Z5185 u20 20) u84 84)⟩,⟨(R u7 Z723 7),Z1928,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5695⟩,⟨(R u82 Z1121 82),(R u43 Z2243 43),Z3696,Z6865⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z7695 u28 28) u116 116),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u62 Z1510 62),(R (R Z2607 u116 116) u122 122),(R (R Z5063 u20 20) u84 84)⟩,⟨Z473,Z1762,(R Z2900 u64 64),Z5271⟩,⟨(R u80 Z799 80),(R u7 Z1981 7),Z3337,Z5769⟩,⟨(R u71 Z1172 71),Z2279,Z3784,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7742 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1604 u127 127),(R Z2663 u116 116),(R (R Z5109 u20 20) u84 84)⟩,⟨(R u12 Z555 12),Z1821,(R u121 Z2963 121),(R (R Z5507 u63 63) u127 127)⟩,⟨(R u65 Z856 65),Z2052,Z3441,Z6723⟩,⟨(R Z1230 u84 84),(R (R u109 Z2346 109) u125 125),Z3868,Z7144⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7769,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1689 65),Z2772,(R (R Z5146 u20 20) u84 84)⟩,⟨(R Z646 u69 69),Z1837,Z3071,Z5611⟩,⟨(R u53 Z1032 53),Z2167,Z3614,(R (R Z6843 u28 28) u104 104)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u126 Z2391 126),(R (R Z4916 u20 20) u84 84),Z7261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7594 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1424 90),(R u121 Z2542 121),Z5006⟩,⟨⟨(R u65 Z418 65),(R (R Z7825 u104 104) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1746,Z2858,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u80 (R u71 Z739 71) 80),Z1956,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z5700⟩,⟨(R u7 Z1137 7),(R u43 Z2247 43),Z3712,(R Z6874 u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7716 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1553,Z2623,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u90 Z485 90),(R u43 Z1773 43),(R Z2926 u116 116),(R (R Z5302 u63 63) u127 127)⟩,⟨(R u80 (R Z806 u76 76) 80),(R u7 Z1995 7),Z3359,(R (R Z5778 u63 63) u127 127)⟩,⟨Z1197,(R (R Z2290 u76 76) u107 107),Z3826,(R Z6995 u28 28)⟩⟩,⟨⟨⟨Z289,(R (R Z7749 u28 28) u104 104),Z289,Z289⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2668,(R (R Z5125 u20 20) u84 84)⟩,⟨Z599,Z1825,(R u62 (R u57 Z2971 57) 62),(R (R Z5531 u63 63) u127 127)⟩,⟨(R u90 (R u82 Z908 82) 90),Z2083,Z3452,Z6739⟩,⟨(R Z1234 u84 84),(R u62 Z2362 62),Z3876,Z7154⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7778,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1698 65),(R u62 (R u53 Z2781 53) 62),(R (R Z5154 u20 20) u84 84)⟩,⟨(R u80 Z679 80),Z1853,(R (R Z3097 u28 28) u64 64),(R (R Z5642 u63 63) u127 127)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2180,Z3620,Z6848⟩,⟨Z1358,(R u109 Z2429 109),Z4923,Z7268⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7604,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1461,Z2560,Z5036⟩,⟨⟨(R u65 Z427 65),(R (R Z7844 u104 104) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1753,(R Z2876 u127 127),Z5241⟩,⟨(R u71 Z746 71),Z1969,(R u126 Z3304 126),(R (R Z5707 u63 63) u127 127)⟩,⟨(R u7 Z1149 7),(R u43 (R u12 Z2251 12) 43),Z3756,(R Z6881 u116 116)⟩⟩,⟨⟨⟨Z141,(R Z7733 u28 28),Z141,Z141⟩,Z1582,Z2652,(R (R Z5092 u20 20) u84 84)⟩,⟨(R u43 (R u12 Z503 12) 43),(R (R Z1813 u67 67) u107 107),(R (R Z2930 u104 104) u116 116),(R (R Z5453 u63 63) u127 127)⟩,⟨(R u1 Z823 1),(R u71 Z2019 71),Z3376,(R (R Z5852 u63 63) u127 127)⟩,⟨Z1210,(R Z2294 u76 76),Z3858,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z7757 u28 28) u116 116),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1641,Z2674,(R (R Z5132 u20 20) u84 84)⟩,⟨Z628,Z1829,(R u57 Z3022 57),Z5566⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 Z2119 121),Z3546,(R Z6762 u116 116)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u62 Z2368 62),Z3881,(R Z7217 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7790 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1706,(R u62 Z2790 62),(R (R Z5175 u20 20) u84 84)⟩,⟨(R u80 Z691 80),(R (R Z1869 u104 104) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z5662 u63 63) u127 127)⟩,⟨Z1076,(R Z2187 u122 122),Z3645,(R Z6854 u116 116)⟩,⟨Z1374,(R (R Z2480 u16 16) u64 64),(R (R Z4936 u63 63) u127 127),(R (R Z7285 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7683 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1496 u94 94) u125 125),(R Z2586 u18 18),(R (R Z5055 u63 63) u127 127)⟩,⟨Z436,Z1758,Z2885,Z5262⟩,⟨(R u80 Z787 80),(R Z1974 u104 104),Z3326,Z5735⟩,⟨(R u71 Z1165 71),(R u12 Z2257 12),Z3776,(R Z6896 u104 104)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z7737 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1591,Z2659,(R (R Z5099 u20 20) u84 84)⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z1817 u67 67) u107 107),(R u121 Z2956 121),(R (R Z5472 u63 63) u127 127)⟩,⟨(R u82 (R u65 Z847 65) 82),Z2041,Z3385,(R (R Z5862 u63 63) u127 127)⟩,⟨Z1223,(R u109 Z2339 109),Z3862,(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7764 u28 28) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u80 Z1652 80),Z2683,(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u109 Z635 109),Z1833,(R u121 Z3046 121),Z5592⟩,⟨(R (R Z964 u67 67) u84 84),Z2159,Z3589,(R Z6837 u116 116)⟩,⟨(R u121 Z1277 121),(R u126 (R u109 Z2384 109) 126),(R (R Z4908 u20 20) u84 84),(R Z7250 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7798 u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1726,(R u126 Z2813 126),(R (R Z5180 u20 20) u84 84)⟩,⟨(R u7 Z716 7),(R u109 Z1902 109),(R (R Z3123 u116 116) u122 122),(R (R Z5671 u63 63) u127 127)⟩,⟨(R u82 Z1108 82),(R u43 Z2207 43),Z3675,(R Z6858 u104 104)⟩,⟨Z1384,(R u80 Z2499 80),(R (R Z4978 u63 63) u127 127),(R Z7568 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7591 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1392,(R u57 (R u53 Z2518 53) 57),Z4991⟩,⟨⟨(R u1 Z392 1),(R Z7813 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1741,Z2825,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u7 Z725 7),Z1931,(R u126 Z3201 126),Z5696⟩,⟨(R Z1126 u94 94),(R u43 Z2244 43),Z3707,Z6866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7696 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u62 Z1515 62),Z2613,(R (R Z5067 u20 20) u84 84)⟩,⟨(R u90 Z476 90),Z1763,Z2908,Z5292⟩,⟨(R u80 Z800 80),(R u7 Z1984 7),Z3352,Z5772⟩,⟨(R u71 Z1174 71),Z2280,Z3799,(R Z6987 u104 104)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z7743 u28 28) u104 104),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1605 u127 127),(R Z2664 u116 116),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u12 Z561 12),Z1822,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5509⟩,⟨(R u90 (R u82 Z895 82) 90),Z2053,Z3443,Z6725⟩,⟨(R Z1231 u84 84),(R (R u109 Z2347 109) u125 125),Z3873,Z7146⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7771 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1692 65),(R u62 (R u53 Z2774 53) 62),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨Z652,Z1838,(R Z3092 u64 64),(R (R Z5616 u63 63) u127 127)⟩,⟨Z1051,Z2171,Z3615,(R Z6844 u28 28)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u126 Z2393 126),(R (R Z4918 u20 20) u84 84),Z7264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7595 u28 28) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1427,(R u121 Z2547 121),Z5009⟩,⟨⟨(R u65 Z421 65),(R Z7828 u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1749,(R (R Z2872 u117 117) u127 127),(R (R Z5221 u63 63) u127 127)⟩,⟨(R u80 (R u71 Z740 71) 80),Z1959,(R u126 Z3301 126),(R (R Z5701 u63 63) u127 127)⟩,⟨(R u7 Z1139 7),(R u43 Z2248 43),Z3713,(R Z6875 u104 104)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z7728 u116 116),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1554,Z2632,(R (R Z5088 u20 20) u84 84)⟩,⟨(R u90 Z486 90),(R Z1788 u3 3),(R (R Z2927 u104 104) u116 116),Z5304⟩,⟨(R u80 (R Z807 u76 76) 80),(R u7 Z1997 7),Z3372,(R (R Z5787 u63 63) u127 127)⟩,⟨(R Z1203 u20 20),(R (R Z2291 u76 76) u107 107),Z3829,(R (R Z6996 u28 28) u104 104)⟩⟩,⟨⟨⟨Z292,(R (R Z7752 u28 28) u116 116),Z292,Z292⟩,Z1637,Z2669,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R Z620 u5 5),Z1826,Z3018,Z5536⟩,⟨(R u90 (R u82 Z910 82) 90),(R u57 (R u43 Z2086 43) 57),Z3501,(R Z6754 u28 28)⟩,⟨(R u57 Z1248 57),(R u62 Z2364 62),Z3877,(R Z7158 u104 104)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7781,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1700 65),(R u62 Z2783 62),(R (R Z5155 u20 20) u84 84)⟩,⟨(R u80 Z680 80),Z1859,Z3104,(R (R Z5646 u63 63) u127 127)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2183 u122 122),Z3633,Z6849⟩,⟨(R Z1364 u28 28),(R (R Z2452 u107 107) u127 127),Z4924,(R Z7270 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7633 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1469 u61 61),Z2581,Z5039⟩,⟨⟨(R u65 Z428 65),(R (R Z7846 u104 104) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1754,(R (R Z2877 u117 117) u127 127),Z5245⟩,⟨(R u71 Z748 71),(R Z1971 u104 104),(R u126 Z3305 126),Z5714⟩,⟨(R u71 Z1158 71),(R u43 (R u12 Z2252 12) 43),Z3759,(R Z6883 u116 116)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z7734 u28 28),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1584,Z2655,(R (R Z5095 u20 20) u84 84)⟩,⟨Z531,(R Z1814 u67 67),(R u57 Z2940 57),Z5458⟩,⟨(R u82 (R u65 Z840 65) 82),(R u71 Z2021 71),Z3380,Z5854⟩,⟨Z1212,(R u109 Z2332 109),Z3859,Z7044⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7759 u28 28) u104 104),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u80 Z1642 80),Z2677,(R (R Z5133 u20 20) u84 84)⟩,⟨(R u109 Z629 109),Z1830,(R u57 (R u43 Z3032 43) 57),(R (R Z5576 u63 63) u127 127)⟩,⟨(R Z943 u3 3),(R u121 (R u109 Z2126 109) 121),Z3547,(R Z6808 u28 28)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u126 (R u109 Z2377 109) 126),(R (R Z4904 u20 20) u84 84),(R Z7246 u116 116)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7792 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1712,(R u62 Z2792 62),(R (R Z5176 u20 20) u84 84)⟩,⟨(R u80 Z693 80),(R (R Z1870 u104 104) u116 116),(R (R Z3119 u116 116) u122 122),Z5665⟩,⟨Z1079,(R Z2188 u122 122),Z3661,Z6855⟩,⟨Z1375,(R u80 Z2484 80),(R (R Z4965 u63 63) u127 127),(R Z7288 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7688 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1498 u94 94) u125 125),(R u82 Z2593 82),(R (R Z5058 u20 20) u84 84)⟩,⟨Z440,Z1759,Z2888,Z5265⟩,⟨(R u80 Z788 80),Z1975,Z3328,(R (R Z5737 u63 63) u127 127)⟩,⟨(R u71 Z1167 71),(R u12 Z2258 12),Z3778,Z6909⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z7738 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1601 u127 127),(R Z2660 u116 116),(R (R Z5100 u20 20) u84 84)⟩,⟨(R (R Z545 u67 67) u107 107),Z1818,(R u121 Z2957 121),(R (R Z5493 u63 63) u127 127)⟩,⟨(R u65 Z849 65),Z2042,Z3390,Z5866⟩,⟨Z1224,(R (R u109 Z2342 109) u125 125),Z3863,(R Z7133 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7766 u28 28) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1654 u94 94),(R Z2691 u20 20),(R (R Z5138 u20 20) u84 84)⟩,⟨(R u109 Z638 109),Z1834,(R u121 Z3048 121),Z5595⟩,⟨(R (R Z966 u67 67) u84 84),Z2160,Z3591,(R Z6839 u28 28)⟩,⟨(R u121 Z1279 121),(R u126 Z2386 126),(R (R Z4909 u20 20) u84 84),(R Z7253 u28 28)⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),Z7799,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1729,(R u126 Z2815 126),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u7 Z719 7),(R (R Z1920 u69 69) u117 117),(R u62 Z3191 62),Z5691⟩,⟨(R u82 Z1109 82),(R u43 Z2212 43),Z3689,Z6859⟩,⟨Z1388,(R Z2501 u104 104),Z4979,(R Z7578 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7592 u28 28) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1393,(R u121 Z2535 121),Z4992⟩,⟨⟨(R u1 Z398 1),(R Z7823 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1743,(R u53 Z2826 53),(R (R Z5190 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z733 71) 80),Z1937,(R u126 Z3202 126),(R (R Z5697 u63 63) u127 127)⟩,⟨Z1129,(R u43 Z2245 43),Z3708,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7701,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u62 Z1516 62),Z2619,(R (R Z5070 u20 20) u84 84)⟩,⟨(R u90 Z483 90),Z1764,Z2913,Z5300⟩,⟨(R u80 Z804 80),(R u7 Z1986 7),Z3353,(R (R Z5773 u63 63) u127 127)⟩,⟨(R u71 Z1175 71),Z2282,Z3806,(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7746 u28 28) u116 116),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1606,Z2665,(R (R Z5115 u20 20) u84 84)⟩,⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z1823,(R u62 (R u57 Z2966 57) 62),Z5515⟩,⟨(R u90 (R u82 Z899 82) 90),Z2054,Z3446,(R Z6726 u104 104)⟩,⟨Z1232,Z2348,Z3874,(R Z7147 u104 104)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7772,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u65 Z1694 65),(R u62 (R u53 Z2777 53) 62),(R (R Z5151 u20 20) u84 84)⟩,⟨Z657,Z1846,(R (R Z3093 u28 28) u64 64),Z5636⟩,⟨Z1054,Z2173,Z3616,(R (R Z6846 u28 28) u116 116)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u126 Z2394 126),(R (R Z4919 u20 20) u84 84),Z7266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7596 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z1433 90),(R u121 Z2548 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z7830 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1750,(R (R Z2873 u117 117) u127 127),Z5222⟩,⟨(R u71 Z742 71),Z1960,(R u126 Z3302 126),Z5705⟩,⟨(R u7 Z1143 7),(R u43 (R u12 Z2249 12) 43),Z3715,(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7729,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1578 u63 63),Z2634,(R (R Z5090 u20 20) u84 84)⟩,⟨(R Z488 u76 76),Z1794,(R Z2928 u104 104),Z5431⟩,⟨(R u80 (R Z809 u76 76) 80),(R u71 Z2016 71),Z3373,(R (R Z5842 u63 63) u127 127)⟩,⟨(R Z1205 u20 20),(R (R Z2292 u76 76) u107 107),Z3830,(R (R Z6999 u28 28) u116 116)⟩⟩,⟨⟨⟨Z293,(R Z7753 u28 28),Z293,Z293⟩,(R u80 Z1638 80),Z2671,(R (R Z5127 u20 20) u84 84)⟩,⟨(R (R Z621 u5 5) u45 45),Z1827,(R u57 Z3020 57),Z5545⟩,⟨(R (R u82 Z913 82) u84 84),(R u121 (R u109 Z2115 109) 121),Z3505,Z6755⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u62 Z2365 62),Z3878,(R (R Z7165 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7787 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1701 65),(R u62 Z2787 62),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u80 Z682 80),(R (R Z1865 u104 104) u116 116),Z3107,Z5653⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2185 u122 122),Z3639,(R Z6851 u104 104)⟩,⟨Z1372,Z2454,Z4931,(R Z7278 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7647 u28 28) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1470 u61 61),(R Z2582 u18 18),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z7851 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1755,Z2878,Z5255⟩,⟨(R u71 Z749 71),(R Z1972 u104 104),(R u126 Z3306 126),(R (R Z5716 u63 63) u127 127)⟩,⟨(R u71 Z1161 71),Z2254,Z3762,Z6893⟩⟩,⟨⟨⟨Z180,(R Z7735 u28 28),Z180,Z180⟩,Z1585,Z2656,(R (R Z5096 u20 20) u84 84)⟩,⟨(R (R Z540 u67 67) u76 76),(R (R Z1815 u67 67) u107 107),(R u57 Z2941 57),(R (R Z5463 u63 63) u127 127)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u71 Z2022 71),Z3382,Z5855⟩,⟨Z1217,(R u109 Z2334 109),Z3860,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u80 Z1649 80),Z2678,(R (R Z5135 u20 20) u84 84)⟩,⟨Z631,Z1831,(R u57 Z3033 57),(R (R Z5580 u63 63) u127 127)⟩,⟨Z958,(R u121 (R u109 Z2128 109) 121),Z3550,Z6814⟩,⟨(R u121 Z1274 121),(R u126 (R u109 Z2380 109) 126),(R (R Z4906 u20 20) u84 84),(R Z7248 u28 28)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7793,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1723,(R u126 Z2809 126),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R Z703 u94 94),(R (R Z1893 u5 5) u45 45),(R Z3120 u122 122),Z5666⟩,⟨(R u82 Z1103 82),(R u43 Z2194 43),Z3663,Z6856⟩,⟨Z1377,(R u80 Z2487 80),Z4966,(R Z7322 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7691 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u62 Z1504 62),(R u82 Z2596 82),(R (R Z5059 u20 20) u84 84)⟩,⟨(R u12 Z453 12),Z1760,Z2897,(R (R Z5267 u63 63) u127 127)⟩,⟨(R u80 Z794 80),(R Z1976 u104 104),Z3333,Z5740⟩,⟨(R u71 Z1169 71),Z2259,Z3780,Z6911⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z7739 u28 28) u116 116),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R Z1602 u127 127),(R Z2661 u116 116),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u12 Z548 12),Z1819,(R u121 Z2961 121),(R (R Z5498 u63 63) u127 127)⟩,⟨(R u65 Z851 65),Z2044,Z3437,(R (R Z5868 u63 63) u127 127)⟩,⟨Z1228,(R (R u109 Z2344 109) u125 125),Z3864,(R (R Z7135 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7767 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u1 Z1666 1),(R u53 Z2735 53),(R (R Z5142 u20 20) u84 84)⟩,⟨(R u109 Z641 109),Z1835,(R u121 Z3059 121),(R (R Z5597 u63 63) u127 127)⟩,⟨(R (R Z967 u67 67) u84 84),Z2164,Z3609,(R Z6840 u28 28)⟩,⟨(R u121 Z1280 121),(R u126 Z2388 126),(R (R Z4910 u20 20) u84 84),(R (R Z7255 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7801 u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1735,(R u126 Z2816 126),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u7 Z720 7),Z1924,(R u62 Z3192 62),(R (R Z5692 u63 63) u127 127)⟩,⟨(R u82 Z1114 82),(R u43 Z2213 43),Z3690,(R Z6861 u116 116)⟩,⟨Z1389,Z2507,Z4985,(R Z7588 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16635 ok16635)
