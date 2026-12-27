import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37764 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260753) (lf 8781623031379431981064) (lf 155653)) (node (lf 59926672416811) (lf 963882476215304232) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 1026938369496236090) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117024664621449416) (lf 9150639028225121796196) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 647185) (lf 3391869) (lf 7453178242589612261398) (lf 647185)) (node (lf 11437512784544503578646) (lf 1008900880973905964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 8855401031261475225664) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919587504) (lf 1130500273425743892) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416376969) (lf 1116978477548388380) (lf 855777391849848868) (lf 12416376969)) (node (lf 97322144410151951708749891) (lf 8855473077860397006892) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6241820701) (lf 8855491107652069310536) (lf 6241820701) (lf 6241820701)) (node (lf 2056429) (lf 138001058709546) (lf 2056429) (lf 2056429))) (node (node (lf 6375858207) (lf 8634112140179386712092) (lf 8560172049193664806954) (lf 6375858207)) (node (lf 1035945575462789314) (lf 117659958689846) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 107598678076771388835266596) (lf 8486529211176512684116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 7453151213295266594824) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106663500726404) (lf 3440987) (lf 7453205258689818394636) (lf 106663500726404)) (node (lf 1450155) (lf 1035945568885194792) (lf 1450155) (lf 1450155)) (node (lf 7584096335) (lf 1035953265466703930) (lf 7584096335) (lf 7584096335)) (node (lf 1941613) (lf 137999045009434) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 864776894657396764) (lf 7305631313796454940698) (lf 1812111379)) (node (lf 2039993) (lf 8855301941074556616748) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 8855464081656258527296) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603))) (node (node (lf 972878685320429704) (lf 7896107269240841109532) (lf 882809985133166628) (lf 972878685320429704)) (node (lf 55530505183301) (lf 1035927976698921014) (lf 55530505183301) (lf 55530505183301)) (node (lf 105784551419033653416149022) (lf 8265105227498765598796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227907) (lf 1130514568956166192) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 1026915279751708712) (lf 8781560002974881234992) (lf 2617548835)) (node (lf 5973286921) (lf 8855491097756464660534) (lf 5973286921) (lf 5973286921)) (node (lf 108203214755541699262988326) (lf 14362034262) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260715) (lf 891787497707962376) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 909828289194442764) (lf 13221601413)) (node (lf 35737416572945) (lf 1053967664244621352) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107586627) (lf 7896107289032050409536) (lf 6107586627) (lf 6107586627)) (node (lf 16175177933) (lf 1130507969201946632) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981046450943836164) (lf 7895981168451274506268) (lf 8560145018799807512602) (lf 10182981046450943836164)) (node (lf 35738356244511) (lf 8486421102795223040044) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762043081) (lf 8412634141893413404744) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 1130531060154433562) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 828759099599880230) (lf 1286173)) (node (lf 125908377215173) (lf 7896107283534492270646) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212121) (lf 123158993305676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 1130522266477199422) (lf 3293449) (lf 3293449))) (node (node (lf 56628540153895) (lf 12214255656) (lf 1044946176573243466) (lf 56628540153895)) (node (lf 8560262138234951729288) (lf 1116998268757737530) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500755045) (lf 9150666042126304673878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 8781415865796572561416) (lf 3440955) (lf 3440955)))) (node (node (node (lf 24740152582149) (lf 3391859) (lf 7010483405318030360596) (lf 24740152582149)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 8855355995265201438784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943847) (lf 747674512212148236) (lf 16040943847) (lf 16040943847))) (node (node (lf 14295408773) (lf 8412535038512355262492) (lf 972878685319921696) (lf 14295408773)) (node (lf 106115691389105) (lf 117659287601196) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909905995) (lf 117661166649416) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058410315186360) (lf 138001460477988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 1008892084881145884) (lf 8560172046994641551398) (lf 86322065875085)) (node (lf 56630151028807) (lf 112162400469046) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 8412679184486756958292) (lf 15772459235) (lf 15772459235)) (node (lf 3162391) (lf 1130531063375659082) (lf 3162391) (lf 3162391))) (node (node (lf 57727649128457) (lf 105559156588584) (lf 8781560010671462629438) (lf 57727649128457)) (node (lf 128656552321218) (lf 1026932871938015290) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129453998121) (lf 8486529217773582450784) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162439) (lf 7453340364479616499720) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 7305577262904345001996) (lf 286731)) (node (lf 26941055082509) (lf 1080976068271767592) (lf 26941055082509) (lf 26941055082509)) (node (lf 647239) (lf 14362001466) (lf 647239) (lf 647239)) (node (lf 59930564976683) (lf 136354743648356) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1140957193) (lf 3506557) (lf 909809593067274262) (lf 1140957193)) (node (lf 105015642841239) (lf 1080958476085575724) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881943) (lf 1026926274868363328) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007735) (lf 1130534358286712852) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 7822284264148849655836) (lf 101166881308708) (lf 14563942549)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 131954818023496) (lf 15101304989) (lf 15101304989)) (node (lf 1941725) (lf 909820591069544490) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293661) (lf 8855491083462813499420) (lf 855785096081817648) (lf 53330676293661)) (node (lf 4899528773) (lf 12214550582) (lf 4899528773) (lf 4899528773)) (node (lf 127558718603460) (lf 125358553464916) (lf 127558718603460) (lf 127558718603460)) (node (lf 3227941) (lf 7453160220494521352200) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 909804095509135372) (lf 2483101701)) (node (lf 1400999) (lf 14362001448) (lf 1400999) (lf 1400999)) (node (lf 7584096329) (lf 1053968763756265530) (lf 7584096329) (lf 7584096329)) (node (lf 7315742765) (lf 138003608412254) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570256915) (lf 1008892084880736284) (lf 828753601236353050) (lf 5570256915)) (node (lf 32439015923739) (lf 7822320301741961707564) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 9150620994035402981440) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795))) (node (node (lf 32437539397651) (lf 8855337961075482624028) (lf 909834881834975268) (lf 32437539397651)) (node (lf 97926090784102505085681668) (lf 12214288438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15034212566) (lf 117661435084876) (lf 15034212566) (lf 15034212566)) (node (lf 3318163) (lf 138001461477438) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 1116987273641295912) (lf 999903583229689918) (lf 6644097059)) (node (lf 128106595147973) (lf 131953610063926) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 8855446079352376918102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457325) (lf 6494001586253917896712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3359083) (lf 7453367388276404027404) (lf 40134926016521)) (node (lf 11216124826914660876304) (lf 1053968763756265512) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916739) (lf 8486403099391829803072) (lf 14295916739) (lf 14295916739)) (node (lf 15906480301) (lf 909801899774525448) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537312403) (lf 8633850931400998748188) (lf 8560199061995336056858) (lf 10537312403)) (node (lf 1432179870104240158) (lf 112161729380396) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101272277) (lf 112163608428616) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 1130500274231050272) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 8560081975002093977638) (lf 15944730714125)) (node (lf 117111747289221) (lf 8633977046484216512566) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 125358016593996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301))) (node (node (lf 1324114369164148775) (lf 116553870164008) (lf 1071978769453793374) (lf 1324114369164148775)) (node (lf 58829979623499) (lf 109957203165242) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 15033172058) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277119) (lf 7305703361494888349704) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 909808493555646484) (lf 81000834017446539126980612)) (node (lf 12416606357) (lf 819749696221659180) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 954868680159297600) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584210993) (lf 855760903269236748) (lf 7584210993) (lf 7584210993))) (node (node (lf 1252047979033059346) (lf 100066027552796) (lf 7305793446681575456800) (lf 1252047979033059346)) (node (lf 141300197630113) (lf 11543461932) (lf 141300197630113) (lf 141300197630113)) (node (lf 104576584825608357357961290) (lf 1117002666804461640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 138004682096676) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 1116978477548650524) (lf 8781541983078813581350) (lf 990879889489084556)) (node (lf 56630687883331) (lf 8412670160794827784246) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 9150548947436481200212) (lf 15504007363) (lf 15504007363)) (node (lf 3293463) (lf 1130534363252768862) (lf 3293463) (lf 3293463))) (node (node (lf 58827831861283) (lf 1053947873035026472) (lf 7969885260326791331908) (lf 58827831861283)) (node (lf 6241755211) (lf 1117004865827602490) (lf 6241755211) (lf 6241755211)) (node (lf 128108608659657) (lf 125359358771296) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 6272586616372495335436) (lf 548899)) (node (lf 90673421238059478307651596) (lf 1008922871206674472) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 131948912263226) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 9150666050922397696102) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731785) (lf 819749693805658123) (lf 7453250300183650320406) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 12885639232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007715) (lf 1130494776001740822) (lf 1007715) (lf 1007715))) (node (node (lf 12416458889) (lf 8412580074508629049372) (lf 972874282441244708) (lf 12416458889)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 1008927826794610844) (lf 8265096220299510841420) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 17249018049) (lf 1130525563669954602) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046201075363972919820304) (lf 136349911810076) (lf 7453340386469849055280) (lf 87046201075363972919820304)) (node (lf 7047028807) (lf 9150593966940080570422) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616135) (lf 126458065109076) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227943) (lf 828750301493461000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 7453232280287582666764) (lf 4630618117)) (node (lf 1958055) (lf 737320) (lf 1958055) (lf 1958055)) (node (lf 12396716473472877395984) (lf 1080992560946430010) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7315693645) (lf 1130485978969063432) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 1116978477548240924) (lf 855785094605422618) (lf 14161191059)) (node (lf 4362575931) (lf 8633977040986658373676) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769417) (lf 128655746220096) (lf 66526963769417) (lf 66526963769417)) (node (lf 991349) (lf 1130507970409906202) (lf 991349) (lf 991349))) (node (node (lf 85232590831888008332066826) (lf 7896125283639350624284) (lf 1071965570347876388) (lf 85232590831888008332066826)) (node (lf 117111478853827) (lf 7896071254737473241142) (lf 117111478853827) (lf 117111478853827)) (node (lf 1827030) (lf 1080976068271882316) (lf 1827030) (lf 1827030)) (node (lf 3482023) (lf 138003206307928) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 954863182198259752) (lf 972885284000301124) (lf 15235113123)) (node (lf 128106595147913) (lf 954868679756480570) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266394310) (lf 9150611998930776129622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 7453232278088559411208) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989886728896521) (lf 3285391) (lf 8781559983183671934988) (lf 1188989886728896521)) (node (lf 16174686381) (lf 1080992560946429992) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 109964048269376) (lf 1744981) (lf 1744981)) (node (lf 62129856929871) (lf 1130531058946473992) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1286293) (lf 819740897981153308) (lf 828753601639006240) (lf 1286293)) (node (lf 35738356260913) (lf 8634031084182186917932) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101272265) (lf 8412670170690432434248) (lf 15101272265) (lf 15101272265)) (node (lf 1117028512710705334) (lf 1130514567882424352) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 909828290939273254) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 7822338321638029361206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564941984) (lf 126457528238156) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211535) (lf 1130525565414785092) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 125351036928040) (lf 8560172060188781084734) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1053952271081603130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 1080990361923141722) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 855785093397463048) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835717) (lf 3424633) (lf 855785094202769428) (lf 112711552835717)) (node (lf 1507476) (lf 8855256905078282829868) (lf 1507476) (lf 1507476)) (node (lf 972894631594852500) (lf 8634031095177303195712) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107241) (lf 1130522263121756172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905047) (lf 954848888547131420) (lf 8560262115688654241824) (lf 14429905047)) (node (lf 1153027620231053472) (lf 8855446056262632734764) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510321755) (lf 123158724870216) (lf 6510321755) (lf 6510321755)) (node (lf 2056427) (lf 1130507971215212582) (lf 2056427) (lf 2056427))) (node (node (lf 2214846487) (lf 8634085118581622439964) (lf 8560262118987189125158) (lf 2214846487)) (node (lf 12027736550504854519879) (lf 9150539923744552026166) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1876069) (lf 1117009263874228308) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 5903588682303826657288) (lf 3244315) (lf 3244315))) (node (node (lf 10994736881380117200906) (lf 954873077803057192) (lf 8781695121958818873412) (lf 10994736881380117200906)) (node (lf 5167947789) (lf 1008922871206674490) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803301) (lf 128657893703776) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195211) (lf 7453376393276635529224) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 7453178237092054122508) (lf 1597573)) (node (lf 129754184655018) (lf 1080980466318344232) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449862223) (lf 1053965465221333050) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234498250) (lf 131957099724906) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 270353) (lf 15435874315) (lf 8560145016600784257046) (lf 270353)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061472918) (lf 9150593972437638709312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 1130507970141470742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302433935496) (lf 9150449837458353291292) (lf 108863999754276) (lf 828750302433935496)) (node (lf 46734412128323) (lf 954863182198292534) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690034719) (lf 8855392030659290234956) (lf 53332690034719) (lf 53332690034719)) (node (lf 1157561459784024256) (lf 855780694075883568) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 123708011454621) (lf 918828887084204072) (lf 7453376415266868084784) (lf 123708011454621)) (node (lf 7047028805) (lf 125356540198966) (lf 7047028805) (lf 7047028805)) (node (lf 65428391780391) (lf 9150666041026793046100) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522857) (lf 747672307484622856) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 7453277316283856453644) (lf 9463472261)) (node (lf 26941055115281) (lf 1080987063388209192) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107603027) (lf 16107044922) (lf 6107603027) (lf 6107603027)) (node (lf 15906726117) (lf 1130494775062216712) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161240211) (lf 7084324429206577840156) (lf 999900282681540634) (lf 14161240211)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 14564384981) (lf 7822338331533634011208) (lf 14564384981) (lf 14564384981)) (node (lf 8121147495) (lf 909811795379175450) (lf 8121147495) (lf 8121147495))) (node (node (lf 10470252690) (lf 8633995046589074866204) (lf 828755801064947750) (lf 10470252690)) (node (lf 125908377182403) (lf 9150449851752004452406) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338081) (lf 8486511192379956658252) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 1130512370872401982) (lf 3178761) (lf 3178761))) (node (node (lf 55528088969221) (lf 1035927976698888232) (lf 1044943977549987910) (lf 55528088969221)) (node (lf 128107668906121) (lf 1026926274868150330) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 126458199326806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 7231889363602151653384) (lf 3424567) (lf 3424567)))) (node (node (node (lf 221195) (lf 3408241) (lf 7010456383720266088468) (lf 221195)) (node (lf 1466419) (lf 16107044904) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 8265060184905422045248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1648379043718676558) (lf 1130488178260787212) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1745045) (lf 7822239228152575868956) (lf 7453277327278972731424) (lf 1745045)) (node (lf 1441187619047702576) (lf 8265105209906579554348) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52233044189259) (lf 8265105225299742343240) (lf 52233044189259) (lf 52233044189259)) (node (lf 1693419988264583256) (lf 137999849668644) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663781805736280076) (lf 8486466129995403804700) (lf 1071957877524906022) (lf 85837127663781805736280076)) (node (lf 8412670172896167501956) (lf 8412634131997808754742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181475939) (lf 9150666036628746534988) (lf 7181475939) (lf 7181475939)) (node (lf 3326223) (lf 1130525565549002822) (lf 3326223) (lf 3326223))) (node (node (lf 57727112241161) (lf 475176) (lf 8560181067388035842110) (lf 57727112241161)) (node (lf 128656552321218) (lf 954875276826345530) (lf 128656552321218) (lf 128656552321218)) (node (lf 66527500738601) (lf 1117021358502264922) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457347) (lf 972878683709308936) (lf 3457347) (lf 3457347)))) (node (node (node (lf 112161729912964) (lf 3539321) (lf 8560145015501272629268) (lf 112161729912964)) (node (lf 34638307581975) (lf 918828887084318764) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 963875879414054976) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057856689) (lf 1130488178797658132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416376981) (lf 1026906483658801180) (lf 909818389160312868) (lf 12416376981)) (node (lf 5033730115) (lf 8855464070661142249516) (lf 5033730115) (lf 5033730115)) (node (lf 6510321749) (lf 9150611991234194735176) (lf 6510321749) (lf 6510321749)) (node (lf 892989) (lf 1130525563401519142) (lf 892989) (lf 892989))) (node (node (lf 4228112411) (lf 8486529180390187106332) (lf 909828291207708714) (lf 4228112411)) (node (lf 127008023060679) (lf 8412679167994082541622) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971973) (lf 8634085149367948017748) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490077) (lf 7453115184498247565320) (lf 3490077) (lf 3490077))) (node (node (lf 1417261) (lf 1080973869248479272) (lf 8781623067663315697738) (lf 1417261)) (node (lf 130305886822541) (lf 1080980466318344250) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465828) (lf 8855473108646722584676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490125) (lf 8191264170624869285896) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 8781695088973470040072) (lf 286725)) (node (lf 24741897609229) (lf 1008918473160097832) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1053959967663112250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 128658162139236) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 3416479) (lf 7305631311597431685142) (lf 253963)) (node (lf 11437512780695877238806) (lf 1026915279751823404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 9150548936441364922432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731837104) (lf 1130507970007253012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14564139159) (lf 10469457948) (lf 909820588183601188) (lf 14564139159)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 6241755165) (lf 9150639012831959007304) (lf 6241755165) (lf 6241755165)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 7453376411968333201450) (lf 1318945)) (node (lf 126458200129735) (lf 1008906378532306998) (lf 126458200129735) (lf 126458200129735)) (node (lf 107598678076773038304034852) (lf 8634103163766457532500) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293473) (lf 828744803935240200) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1089541) (lf 3473755) (lf 101164465291276) (lf 1089541)) (node (lf 1450151) (lf 1053959967663112232) (lf 1450151) (lf 1450151)) (node (lf 6510190665) (lf 1053967664244621370) (lf 6510190665) (lf 6510190665)) (node (lf 7584194667) (lf 138001460928574) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570207763) (lf 918820090991149084) (lf 7453205266386399789082) (lf 5570207763)) (node (lf 34638710399003) (lf 9150449846254446313516) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 125357211287616) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056419) (lf 1130534358420930582) (lf 2056419) (lf 2056419))) (node (node (lf 972878685320413320) (lf 900805693421453340) (lf 909831583300042788) (lf 972878685320413320)) (node (lf 55531042054213) (lf 1053942375476838454) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756454942) (lf 8412679180088710447180) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3252619) (lf 1130525564072607792) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 1035922479140667432) (lf 8560262124484747264048) (lf 2885984291)) (node (lf 7047028745) (lf 9150639002936354357302) (lf 7047028745) (lf 7047028745)) (node (lf 128108608643271) (lf 8412724221582542372950) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309867) (lf 909801896485879816) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 7305766414088694906892) (lf 13221666949)) (node (lf 62126769446953) (lf 1080989262411497512) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107586579) (lf 900825484630753344) (lf 6107586579) (lf 6107586579)) (node (lf 16175177901) (lf 1130511267736879112) (lf 16175177901) (lf 16175177901))) (node (node (lf 1243039678521843730) (lf 8264916049926136627228) (lf 8560172040397571784730) (lf 1243039678521843730)) (node (lf 35738356211743) (lf 8633995055385167888428) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564384969) (lf 8633995070778330677320) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 1130534358689366042) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 954848888949997596) (lf 7305703377987562766374) (lf 18143888236565)) (node (lf 117111478853765) (lf 900819987072614454) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490649) (lf 8634103159368411021388) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326217) (lf 999903578733396030) (lf 3326217) (lf 3326217))) (node (node (lf 56628540137507) (lf 105557411708968) (lf 1071967774337515594) (lf 56628540137507)) (node (lf 1044953874296258696) (lf 12885426234) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 57731273498697) (lf 136353804124246) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 828759097586614280) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3424627) (lf 7305631310497920057364) (lf 42334217805837)) (node (lf 1466515) (lf 7527091331768779194412) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 9150503900445091135552) (lf 117112149942421) (lf 117112149942421)) (node (lf 131957436268774) (lf 1130494775330652172) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 7305766425083811184672) (lf 1237015)) (node (lf 106115691389089) (lf 1053936877918961708) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909905947) (lf 1026930672914874440) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153058410315055288) (lf 138001997414436) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 88521223348365) (lf 1026906483659063324) (lf 7453376409769309945894) (lf 88521223348365)) (node (lf 56630687899719) (lf 7896161326730020814902) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 8486466160781729382484) (lf 15369789635) (lf 15369789635)) (node (lf 3211543) (lf 1130534361910591562) (lf 3211543) (lf 3211543))) (node (node (lf 10920940892388331929636) (lf 1008911876090232872) (lf 8560262132181328658494) (lf 10920940892388331929636)) (node (lf 15705137346) (lf 1035940071326974010) (lf 15705137346) (lf 15705137346)) (node (lf 66527500509225) (lf 8634103170363527299168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 7969849198544423469064) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 7453151215494289850380) (lf 548875)) (node (lf 59926672416805) (lf 1117004865827602472) (lf 59926672416805) (lf 59926672416805)) (node (lf 778319) (lf 123151745499194) (lf 778319) (lf 778319)) (node (lf 61030076801099) (lf 8855491124144743727206) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731789) (lf 3539325) (lf 828753600967917590) (lf 2214731789)) (node (lf 135802505322647) (lf 1116987273641410604) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 1035933474257322048) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947))) (node (node (lf 12416360585) (lf 7896071240443822080028) (lf 855780690384781348) (lf 12416360585)) (node (lf 13624729795) (lf 128654404042796) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 136352864600136) (lf 14832804045) (lf 14832804045)) (node (lf 140754267504860) (lf 909820591472197674) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 53330676293649) (lf 9150638988642703196188) (lf 909828291610361904) (lf 53330676293649)) (node (lf 48933166964805) (lf 8412724203990356328502) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757741859012) (lf 8634112170965712289876) (lf 129757741859012) (lf 129757741859012)) (node (lf 3309861) (lf 5903651732698609958920) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 972854491231846412) (lf 4630585349)) (node (lf 1564843) (lf 128649974726696) (lf 1564843) (lf 1564843)) (node (lf 12396644405983100600336) (lf 1080990361923141690) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584194661) (lf 630578722877046792) (lf 7584194661) (lf 7584194661))) (node (node (lf 10134659219) (lf 1035913683047612444) (lf 7453232287984164061210) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 8265042159511796252716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332425) (lf 126456722931776) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859763) (lf 1130496975293464602) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 9150485866255372320796) (lf 1044942872669356068) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15034212566) (lf 1008918473160212556) (lf 15034212566) (lf 15034212566)) (node (lf 3326211) (lf 111063023394890) (lf 3326211) (lf 3326211))) (node (node (lf 12013854883) (lf 11543085096) (lf 1044939579503476798) (lf 12013854883)) (node (lf 110514274869385) (lf 136351656640566) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608413863) (lf 9150593984532266614870) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 828753600028393480) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188972292932182020) (lf 3391851) (lf 8560172032700990390284) (lf 1188972292932182020)) (node (lf 11216124835161333661712) (lf 1080990361923141672) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916691) (lf 8633977051981774651456) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 1130514566271811592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670547) (lf 8855211860285916020764) (lf 101165807468576) (lf 117108525670547)) (node (lf 1432179320012849182) (lf 7896161321232462676012) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 136903762026697) (lf 7896161336625625464904) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781975) (lf 1130507970812559392) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069845) (lf 8634031075386093895708) (lf 855785095410728998) (lf 51129237069845)) (node (lf 125907840311429) (lf 8855337975369133785142) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441441) (lf 8634112166567665778764) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260685) (lf 1130512371275055172) (lf 3260685) (lf 3260685))) (node (node (lf 1324114369164140578) (lf 117653516009512) (lf 7305793463174249873470) (lf 1324114369164140578)) (node (lf 58829979639883) (lf 1008916274136809530) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1053967664244621402) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 7453277314084833198088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 7453232284685629177876) (lf 81000834017453136398098442)) (node (lf 1507506) (lf 8264961094718503436332) (lf 1507506) (lf 1507506)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194609) (lf 1130507969470382092) (lf 7584194609) (lf 7584194609))) (node (node (lf 1252047979033116695) (lf 864776894657544220) (lf 8560172043696106668064) (lf 1252047979033116695)) (node (lf 869299194036617376) (lf 8412724198492798189612) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 104576584825608357357961242) (lf 13422510152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007723) (lf 1130496976098770982) (lf 1007723) (lf 1007723))) (node (node (lf 990878240020267148) (lf 10469720092) (lf 7969903258232626429990) (lf 990878240020267148)) (node (lf 56630687948871) (lf 8486457137089800208438) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 117661971955796) (lf 15504007331) (lf 15504007331)) (node (lf 3326231) (lf 1130534363923857512) (lf 3326231) (lf 3326231))) (node (node (lf 10994520700901422022666) (lf 1116998268757737512) (lf 8191246189211708604484) (lf 10994520700901422022666)) (node (lf 5167996941) (lf 13690830906) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803303) (lf 8855473106447699329120) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 7969876220142187741192) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408215) (lf 828747003226963980) (lf 9518817198302440800260)) (node (lf 90673421238059478307602444) (lf 1026937269984591912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731147) (lf 136347495645242) (lf 7449731147) (lf 7449731147)) (node (lf 109412288176133265261609034) (lf 131956831289446) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288473609) (lf 11543085067) (lf 7453277321781414592534) (lf 3288473609)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 8412724209487914467392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007699) (lf 1130496975025029142) (lf 1007699) (lf 1007699))) (node (node (lf 14563942537) (lf 8486367050803601473564) (lf 1044931877552914468) (lf 14563942537)) (node (lf 15235375299) (lf 864791188308705334) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 8412670172889455689804) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 1130531061228175402) (lf 17248952545) (lf 17248952545))) (node (node (lf 10625756967207516225552) (lf 819749693805658152) (lf 7969849220534656024624) (lf 10625756967207516225552)) (node (lf 4899528713) (lf 123157516910646) (lf 4899528713) (lf 4899528713)) (node (lf 61029942616103) (lf 8855491114249139077204) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260711) (lf 7010483398720960593928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 1958079) (lf 1026943867054456872) (lf 1958079) (lf 1958079)) (node (lf 12396716473472743178256) (lf 1117021358502264890) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7315693613) (lf 1130488177992351752) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 10469310492) (lf 891813891624452122) (lf 10403111059)) (node (lf 4094124077) (lf 8855337969871575646252) (lf 4094124077) (lf 4094124077)) (node (lf 12691900407449987498056) (lf 9150666030031676768320) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 958565) (lf 1130511268944838682) (lf 958565) (lf 958565))) (node (node (lf 85232590957989897477251082) (lf 918820091930968092) (lf 972888576092618788) (lf 85232590957989897477251082)) (node (lf 125907571876035) (lf 8265006136212335362102) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 1117004865827717196) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 138003608961118) (lf 3514795) (lf 3514795))) (node (node (lf 1017911383730471075) (lf 963870381587218472) (lf 1044942878038360132) (lf 1017911383730471075)) (node (lf 128107668906181) (lf 963875879145439290) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394278) (lf 125358687682646) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 7969741112153366380552) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490004101) (lf 3309935) (lf 8560262104693537964044) (lf 13490004101)) (node (lf 16174817457) (lf 1117021358502264872) (lf 16174817457) (lf 16174817457)) (node (lf 51132995625029) (lf 7822338327135587500096) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856897103) (lf 1130534357481406472) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295474325) (lf 7084369465202851627036) (lf 7453232291282698944544) (lf 14295474325)) (node (lf 35738356260897) (lf 8855392013067104190508) (lf 35738356260897) (lf 35738356260897)) (node (lf 16711950553) (lf 8634031099575349706824) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1130522264463933472) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 963856088204754972) (lf 972878685722574886) (lf 33537319477269)) (node (lf 8412634141899923931268) (lf 7896125297933001785398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 8855491109851092566092) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244303) (lf 1130534361507938372) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 128649974464552) (lf 7453376422963449479230) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 1080973869248479290) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454227529) (lf 1117019159478976602) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473729) (lf 882806691161735176) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 909828289731313684) (lf 112711552966797)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 8855392024062220468288) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363561) (lf 1130525561656688652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117659959222418) (lf 963856087936090140) (lf 792724797103849508) (lf 117659959222418)) (node (lf 1153027619828400288) (lf 9150593961442522431532) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241869909) (lf 8486529204579442917448) (lf 6241869909) (lf 6241869909)) (node (lf 1007725) (lf 1130511269750145062) (lf 1007725) (lf 1007725))) (node (node (lf 4228128799) (lf 8855446047466539712540) (lf 7010555475006696325162) (lf 4228128799)) (node (lf 12027736550504854511682) (lf 116560447045686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930430972003) (lf 14227816532) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277083) (lf 828739306377019400) (lf 3277083) (lf 3277083))) (node (node (lf 15772000427) (lf 1008916274136809512) (lf 8191264204709729747014) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 1026937269984591930) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 9150666047623862812768) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244363) (lf 7969885227341442498568) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335443) (lf 3342681) (lf 828750301761896460) (lf 1335443)) (node (lf 1062946280693907596) (lf 1117009263874179112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510207053) (lf 1080987063388209210) (lf 6510207053) (lf 6510207053)) (node (lf 9224444023324234498218) (lf 136355146301546) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 401425) (lf 774704900767809564) (lf 8560262110191096102934) (lf 401425)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 123158187999296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 1130512368188047382) (lf 2056439) (lf 2056439))) (node (node (lf 972865490509791368) (lf 105563585773596) (lf 111063023042596) (lf 972865490509791368)) (node (lf 55530505150531) (lf 100061598400566) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690001999) (lf 9150539935839179931724) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162371) (lf 1130507971886301232) (lf 3162371) (lf 3162371))) (node (node (lf 15101075617) (lf 954857684640038952) (lf 8560181059691454447664) (lf 15101075617)) (node (lf 4899512329) (lf 8855473083357955145782) (lf 4899512329) (lf 4899512329)) (node (lf 61029808136231) (lf 131955623329876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162411) (lf 792708304429416456) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3424613) (lf 7969786150348663422988) (lf 10000343173)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 16643981370) (lf 5704933443) (lf 5704933443)) (node (lf 15906726093) (lf 1130496974085505032) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 7379472334386467536924) (lf 7305766421785276301338) (lf 1220629)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 7896125307828606435400) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 1130514567479771162) (lf 8121147479) (lf 8121147479))) (node (node (lf 1278107) (lf 8855355975473992138780) (lf 7010528451209908797478) (lf 1278107)) (node (lf 117111747322053) (lf 105565330604086) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332555800609) (lf 8634085144969901506636) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 909831586185822270) (lf 3211529) (lf 3211529))) (node (node (lf 10773096719422698307588) (lf 1053942375476805672) (lf 1071965575314260038) (lf 10773096719422698307588)) (node (lf 1044953874296258756) (lf 1035933474257109050) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870067985174806694) (lf 8855491115348650704982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522871) (lf 7453250292487068925960) (lf 3522871) (lf 3522871)))) (node (node (node (lf 352267) (lf 3457393) (lf 7305604288900155785236) (lf 352267)) (node (lf 3959873587) (lf 16643981352) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 8412634137495366893632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090855) (lf 1130491476795719692) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312389) (lf 7896026204447548293148) (lf 855785095008075808) (lf 10537312389)) (node (lf 1441187619047702560) (lf 8412679162496524402732) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 52233044189211) (lf 8412679177889687191624) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419988130267224) (lf 138000118136868) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85837127663781805736230924) (lf 8855401011470265925660) (lf 7453340380972290916390) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 8486421108292781178934) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 131955086458956) (lf 7181492323) (lf 7181492323)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773))) (node (node (lf 26940786647049) (lf 918839882200645672) (lf 7969903271426765963326) (lf 26940786647049)) (node (lf 13691871426) (lf 963882476215304250) (lf 13691871426) (lf 13691871426)) (node (lf 57731139051561) (lf 15704342618) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178821) (lf 1044936277747367944) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112161730035853) (lf 3187075) (lf 8191237155624174780436) (lf 112161730035853)) (node (lf 65425170161703) (lf 954857684640153644) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775721031) (lf 8265105220901695832128) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314353) (lf 1130491477332590612) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563860629) (lf 1035913683047759900) (lf 972868784883023908) (lf 14563860629)) (node (lf 5570601027) (lf 9150611975841031946284) (lf 5570601027) (lf 5570601027)) (node (lf 6510321741) (lf 125357748158536) (lf 6510321741) (lf 6510321741)) (node (lf 761917) (lf 1130531060959739942) (lf 761917) (lf 761917))) (node (node (lf 6375596059) (lf 8634103132980131954716) (lf 999900283755282474) (lf 6375596059)) (node (lf 127008023044291) (lf 8486466144289054965814) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 8855446078252865290324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 5682263782215928414216) (lf 3178785) (lf 3178785))) (node (node (lf 26941055131685) (lf 1117002666804314152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 1117009263874179130) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461640) (lf 9150621013826612281444) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178833) (lf 8560199052099731406856) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 828743704692031500) (lf 548869)) (node (lf 33538124898317) (lf 1026932871938015272) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097415308) (lf 1080981565829988410) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030211084331) (lf 9150666049822886068324) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647199) (lf 3441021) (lf 7453205264187376533526) (lf 647199)) (node (lf 105015777091763) (lf 1035922479140782124) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511405016791359471638) (lf 117660629778496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153054011731804336) (lf 1130514567077117972) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805747849) (lf 7379562406379015110684) (lf 972870983906312228) (lf 10805747849)) (node (lf 13624713411) (lf 126455380754476) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 128656283091016) (lf 15101305045) (lf 15101305045)) (node (lf 2105581) (lf 1130511270018580522) (lf 2105581) (lf 2105581))) (node (node (lf 35736342749213) (lf 9150620974244193681436) (lf 7969903260431649685546) (lf 35736342749213)) (node (lf 126458200121538) (lf 1026920777310224438) (lf 126458200121538) (lf 126458200121538)) (node (lf 1062977070778040516) (lf 8855464092651374805076) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326241) (lf 7010438362724686807048) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3490139) (lf 855760899175383052) (lf 872488965)) (node (lf 1564849) (lf 1080981565829988392) (lf 1564849) (lf 1564849)) (node (lf 7583932489) (lf 1080989262411497530) (lf 7583932489) (lf 7583932489)) (node (lf 7315742821) (lf 138001997799494) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 954848888546983964) (lf 101165404815386) (lf 1812127763)) (node (lf 34638576115739) (lf 105564659515436) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348809) (lf 8634112159970596012096) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056403) (lf 1130491477735243802) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 972881979022753828) (lf 1269787)) (node (lf 55531042086981) (lf 1080963973643714614) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 8855401037858544992332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260675) (lf 1130531061630828592) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1053936877918584872) (lf 909831590682116158) (lf 2886000675)) (node (lf 99135754527523827993837576) (lf 128655075131446) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805726957799) (lf 8486511197877514797142) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326251) (lf 972852292208590856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 882786900221427845) (lf 3408231) (lf 7453340366678639755276) (lf 882786900221427845)) (node (lf 62125695639569) (lf 1117018059967332392) (lf 62125695639569) (lf 62125695639569)) (node (lf 102157552558725185994768402) (lf 8265042170506912530496) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 15906676941) (lf 1130512367248523272) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220755) (lf 8412490002516081475612) (lf 7453376403172240179226) (lf 1220755)) (node (lf 34638576148511) (lf 8855355984270085161004) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885015) (lf 8855355999663247949896) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 1130494776672829472) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 8265096193911231774748) (lf 7453277330577507614758) (lf 18143888236557)) (node (lf 125907571875973) (lf 8265042165009354391606) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179297) (lf 8855464088253328293964) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 1130525565012131902) (lf 3178765) (lf 3178765))) (node (node (lf 1324087979945549858) (lf 109955995090984) (lf 1044953873154637912) (lf 1324087979945549858)) (node (lf 1044953874296242312) (lf 918844280247222330) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498665) (lf 1053965465221333082) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 7010555456314998652936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 7453205263087864905748) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 112163071557696) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974385) (lf 1130496974353940492) (lf 1974385) (lf 1974385))) (node (node (lf 1252030385236402194) (lf 8855256896282189807644) (lf 7453340377673756033056) (lf 1252030385236402194)) (node (lf 106115691323553) (lf 1080958476085837868) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909840411) (lf 1053952271081750600) (lf 52232909840411) (lf 52232909840411)) (node (lf 1121531562716496056) (lf 138002265882660) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 121506572181645) (lf 1053928081825939484) (lf 8191246172719034187814) (lf 121506572181645)) (node (lf 47834057990211) (lf 954863182601158710) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789603) (lf 8634040113371674230868) (lf 15369789603) (lf 15369789603)) (node (lf 3227927) (lf 1130525566756962392) (lf 3227927) (lf 3227927))) (node (node (lf 1400875) (lf 1026926274868150312) (lf 8560289153779092930622) (lf 1400875)) (node (lf 1679437) (lf 1053954470104891450) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 8855464099248444571744) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227975) (lf 8560145008904202862600) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 828744804203675660) (lf 286739)) (node (lf 59926672416781) (lf 13690830888) (lf 59926672416781) (lf 59926672416781)) (node (lf 909391) (lf 125351037190202) (lf 909391) (lf 909391)) (node (lf 61030076801067) (lf 9150639029324633423974) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473613) (lf 3383707) (lf 7453232285785140805654) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 11543199788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1053947873035239488) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 1130491477466808342) (lf 974931) (lf 974931))) (node (node (lf 14563844233) (lf 864776896402423836) (lf 891809487940616228) (lf 14563844233)) (node (lf 14161600707) (lf 9150666019036560490540) (lf 14161600707) (lf 14161600707)) (node (lf 14832803997) (lf 7896161338824648720460) (lf 14832803997) (lf 14832803997)) (node (lf 17249018097) (lf 1130514568553513002) (lf 17249018097) (lf 17249018097))) (node (node (lf 10625612834976808796176) (lf 128653330300956) (lf 972878686393663536) (lf 10625612834976808796176)) (node (lf 40136939708425) (lf 8486511180285328752694) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757943210180) (lf 8855473099850629562452) (lf 129757943210180) (lf 129757943210180)) (node (lf 3162407) (lf 828747002958528520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 828753600296828940) (lf 1409392645)) (node (lf 1958059) (lf 131948912263208) (lf 1958059) (lf 1958059)) (node (lf 12396716463577138528272) (lf 1117019159478976570) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584194637) (lf 1130480481410842632) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 1053928081825529884) (lf 7453250302382673575962) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 8412616112101741101100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769429) (lf 8855491103254022799424) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 1130500273828397082) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 109961632350236) (lf 909835981346619428) (lf 50031738740763)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1835231) (lf 1026932871938129996) (lf 1835231) (lf 1835231)) (node (lf 3350935) (lf 111063023444042) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 100059450884136) (lf 891820490707484740) (lf 15235080355)) (node (lf 128107668906183) (lf 900825483422728250) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143526599) (lf 123159664394326) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 7231871349203642138632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989885118226436) (lf 3441003) (lf 7453376395475658784780) (lf 1188989885118226436)) (node (lf 11216124835161333628944) (lf 1117019159478976552) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14430134467) (lf 8855337980866691924032) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1130522262853320712) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 9150359765465805717532) (lf 855771894291660832) (lf 14295408787)) (node (lf 12886466742) (lf 8265096202707324796972) (lf 12886466742) (lf 12886466742)) (node (lf 14564368585) (lf 954873078205808712) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 909815093511405600) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537051025421) (lf 8855392004271011168284) (lf 882806693175001126) (lf 33537051025421)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942040) (lf 8855473095452583051340) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 1130514570298343492) (lf 3293453) (lf 3293453))) (node (node (lf 126456052375714) (lf 6040272936) (lf 7453367415764194721854) (lf 126456052375714)) (node (lf 58829979607107) (lf 1026930672914726970) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500754985) (lf 15301640282) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 7969786148149640167432) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049477) (lf 3375481) (lf 7453250299084138692628) (lf 95118293049477)) (node (lf 12349489300) (lf 8412535047308448284716) (lf 12349489300) (lf 12349489300)) (node (lf 990910679573217476) (lf 8412670166292385923136) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7584161841) (lf 1130512367516958732) (lf 7584161841) (lf 7584161841))) (node (node (lf 10256777044239291965458) (lf 900805692213379100) (lf 7453376406470775062560) (lf 10256777044239291965458)) (node (lf 1153027620231119024) (lf 8486511174787770613804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 104576584816600607743361050) (lf 8634085142770878251080) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 1130500274633703462) (lf 1007707) (lf 1007707))) (node (node (lf 990879889489035404) (lf 8412724189696705167388) (lf 8191264187117543702566) (lf 990879889489035404)) (node (lf 12027664488512367419458) (lf 8634031089679745056822) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15772442819) (lf 1008922871206723668) (lf 15772442819) (lf 15772442819)) (node (lf 3162395) (lf 5460866824533992112136) (lf 3162395) (lf 3162395))) (node (node (lf 10994736873683535806474) (lf 12885426216) (lf 8560199085085080240196) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 963886874261880890) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 126458870415456) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 8191237149027105013768) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7010456379322219577356) (lf 1204357)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 737338) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176133265261609002) (lf 136354877866086) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 139273) (lf 1035945568885194763) (lf 909828289865531414) (lf 139273)) (node (lf 1515703) (lf 7896071249239915102252) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 8486511185782886891584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 1130500273559961622) (lf 811091) (lf 811091))) (node (node (lf 14564139169) (lf 8633941003393546321948) (lf 104465953177636) (lf 14564139169)) (node (lf 8338874188302428700867) (lf 900819985864540214) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 8486457149184428113996) (lf 53332690034775) (lf 53332690034775)) (node (lf 17248952513) (lf 1130534359763107882) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 94561892663336) (lf 7969876242132420296752) (lf 12953329821)) (node (lf 48933166964745) (lf 8634103147273783115830) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 9150639019429028773972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 7305631303900850290696) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7969759128750899150860) (lf 4630683653)) (node (lf 1450033) (lf 1035951066443415592) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 15704342586) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 1130491476527284232) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 909828290133966874) (lf 12013723795)) (node (lf 4094124061) (lf 9150485875051465343020) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509781) (lf 131954281152576) (lf 123709622509781) (lf 123709622509781)) (node (lf 958549) (lf 1130512368456482842) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 1044953867785797668) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 8412580088802280210486) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338137) (lf 13690945612) (lf 6510338137) (lf 6510338137)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 55528088969251) (lf 1008906378532012072) (lf 909835988728627270) (lf 55528088969251)) (node (lf 119310502109321) (lf 105559156588602) (lf 119310502109321) (lf 119310502109321)) (node (lf 8781695141208057757862) (lf 8855473100950141190230) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 8560036922513145774088) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13422895236) (lf 3342703) (lf 7453160227091591118868) (lf 13422895236)) (node (lf 132504104607917) (lf 15704342568) (lf 132504104607917) (lf 132504104607917)) (node (lf 51133264076869) (lf 7896125303430559924288) (lf 51133264076869) (lf 51133264076869)) (node (lf 13503521126143666995278) (lf 1130484879725854732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220741) (lf 7379517370382741323804) (lf 7453250305681208459296) (lf 1220741)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711885001) (lf 9150539933640156676168) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 1130525562998865952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537050976269) (lf 8265105201110486532124) (lf 999900283486847014) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 918834385582129206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214430691488) (lf 9150639015030982262860) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260687) (lf 1130514570432561222) (lf 3260687) (lf 3260687))) (node (node (lf 26940786663433) (lf 131948912001064) (lf 7969885257028256448574) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 1117002666804314170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454227497) (lf 15435874394) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522881) (lf 891813890416492552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 94568470126724) (lf 3473785) (lf 7305766418486741418004) (lf 94568470126724)) (node (lf 34638307680295) (lf 100067101294636) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 9150539929242110165056) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074417) (lf 1130534357749841932) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805764245) (lf 85767947239452) (lf 101166210138148) (lf 10805764245)) (node (lf 1597507) (lf 123156845821996) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 8634103157169387765832) (lf 6241869901) (lf 6241869901)) (node (lf 1007709) (lf 1130512369261789222) (lf 1007709) (lf 1007709))) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 7453277332776530870314) (lf 6375612447)) (node (lf 118210990497987) (lf 963870381855916086) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731139264581) (lf 8412724220483030745172) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293467) (lf 7231754255613330292744) (lf 3293467) (lf 3293467))) (node (node (lf 129204227498147) (lf 1026930672914726952) (lf 8781560015069509140550) (lf 129204227498147)) (node (lf 112713566560397) (lf 1035944469373550650) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 131956428636256) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342667) (lf 8191246156226359771144) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 7010483400919983849484) (lf 1597587)) (node (lf 129753983303820) (lf 14227767336) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510207049) (lf 1117015860944044090) (lf 6510207049) (lf 6510207049)) (node (lf 9224444023324234301610) (lf 136355548954736) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 819740897712603164) (lf 828750302701420570) (lf 1204243)) (node (lf 1581241) (lf 8486367059599694495788) (lf 1581241) (lf 1581241)) (node (lf 1777753) (lf 8486529200181396406336) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651))) (node (node (lf 972878685320429716) (lf 7527172387765978988572) (lf 127555697704996) (lf 972878685320429716)) (node (lf 55531042021443) (lf 1008906378532044854) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690001951) (lf 116561923440716) (lf 53332690001951) (lf 53332690001951)) (node (lf 3187075) (lf 1130511270421233712) (lf 3187075) (lf 3187075))) (node (node (lf 123158188531868) (lf 963864884028997672) (lf 7969903263730184568880) (lf 123158188531868)) (node (lf 48933166948361) (lf 9150620988537844842550) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 136353669906516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195179) (lf 101164196855816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 855785093665898508) (lf 13221568645)) (node (lf 62126769446957) (lf 15033172008) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704933395) (lf 7527172407557188288576) (lf 5704933395) (lf 5704933395)) (node (lf 15906726061) (lf 1130500272620437512) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 7527046286976412385308) (lf 7453340374375221149722) (lf 46731190509573)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 918844281186779208) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 1130522264061280282) (lf 8121147447) (lf 8121147447))) (node (node (lf 10470252690) (lf 9150503880653881835548) (lf 7453250308979743342630) (lf 10470252690)) (node (lf 125907840344261) (lf 7527172402059630149686) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510288929) (lf 8855446073854818779212) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 909831586588475454) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 1080963973643681832) (lf 972888582535184458) (lf 88255274378863047984037892)) (node (lf 972888033719779464) (lf 1053947873035026490) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 9150639020528540401750) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 7969759126551875895304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3482023) (lf 7453178241490100633620) (lf 614411)) (node (lf 3691405331) (lf 819749694074175532) (lf 3691405331) (lf 3691405331)) (node (lf 102762974708232082422267924) (lf 8486421113790339317824) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194347) (lf 76974068629516) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670533) (lf 819740900128636956) (lf 891813892027105312) (lf 117108525670533)) (node (lf 1441187619047604256) (lf 8634040091381441675308) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 51133398278171) (lf 8634040106774604464200) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956185305) (lf 16845832228) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397525) (lf 9150548916650155622428) (lf 7969849215037097885734) (lf 88521223397525)) (node (lf 43435608825923) (lf 8855355989767643299894) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913024067) (lf 136353133035596) (lf 6913024067) (lf 6913024067)) (node (lf 3195157) (lf 1130522267282505802) (lf 3195157) (lf 3195157))) (node (node (lf 57727649128485) (lf 954868679756480552) (lf 8191264200311683235902) (lf 57727649128485)) (node (lf 128656552321218) (lf 112156226453562) (lf 128656552321218) (lf 128656552321218)) (node (lf 66528037642313) (lf 16107044954) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 1071957875511640072) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828892453707908) (lf 3219847) (lf 7969903248337021779988) (lf 918828892453707908)) (node (lf 65424633159703) (lf 963864884029112364) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 8412679173491640680512) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153054011731837160) (lf 1130494775867523092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805764233) (lf 1053928081825677340) (lf 1044926379994693668) (lf 10805764233)) (node (lf 5033746499) (lf 125355869110316) (lf 5033746499) (lf 5033746499)) (node (lf 6510321693) (lf 9150620998433449492552) (lf 6510321693) (lf 6510321693)) (node (lf 14020074998952721350716) (lf 1130534359494672422) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4228112407) (lf 8855464061865049227292) (lf 7453340383171314171946) (lf 4228112407)) (node (lf 117661167575234) (lf 8855401025763917086774) (lf 117661167575234) (lf 117661167575234)) (node (lf 107598678076773038304280612) (lf 9150593983432754987092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 5903624711100845686792) (lf 3211553) (lf 3211553))) (node (node (lf 33538393350187) (lf 13422362664) (lf 33538393350187) (lf 33538393350187)) (node (lf 990904631520952460) (lf 14227767354) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117020816129425608) (lf 126459138850916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211601) (lf 8781559980984648679432) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155659) (lf 3375445) (lf 7010429357724455305228) (lf 155659)) (node (lf 59926403964941) (lf 1053954470104891432) (lf 59926403964941) (lf 59926403964941)) (node (lf 647243) (lf 1117010363385823290) (lf 647243) (lf 647243)) (node (lf 59930565173291) (lf 131956697071716) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1216014782356914186) (lf 3473789) (lf 101165136379926) (lf 1216014782356914186)) (node (lf 105015777091735) (lf 1053936877918699564) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 1008911876090445888) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011597586608) (lf 1130525562193559572) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416458901) (lf 7527136358968959959068) (lf 1071950177184858148) (lf 12416458901)) (node (lf 14161584323) (lf 8855491092258906521644) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 9150666034429723279432) (lf 15101305037) (lf 15101305037)) (node (lf 2105565) (lf 1130512369530224682) (lf 2105565) (lf 2105565))) (node (node (lf 35736342732817) (lf 126454307012636) (lf 8781559999676346351658) (lf 35736342732817)) (node (lf 1646665) (lf 1116992771199811638) (lf 1646665) (lf 1646665)) (node (lf 129757943210210) (lf 9150611997831264501844) (lf 129757943210210) (lf 129757943210210)) (node (lf 3195173) (lf 7231799291609604079624) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 882782497342259212) (lf 1409359877)) (node (lf 1958065) (lf 1117010363385823272) (lf 1958065) (lf 1958065)) (node (lf 7584096333) (lf 15301640250) (lf 7584096333) (lf 7584096333)) (node (lf 7315742797) (lf 138002266234954) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570224147) (lf 963856087935942684) (lf 909811792090529818) (lf 5570224147)) (node (lf 34638576050203) (lf 7527172396562072010796) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 8855473088855513284672) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 137999044345882) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 8412616103305648078876) (lf 1044939574134423588) (lf 32437673631771)) (node (lf 55531042021381) (lf 1116992771199549494) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913148743045081579550) (lf 9150548943038434689100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293443) (lf 1130534360165761072) (lf 3293443) (lf 3293443))) (node (node (lf 3422871587) (lf 1080958476085461032) (lf 972881985465417790) (lf 3422871587)) (node (lf 119310502125765) (lf 9150666024534118629430) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777095) (lf 8634085150467459645526) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391789) (lf 1044909887320260616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3457383) (lf 8560145011103226118156) (lf 1122313)) (node (lf 11215908654132547092496) (lf 15301640232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14430150867) (lf 8412616123096857378880) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 909801899371872264) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 8486276978811053899804) (lf 8191264180520473935898) (lf 14295408787)) (node (lf 11732417495893935570974) (lf 9150503889449974857772) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123709622493385) (lf 9150503904843137646664) (lf 123709622493385) (lf 123709622493385)) (node (lf 16712130775) (lf 1130496975696117792) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521691) (lf 8412670146501176623132) (lf 7969786164642314584102) (lf 51129505521691)) (node (lf 125908377247941) (lf 8412616117599299239990) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 9150611993433217990732) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195149) (lf 1130531062570352702) (lf 3195149) (lf 3195149))) (node (node (lf 1324114368224616482) (lf 112155286781992) (lf 1071975470918910040) (lf 1324114368224616482)) (node (lf 1663051) (lf 954873077803057210) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1117015860944044122) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211583) (lf 7231916385199915925512) (lf 3211583) (lf 3211583)))) (node (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 855765297221894164) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 7896161332227578953792) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946225) (lf 1130500272888872972) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1252047977422446610) (lf 9150404801462079504412) (lf 8560145022098342395936) (lf 1252047977422446610)) (node (lf 106115288670369) (lf 1116987273641672748) (lf 106115288670369) (lf 106115288670369)) (node (lf 50033349713947) (lf 1080973869248626760) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058409375531192) (lf 138003608223780) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990879889489084564) (lf 1080949679992815644) (lf 8560181054193896308774) (lf 990879889489084564)) (node (lf 56630151012419) (lf 8265096208204882935862) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772475619) (lf 8855401042256591503444) (lf 15772475619) (lf 15772475619)) (node (lf 3277079) (lf 1130534362850115672) (lf 3277079) (lf 3277079))) (node (node (lf 58827831877675) (lf 1035933474257109032) (lf 7453376426261984362564) (lf 58827831877675)) (node (lf 5167996997) (lf 1080976068271767610) (lf 5167996997) (lf 5167996997)) (node (lf 136904835916005) (lf 9150612004428334268512) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7453160222693544607756) (lf 548883)) (node (lf 90673421238059478307651620) (lf 963886874261880872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214727) (lf 128649974726714) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 128658296356966) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139277) (lf 136347495235595) (lf 828755799991205910) (lf 139277)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1116998268757950528) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 137998775910422) (lf 974899) (lf 974899))) (node (node (lf 14564139157) (lf 8265006121918684200988) (lf 909823886718533668) (lf 14564139157)) (node (lf 15235342531) (lf 131952938975276) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 954875277229064268) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 1130522265135022122) (lf 17249018081) (lf 17249018081))) (node (node (lf 10625756950164884652048) (lf 131951865233436) (lf 1044936280431722544) (lf 10625756950164884652048)) (node (lf 5973286983) (lf 8855446061760190873654) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 9150621005030519259220) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7453178234893030866952) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 7010510422517748121612) (lf 2483134469)) (node (lf 1564839) (lf 136347495645224) (lf 1564839) (lf 1564839)) (node (lf 12396716473472877428752) (lf 15435874362) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7584194605) (lf 1130484879457419272) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 1080949679992406044) (lf 7453277323980437848090) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 8486403088396713525292) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426865737) (lf 9150639008433912496192) (lf 66526426865737) (lf 66526426865737)) (node (lf 1126035161941164210) (lf 138001058578458) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85231410240267290920763402) (lf 7822338307344378200092) (lf 999907975236206628) (lf 85231410240267290920763402)) (node (lf 112713432342723) (lf 7822284278442500816950) (lf 112713432342723) (lf 112713432342723)) (node (lf 15034212566) (lf 1053954470105006156) (lf 15034212566) (lf 15034212566)) (node (lf 3449251) (lf 138002266783818) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 864791188308672552) (lf 909834889216999492) (lf 12013887651)) (node (lf 119310502125705) (lf 918839882200645690) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 8855464093750886432854) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211569) (lf 7305658325498614562824) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152083120300036) (lf 3457387) (lf 7969903243938975268876) (lf 9740205152083120300036)) (node (lf 12953460909) (lf 15435874344) (lf 12953460909) (lf 12953460909)) (node (lf 963886882651390098) (lf 9150485886046581620800) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856929895) (lf 1130525561388253192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312389) (lf 94568469331996) (lf 909815090625413152) (lf 10537312389)) (node (lf 1581121) (lf 8412670155297269645356) (lf 1581121) (lf 1581121)) (node (lf 16711885013) (lf 8265096218100487585864) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 909815093914058784) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069837) (lf 9150539909450900865052) (lf 891813892429758502) (lf 51129237069837)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764448) (lf 9150621000632472748108) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162383) (lf 1130522266879852612) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663461) (lf 123151745237032) (lf 7969876249829001691198) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1035937872303685690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273269289) (lf 1053968763756265562) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408193) (lf 8560081958509419560968) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479093893) (lf 3408249) (lf 7453277320681902964756) (lf 112710479093893)) (node (lf 1458324) (lf 8486322023603420708908) (lf 1458324) (lf 1458324)) (node (lf 990910679573217428) (lf 8486457142587358347328) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312605488510992432) (lf 1130514566540247052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429642899) (lf 918820090991296540) (lf 8781559994178788212768) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8634085127377715462188) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810525) (lf 9150593976835685220424) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 138001058676774) (lf 1007675) (lf 1007675))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 8781559997477323096102) (lf 2214846491)) (node (lf 12027736546106405347394) (lf 8855392018564662329398) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15772442787) (lf 1053958868151517268) (lf 15772442787) (lf 15772442787)) (node (lf 3195163) (lf 5682227753418909384712) (lf 3195163) (lf 3195163))) (node (node (lf 10994736881380184383498) (lf 918844280247222312) (lf 8560262135479863541828) (lf 10994736881380184383498)) (node (lf 7315497029) (lf 116554273030202) (lf 7315497029) (lf 7315497029)) (node (lf 136904835915977) (lf 8855491120846208843872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 8560172030501967134728) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 7305604284502109274124) (lf 1335429)) (node (lf 130304007577741) (lf 1053958868151468072) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1026943867054456890) (lf 7449731143) (lf 7449731143)) (node (lf 109412288167125515646877738) (lf 9150666053121420951658) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288604689) (lf 1080989262411497483) (lf 7453340372176197894166) (lf 3288604689)) (node (lf 16711622839) (lf 864785692495446060) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 8855446067257749012544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 138001058545686) (lf 679987) (lf 679987))) (node (node (lf 14564139145) (lf 8855301932278463594524) (lf 107764488110116) (lf 14564139145)) (node (lf 1613893) (lf 918834384642457654) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 8634031101774372962380) (lf 53332690034767) (lf 53332690034767)) (node (lf 17248821441) (lf 138001058758704) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 864785690750451752) (lf 8560172052492199690288) (lf 15100813469)) (node (lf 5973286981) (lf 8855464076158700388406) (lf 5973286981) (lf 5973286981)) (node (lf 61029808365607) (lf 128657088397396) (lf 61029808365607) (lf 61029808365607)) (node (lf 3326247) (lf 7453205256490795139080) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 7010555458514021908492) (lf 4630814725)) (node (lf 35737416605737) (lf 1053965465221333032) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1117024657037197370) (lf 5839167571) (lf 5839167571)) (node (lf 16175177963) (lf 137997836386312) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 774704901707366428) (lf 972878684917268506) (lf 12013756563)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 136352327729216) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 909811794976522266) (lf 2023543) (lf 2023543))) (node (node (lf 10470252690) (lf 8412634117704157593628) (lf 1071975465952673828) (lf 10470252690)) (node (lf 125907840311491) (lf 8486367065097252634678) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 8412724216084984234060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 1130511271360757822) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 1026920777309929512) (lf 972886383511928902) (lf 55528357437477)) (node (lf 128106595131529) (lf 1008911876090232890) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076843046387410583718) (lf 9150621006130030886998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 828755799051681800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106507) (lf 3375473) (lf 828747003763834900) (lf 106507)) (node (lf 131954281685164) (lf 1117024657037197352) (lf 131954281685164) (lf 131954281685164)) (node (lf 48933972254741) (lf 918839883140268096) (lf 48933972254741) (lf 48933972254741)) (node (lf 1648379043718709326) (lf 1130485979237498892) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 14295408773) (lf 7527091322972686172188) (lf 7305703374689027883040) (lf 14295408773)) (node (lf 35738221944865) (lf 116559775957036) (lf 35738221944865) (lf 35738221944865)) (node (lf 9150593986187843240136) (lf 116561655005256) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1693419988264583272) (lf 1130534359092019232) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85837127663781805736280084) (lf 8412679153700431380508) (lf 1044936279760633894) (lf 85837127663781805736280084)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 128656551526476) (lf 6913040483) (lf 6913040483)) (node (lf 3293455) (lf 1130522267014070342) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128487) (lf 136347495383080) (lf 8191246185913173721150) (lf 57727649128487)) (node (lf 129206375243971) (lf 13422362682) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 1080992560946430042) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112160656171140) (lf 3506553) (lf 7453340371076686266388) (lf 112160656171140)) (node (lf 30239992635415) (lf 864785690750566444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 116561118134336) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1130485979774369812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659209) (lf 1008892084880883740) (lf 891803990382395428) (lf 10134659209)) (node (lf 4765294659) (lf 8634103141776224976940) (lf 4765294659) (lf 4765294659)) (node (lf 6241869853) (lf 8855464086054305038408) (lf 6241869853) (lf 6241869853)) (node (lf 893021) (lf 1130514568285077542) (lf 893021) (lf 893021))) (node (node (lf 2080595991) (lf 123155772080156) (lf 7969786166841337839658) (lf 2080595991)) (node (lf 127007083520195) (lf 8265105215404137693238) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930162520133) (lf 8486511196778003169364) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391773) (lf 7305541231908302716936) (lf 3391773) (lf 3391773))) (node (node (lf 128654404575394) (lf 1035937872303685672) (lf 8560262138778398425162) (lf 128654404575394)) (node (lf 121509793800333) (lf 1053958868151468090) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 136354475212896) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 7969903241739952013320) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 7305631306099873546252) (lf 1597603)) (node (lf 129754184654988) (lf 1008923970718318632) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583948873) (lf 15033172026) (lf 7583948873) (lf 7583948873)) (node (lf 9224435015574619766954) (lf 137998776573974) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1543675923) (lf 85765799608348) (lf 7010483408616565243930) (lf 1543675923)) (node (lf 16711688377) (lf 8633941012189639344172) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348821) (lf 8634103152771341254720) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 1130522263792844822) (lf 2023635) (lf 2023635))) (node (node (lf 972878684649324680) (lf 7822320292945868685340) (lf 130854232637476) (lf 972878684649324680)) (node (lf 46734412161093) (lf 1026920777309962294) (lf 46734412161093) (lf 46734412161093)) (node (lf 52232909938767) (lf 963882476483821644) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 1130512369932877872) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1008900880973791272) (lf 8560199074089963962416) (lf 1335331)) (node (lf 7047159881) (lf 126456051843126) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1117010363385856086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244331) (lf 855758700152127496) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 891813890684928012) (lf 10000375941)) (node (lf 62125695672337) (lf 1035953265466703912) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 7822320312737077985344) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 138001058430984) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243008891726479364) (lf 7822194192156302082076) (lf 8191210137324945391642) (lf 1243008891726479364)) (node (lf 35738356244535) (lf 8412634126500250615852) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272279) (lf 8265060189303468556360) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 1130525562596212762) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269906) (lf 112160655638556) (lf 8781415882289246978086) (lf 1269906)) (node (lf 112713432342661) (lf 7822320307239519846454) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517664) (lf 9150593979034708475980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260681) (lf 1130514569895690302) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 1116992771199516712) (lf 999910180299456586) (lf 1368103)) (node (lf 1044945627757707400) (lf 1080969471201902650) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243941) (lf 128657222615126) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 8560054936911655288840) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3359091) (lf 828750302298767380) (lf 1155085)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 8633995066380284166208) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 137998104821772) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474325) (lf 8264961085922410414108) (lf 909828290536620064) (lf 14295474325)) (node (lf 1441187618913386528) (lf 8855401020266358947884) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 51133398212635) (lf 9150548940839411433544) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186392) (lf 104461859536932) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88521223397517) (lf 117658213859356) (lf 7305793449980110340134) (lf 88521223397517)) (node (lf 56629748359235) (lf 9150503894947532996662) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 8265105231896812109908) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 1130525565817438282) (lf 3227925) (lf 3227925))) (node (node (lf 57727112224777) (lf 963875879145439272) (lf 8560199081786545356862) (lf 57727112224777)) (node (lf 15705145547) (lf 1008918473160097850) (lf 15705145547) (lf 15705145547)) (node (lf 66528037642281) (lf 16643981402) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 7305766411889671651336) (lf 3227973) (lf 3227973)))) (node (node (node (lf 253969) (lf 3375485) (lf 8781559987581718446100) (lf 253969)) (node (lf 11437512784544503578662) (lf 94564040261676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 8486466149786613104704) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014896) (lf 1130496974890811412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416458903) (lf 1080949679992553500) (lf 101166478606372) (lf 12416458903)) (node (lf 5570617411) (lf 8634112148975479734316) (lf 5570617411) (lf 5570617411)) (node (lf 6241820749) (lf 126457259802696) (lf 6241820749) (lf 6241820749)) (node (lf 2105595) (lf 1130500274902138922) (lf 2105595) (lf 2105595))) (node (node (lf 6375596055) (lf 125354795368476) (lf 8191210146121038413866) (lf 6375596055)) (node (lf 126457260597442) (lf 9150548930943806783542) (lf 126457260597442) (lf 126457260597442)) (node (lf 107598678058756990325784612) (lf 123159530176596) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244321) (lf 7010429355525432049672) (lf 3244321) (lf 3244321))) (node (node (lf 26941055131661) (lf 954875276826345512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1008923970718318650) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117024664621465800) (lf 8855491123045232099428) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244369) (lf 8560262102494514708488) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p37764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa9adc5c124454d6601280271cd63a0c9abc0ad02c204f29aac75d10fa1cea9a9ceab0c1e3aea97bc233255208d497b5231a46238ca76cc41508224d0273dc1db1db139e6056813e9cab39ec73c8e550286396273cc151028a39e273dce7b1d4a052472d53519da205c474e532da65a3a2c0b78e8ca69f3b1c0b781711d564a64749534d83da4b0604392c10f394cee43d879a9cbf4cec72f8e64a6970b3c16652d78de23c3492c8f06a5ab1bc40d292d525ae29529a4c1a50b36072a9a3c86b0f214d16049808d1c594d0e0e781d51c6d4cee10481ff1db54cc63bf932990d61cf294fc6f11c964964722471d83aa4ca2143d2a9045e103439193310e3a4a64143929f1d520b3476282cf02de03e473e814325751c7611793310e464aa438086ff0de23a4438e817102ee3b14754813f259e08ac00e92c71cc61a0c77583e303fe19a477b860f160d4cc602d93428e47025c99d8ec48e3b08bc748933125521034043874f0ea61c74391877b0eca08ac77593451d8a0b8c166827301c94d1699886f101ca039c1398477059a0b3c0c985330a563be424085151dea376c92c860f1ded4d0e1158eeaa6833bdc92c8ef4a67f065c296533d810e4bc4076533b81264ce60888e38a66302740529330a66f11dc24085311df14cd604d8086a66722343de5331827e3aa2997c097012638d2996c17102ee3a9297ac79d25ea092272fc1fb1cbd4cae3788ba4a653009c02553279dee166c7aa532590fa1d1a94ad29504914c8e3788ea91d76166c92c8eb4a44b1a6437e922510bd39b673693031ce54a9e2be8699254e20da990c64f1bb54c6698c931a8f1f016c0d2930903da1e3c98fc87d0f394bbe9778790a63b1d3c43d8744a63700e403a53198e0603f498bc0f702cd4c563818039007605aa974c413082e3d523f5c7eb0e5b021c39687588e531e343ca871d0e521ce43f492e8a6271c8c988c753010d4ba6974804ea61f21ac3f2530d8f1a4c22985ced5253e3cca984c1a5038d4c1e17e8372a60309cc98082cca60b4b3c7645303891e14c2980c2e31e2d4bfe79092591e3d4bf692c8f58a5f73ad492c8ebaa5f3012c00080e4a5db4bb404352f78e021bfc3418669161d4bd643e87aea5e721ac3b252f18eca4bbe4358752a5db1d5c12587b38e521eca975c17702f63a82974c00506dd4b9e3078e9ca5cb016402d8eaaa5c73ab40bb8e94a5c3058c94852df90f61d8296ec04b25b7021c949d2930e714b664288772a5af079c4ec52d5810e4a5c3a982cf25a71c8c166879104e60712968c17701c94b3e0af813aa59b041413652cb90f61e32964c87d0edd4b1e380821ea58b21ec3f052c3881205ec043874f0ea61c7439187fb0fca10ac28a836ca58321f43a852bf8ea2021a95ec71d0ef6063a95dc18d010e4a4c3bd52b9844a0bca95bc71d0e72012a95ac76710a21e4a959c0e500964ac63b0887b0e714abe05f92ad8efa4aae43e875ca5534aa414e8f34a5530b3414a8f34a54f223442f52a58e521e52951c1111ca5212e441884aa5431e5404387290ead4a7e14382e305994a76391875f017d4a6e0d281c4a53302cc09f5297848e4a5604387ad252721ec3a75291807e01d2947c6f1082a1044946cf5b24b23d8a945c2970dc1216e33787318e62216a3ddc30306fd1cd619d850b08d906b639a87ba835706ac0d686ae8e671ccc43b52898f9a0b6a943c6b90b961b52942c12b02ad499693287bc8e5f21c439787d105b14a0e35f836309054a0612f826ca4ff0a5c37152638e1a498a93ec0f1092d49ee223926aa4f30b6c14092778f9a1ed644687b4a4eb0a8413652738bee19f2938c18905b549be0698166a4db111c25c926b8a1a034c23746d98d621b62934c6c7098a1c4414f86e290c7218c34c480b90e6202a3e1c825106a1f0a933c807103b223440e5265911a21b2931c5eb0dbd498624188071023223440846718ce21c2a39bc6a32459110e37e887f110a1cdc397881d108620ec274857b0afa1a3417d80370b3e068421c84430652004c3ed887b0e3520c643888731061497e35a84a1086e116292ec015003a0d4292dc30b07b5496618583e2a4af1c3c373525590f61eb2929c48f0a5149461bf86cb06f9493e002800108120e3c23f836d01ce49363f3924b90a21d9a2d4c37f0b47168c2d486aea4931acc2c192478dfa20ec4398884a48b1bc41f152438cfa089c34352418a0e100291fc6c50dc948f6203842ea477141c20252398c921c2a91bc6f1186948d61db8054893310ac3f0887b0ff5124e24c869f092548ce37f87030aa948c672584e51c9d48be37e82d91102220c3e7522d8a1e1c2a915c4f50dda0f24313922989d2489e37e881d244b223443f52238d621b5c2be922190de20e64418838a43f083c90ec6fd0f522174443521b8d4a486632492178a0e1c2a90ac6ed09ea0f24276521389e213aa908c70f053636a626986e2827302e409c4d679ace35ec2518da89acf129c2568d66a41f1ac435e86d8a41b483415882b911fd483648b82b5177d482e63982b715a5482615c82bb1541481e48b82b711954816224844b0041480e377825b057e0ac4155520189e21bb428a843f09d147fe8ff84a7095231128ffcc41096231ea8fed1fd168212c45bb51fd894e12a45a241e38382078a36ac6b10da947ee21284291a7d) (ReplayFast.packedGroup 6 0xb4c37883e3003e50ec11081f7012a3d4434d86f105a6496435185bb07c60c141ef928f02f60164043874f10f61ce4a1e87030dfe1c0437884050d0601cca10812b186a30bc3278c38a8431bc4a10543d9dfa3d6c7938f5303aa00ac1c6804ea8770b4c37883e305ea0f7c1f292c3a5865022a13c02500d150864c7898d0c9e261a271c0ff051906a604387571056214c3a9886b0f224a840e48659035209ec333922489b73d8c351869b284d0b4e7a884e509b6138c947817b00b20254043875510a21f24a108f0d05a63cfc11782251dee3c849edc1d525a90b4e2728f630dfe1c0415382d304464f6a169c4e505a63d8aa13c5bb264e30baa10d28f00b205ec04a80870eae20ac4298f631c4e1ba437f8701045608a41108f3f1dee1a0c790866903aa195c61c8659252a0a9415185990b2e18a491253db8d063c843348c388c1b1c0c37f85510c1a3b42169c2a702f60b2c2728ef705a609e4768941101fe3cba7a8c6f1284e4f6c92c83e31eb20c147a8802b071a5082a15d3290f3d508602c80950812089c11882331e463be47a281d502f250829edd4271ebe137c2738e292856016437486f1012a101c1138231046608b47918ef91e8a3c440ea81a502f24a84043858f0ea21d4c331887d10d619943ce8791252a07c494d820103fa18449ed5435880e0bf4a14c39306dd508e1148ef928463b9a989c415262650a2a18c0930112399aa14c7e50f220dbc1c68ef31e3a06940ea81c6a84f08cc27286f12852502ca138f3ea85308c411384db09c613940bd942b00b21bc4a14943124b20f7c1f183e505ea0c14a1a858f0cc61994a1c5421a842021aa1cc17b00b2025420592c3010e3d2c3a7839b286f21ec3fd842ca86b05ec02c809508164b0c77a8f1f034a50ce0ea92a0a8631ba43788e271e423bdc04a840b034a075404392a10e9e1d443a9858f10f621f443586630f5a1e743c88665049207c40e2862903fa156c9ed5429845a13940bd9428a85f00040265429a8524b5aa16c1fb25ed50aea15942d04663d12a16c2a7045a3c42a15d42b285a08cca05542d89ca50ac378942704663cfaa15c2a7285608b4a04542b854e04b4a14c41509ca01643789427284b3c3411480952849509e1ef83e307ca0bd4961c059012a0e4c961542587263bdc7729423810e074401494218ea64ca4027541f88ee039aa0ecf6909023a8a9bbc02903464ddc0f8541b800a0132a0cce991d3a4fb49fd53dd8eaa214441493dd1d8d505e1538c14a82b1d640435413854e1bc49f754119d42139474e540f9ed21394946540d9d46104c74e528d8de24a32a05c6f11e723d1492c84e51e7d502696b84e51e21501e60a82a71d263c442408526a7bb4f74788540587ca0f7aa01c029009950061f2842aa7ff0e4c02653fda7124d4e9a98ec2a7f7183c1ea53f9857e06329dfd3bf1d654fde2728c14a7eb11dc9f9c0a501cd4fc699487fea7df183c61a53ed854e003c0088135079a07c29f5c2a717854fa601481db00954f9e19b858aa5d34ba47ad840f1ec54f963a78086a7c74b9475581a525414bee3788411082a4bea9f0cf250b4e3c7a9efc2a718154bf697e8f5ea7bb14e429153b78b364eda306c539183d0b4e37486f1054e0b2460a82cb186a0b4c27284e309b618343028ef71c4e4f6e13d827524494a8695081c6a7b3101c04353d7881a021a770c1fb1dc14f5606f847290c3220c4308698a7a72e249e8c2bf18294f3e29c8192a79b0744014804aa7970a9c16353c9a5b601429e3c30306f94f1623b85330a554f0e0878554a78302440ea92b2a77f0e4c9dec02b009939f601280271cc64d5c73e4ed98de23b629ddc095010d4ee616a824ca76f0e341b753b58a7210c2959d2f910561e540e2800d00064aca97cc7410ed24be2947c419251d4bbe97781c8a767074477053b19e3609e474a53af814a05dc02d82a704f204bc9cc93ada5e61dc29d5d36317794ea641587a2a74b4e9476153a78fca0db29d2c2a71e291f7e43587dea63b4c740435355a6aa02fa9d1ceff054e3c6a9d0d37b05bd4e7e998818ca73b0224032804d27374ca43a45399814a03929cbc2a703d54e56278843f0a2a13aa9c9c5151bd14e4602d81eaa71f0adc11b82dea7134dfc3de86a7271204ec0ae829504d94e36380821f2717088410e53898f7a4dfc0238295253239e408c47bf91061efa9c3d2f30efd4e1642887a0a7071c0c37f85550a554e063d1882b0e994dfe3de82951d5d4df61128eaca6f721c43e8472d8e5a200a9bbc7a3002620ac39353758dae4dc637e886f110622023dec7bd26d31a9c13752938726021c949804ca6cb005401c816d02791ef673c87bd26c64d9414e8eae8e671ccc4074831906214fa995c2e105991ef63de9236850f0a1c776481f853a09aa3e6c883103d1ef63de86f119620a7435393688f7b4dc437482cf05620b347118f292656096c15687bd0f82223443987cd10da1ee49ba82a126ed4de612182d8a6ef1bc470d53758d7a1b5c13f81d705b14dce979879ea6e31bc452a52898f7a2234944487190e621c29b7c757010d4db675892991d3120264418808a6d70344136536984da39e47575363859e4d8c91b52558f36495412353658de24d929b3c66918614d965de93638de24cac15f8cb0a6c31bfc3808682a6bf1bc40fb935d8036)) (q (ReplayFast.packedGroup 6 0x91e617859b1c523bb20d3c02505fa0fac03387490e8e21ac43e87e50ffa091a0cfc095033e0a9c0d383c71c4e3bcc2218499881a08c494644438de2082c1f1830524b23d2c712852d0a660bd41ef83e5078e144c02c86e91dea126432682271e3e07540d2802b0736013c39c873b0e7a21ec43e886b0f1a1e6c3ee87ff038e07c40f58329065610cc2ad862903fa13cc2df844289330f1c24c4ef38812389a774c395071a3d3a713c20b034e14b429986f107c60c1417a83df07ca49640bc8059010e1d3c3a9887b10d61fec3f282471e9618161cd842a834f067c153820b034e10243028f552606389c118840d1ec5389e74e82bd0d4e1a6c77b82911c3f09e45944605880e069a169c2d51779069e0cf817904160164043875310d61d94169860528263d5498181a71d391816169805902f2021c3a9886b0eca082c298847705fe08c40d48605054a3d549818e9c85ff14c423b93f305fd1816105852d0a6614c423b819f00b205e4043875310d61d943a8887d0f3a1d3c43d87fb054e1bc40d481a503e20f2415282ff044e139c33186652479139e2c792a103aa07649f042ff9eb64c0c75142a582f2016415242d3833e01640bc80870ea621ac3f2875110fa0a9c10585130dd20b4ca098e270a6211dc1c9836d0f3a1dbc02c800f00220bfc09781f103d613dc15d86052451137e299843085a7137c16982311ec5137e26f819f054e0b4c77b8f2103aa276226fc2d3044e3d8a169c19f00b205e4043875310d61f943a8887d0f3a1dbc10593ed05a5091e1c9836d278a10aa0cfc179041601640cf83c7048e0b4411684090933103494642d1878e102496b42478a6211dc37883e3060a0bd492c8247045208b411080870e9e1d4c43d886b0e721f94a1e82d1276e3bd2168c36d06e60e342cd8ef2848f14b429986f107c60c1417a83df07ca0f1c96b8f0505a60e3424c419f9eb210340bc820b00b2021c3a9886b0fca1d940cf82291e1a4bac7839303034e3a4a0cfcf5900b205e4043875310d61d9410592c304424c2c0d4819f1eaa4c0c7748e9c833f082c0bc8059010e1d4c43587650352139c26f819e83533bd49818e91034f4fd4298419f810e1d4c43587910eca1d3c43d87ad057a1a9c34d86e90de214c423b93b726060a44a0081d5033e07dc0fc824704920b449b1864f254207240d382791c3e06a20cfc75310d61e443a7887b0e72007c0cf81c7038a163c13c837f1d1e0e1c9895401a76203ac74a53b78e9e21ec39c93cd1dc54c2e02c8179010e1d4c43587910e9e21ec39c835b26163bdc9938f2103aa071c001804aa6170164043875310d61f94975c2fd05a714c423b82d2a58701640bc80870ea621ac3f28f0d1dd64b0c78393031dd23a4a961c59b28693d6610585991ec6101c0bc80591dce021a774c531014a09e423b933c9dcf1d3c43d87391e2a08a477e93cd1dd116661188179044e16647739303045a3bac77f8e931ea3075479bc27925653b9e20484071ea916660bc8059010e1d4c43587e50b32182c333c53108ee05e402c9303045a3bac1528e928c1708b478345998a6211dca1282fd05a70e4c1b642a5814a09e499e420b8de23d44169820b24b23d6415280950c163d142cc92eb02de4c2a2cccf690b32105c02c81a5044a166c33392a08c17025402c8179054e3da43058f231c531bfc38086690d0630e2305c6f124b2182c7b48f59082e021c3a7887b0e721d4c43587e504463da47ac84171df2166ca0d836e854b3d441698f690de2082c92c8f59082e0164788809504563d140bc82a48ccf0754791460b8de249641c98f58854b1bc492c8f590726508a105cf5105a63da47af820b01263c8c1128f4504420a922cbc59b1851082e7a882d31ed23d7c1058f4504563c4430785970b3308bc77c459785a61bc41128f2303aa2952105cf5105a63da41058229054b504c78842a383e20034097420b9ea20b4c7b4841300b205e4043875110fa1e7477c820b1e22183c15381a503e1082e1698ef91ea23da4209805902f2021c3aa88510f92137c2738e290dd2088479181d50416199c15182cb059248dc13d827505a2182c91242a38cce01640bc82a5054606a42cc85972449082e043875310d61e443a7887b0f5a38a437486f1049a4a5416881f903ee067c95081c51dce16642cb827504164892169c09525863d441698f37276e3d24947817b00b2021c3a787530eae21ec435882b0ff61f944299421045e3c6ca0586692802195aa10c2231e6d500637883932802193ca10540187261bc4a005421886210b428a83e506da0bd41f053b782f60164153809504464a3c04393b70e9e1d4c43d886b0ff61f943788c3524b24a3c37f87010d0630e432786691e3e0e4ca00d42906e20bd428a940107c14ede94780870eaa21443e486ff0e023c9c34182c91872090c4ec53138052013a79bc0951ea20b4c96194211e921bc41f1830505ea4964947817b00b2021c3a9886b0fca3cdc112943b2626166c1434f379ea23d24a058ef1276e3cdaa10c6f107c60c1417a83df07ca4964947817b00b20a9c9dd869b0d4616ec0bd86f1284230bc61a864f287150863aa88510f921a6c35185bb28423bf2143c2871ddd50ee79c8ef527b63c7aa10cc2f059607044ec4f49a5523d22961c2d30de20f7c1f183e505ea508411492c2a843) (q (ReplayFast.packedGroup 6 0x1e743b7874f10f61ce4008819f0de2198c30582a71eae04d4608800f001a109427383cf2681182e12387fd0de2198c116860b2586169c1d18f128ffb00440cf822d1e95091e008819f0d461a6c37f870106b61ff43418e27045e4aa42dd8ee3048e3bb2713c0110dfe1c043fe8683033e48dc1148f4b1c4e05e47ac4e278ffa48dc114819f00223d2c1c980590de2021c3a7875110f621f43fd87f11dce3d2478186691c4e10b4a028f3e9dcf1ff491b822900b2021c3a8887d0f3a1dbc3a7887b0e72067c00886ff0e021a0c7a583931dce0a9c7ab523780221bfc38087fd0d06067c02c9237010e05e47a48ee31e3548de37f87010d060e4c3a7887b0e7248dc77192ef1df948de1ad869b0d4616ec77682471e4d1ff61198011046248dc0bc85270a6214b423b85330ff948de1c98059246e021c3a7875110f621f439c876f25aa4bac1538ef125df075402852eb833e016497552d580b20044043875110fa1dbc3a7887b0e7207940cf93a325d548de91b8393045a4b0e02c80870ea621ac3c8875110fa1dbc3a7887b0f5a1ce40cf86f11dd63c0c0ea9229009e163c00080030cc604d40e28665057e093291bc011045a3bfa7b2cf3f0c1e375a7accee31e913d5e0cf8059026a3044000800d009e08ec0f54f4ba7463052773cf151dc719a46ee4edd9e46120474a4e29854e2732008c2230021389e17e93fa9c4b1204073452782f205ec7a244438a7238a2008c22500210f56977808685ff3d241ea8ef0835309e45c4401185fe06a47788011033e0164298822708ee3d2471383d58d461a6c1ad844287671f8c43e87f0835306a417fc409081a101c113928c835305e4008819f00b21bc42988477044e021c3a8875310fa21ac3b7879d0fe21f943b2837107660bfc0d4925926060a94a0c822125850ece2988477044e01640bc80870ea621ac3f283710ea221f43f8874f10f61fec39c852d0a661bc477a8f5b054a3a6c2448f57074210ac1f283b307be3d521d9c19f00b20f549fd923686e30e4c1b84011833e016437883b309c600447a28ef11e7205ec92c8f3f044e3d24043874f0ea21d4c43d887d10d61ce43f887651eb20bd40078f4b070e0e841be8f4108ee122c0738e9889c71bc4205840725f900461d9819f25aa004460a82a71c49004602c8179010e067c27183a10022505c3aa885110521d4443e87f102f2067c02c8ee680230e1c02c8179010e1d544288829033e0bd4008837f06fa163c23b92a1054a07442938edd1eca040c75044e38ea221f43b7874f10f61ce40bc819f00b2138c77182a725d750bc09a4ee38eaa2144414875110fa1fc40bc819f00b23b8c2918ceb0a6a088496b8f0f079e0e9c1f38f04a5ab3054153923784423c1a914c0870e9e21ec39c804f00064a827acd3fb1e9f08847814f4b800a4ecc0274ee79dc6148c21183cf04424b5a771c2211e2138a62a88dc889c71d3c43d873928350f56002804f03a23b8a1d9c19f0d461a6c1ad82270b760ecc77882471e910ece11383930812067c02c86a70d361bc40bc80870ea61d5443588510fca20a41b8847707aa0ecc1f1801d0442501c27180f287671d4c43587e50ea221f43f8869b06b61a8c2dd8409033e0164714942907664c9c2cd93fb1c490ece3a9886b0fca10240cf869b06b61a8c2dd8e2928521d4443e87f1072601647b48f631dfa3b9c23d83cf0b2a0a9c7b383e71ed62f241d98f529c530da46ea43d588120e4c113875310d61f943a8887d0fe21d3c43d87fb0e72067c3788e2907aa0f7c1f183e505ea10b4990942887ab0e4c204835b033e0164a0d9429264e166c1ea8ef91d8a193c9da4e298dfe1c0c2a8819f1ed23b5c773853927bd0dc61ad836d06e20bd417e9245264e3d8a221c5bb048f166c6ea419f812a067a105c4870aa9067e0cf820b04623d24206822f1c51082e123820b0a5a14cc2988477033e1c0c37f870108863d242068e29044a1a0c7799303090e15541158f4b0cd23d3c0bb812d1d2207544ea4f4f8cd2103402c80870e9e1d4c43d886b0ff61d9421881a90742075496a8f0e9e97016409292e31d2a0294980933c9de71bfc38086831dea3c7c0ea866914b138a6123820b0a6211dc0cf80591c4f3ce49818e990eb302940bb8749810e4bc40734443833e089c12386f104663ce42219259080e3cfa221c247041614c40cf80591de23ce478d81d52606121c74c8f4102ee0e849e443d9809a00141b642478e92082c2968533033e01642048393048e08c47a4822f1e3619a421888030f961d64043812d1c51091e1c984090e92082c29685330a6211dc0cf80590ffa3d24123812d010e110c1ec42478d360d6c35185bb048d1ff61c98409046608b47818ef11e3606940ea87fd06da0bd417e92451e7d1ff637887e10fd221ec41587fb0f2a10c40e386650b1e198a3a4c223033e089c7a487490b3608947784749841614c423b852d0a66067c1ad82271e920e4c3fe83d9082e1a6c35185bb00b21d246174e2584423baa1ecc41706b61bc43a7875310f621ac3fd87e508560db41b883e505ea0f6499347fd8726067c1138f49082e082c29685330a6211dc02c82fd06da1f843f2887b10d61fec3a9842b079248dc3a4c12d010d137e0ea8a4e88871d4c43587e50e9e21ec3fd839305fa50d41b6859b08ee3bb4295866909bd) (ReplayFast.packedGroup 6 0x3a6a270cf371d25136677f82d1034a139a13ac0111d5a3aec75a8ea90126075413a8531091e3a2c0be8f3684eb00441168eab034a4e24304861100ba3ab40ea80931c421ba4378860b1d7e4bec950808709ce1d4c331886b0cca1e4494a929b03fa079c3608275182a138426c92248fd308c41ad87e925323d4c0748f4d045a3c947908f579dee3d4474e4f5380221a6c352817d02e6182c74685310a5a3d3e2a284969e9b0244049930528613c9617e840f00ba04fc04e9299010e1d3c3a8875310f621f443587390e3e1d943c88f1d1e4a3d2e748933701cd3c9609f80ad013a4a640d28013004e3a0473b81d504f24a6a78ec13f015a3bfc73f871d1dd53af62988f1d0a591fa60088ebb04620bf420780e900223ab404986a70d361bfc75481d50fd214c42968f251d7a122425d85451d160a441788ea504f20e4c16a8b2a9e4b14c423b839506da1f8443d873900a11fa60088ea903aa08b475581a5081e017404993890de2182c04392a10e9e163c43d86630f5a1fec332824903ce0e4c21683c9182909ee04a8e7f004e4ffa074c01127121bc411380e91d623d2409f801d04f6183c3edc3e31e7d09ee7a780e984460044378827b01d249643c9c3e31d6a0dbe00e813e81d309ec113801127121a9c34d836f253204ec09f82910282007404e80ad04421f6c29884770fc61fa43078ef71eaa3a7474281a5090e09e40138f5d01d21d843b3887b10a21d6c3c980c10396115c2c785931e9a0dfc1d48f608fd34a647868e9302fa16623f1c5311d463a2478a8efd1eb605f413c8027034a121c7798f670ec21d9c43d88510eb61e4c06081cb2536115c2c781d91ea60dfc1d48f6a8fb7088409f809d253200449c4860b06e2166496b8ef71d3a069413c8b2901ca079c3b38a7510a209443c98ba90c9e072a2ccc13f013a4a64008938900ba104c3078eeb1d2609e4072876710a21d54043809101123b1c9678e6486e30044305813f013a4a6478a8f691de6016c947876710a21d542cc808686df0884782427b844e0044378836f0a6211dc1b883c707be0f8c1f2801d05ea0c1409f8eb31d863aa4991802b071a105c1b987e10fc61fa443d887d10561f6c38f879506560ca41108011271218942ac8e210dd24b9475581a526124d2400981d903a209ec13a843d254d0dc61b7853108ee14b41ad82270d361a941b892991e3b12fc24b437186b64ba40088ec31d523aec2cd82fd06e63a9c3f481a103a220ac3ca81c686df1a6c11386a306b616ec00886f10c160dc41e383e3003a0bd4182813f1d663b0c991838d082e0dbc44c87e510d61d4c9dd47fd827e027494c80110c163a8ca0e8efd04f24cf42ccc0910112389a1b8c22706b64ba4008860b27121a9c34d80950b324a6409f8291013a088467287fd00b6021c3a9886b0fca1d941b88ef309024b9a2ccc09506b64ba40088ec31d523aec2cd85989e0b00449fe4ce58d361a8c1ad85bb1b9e3392779cea31c523bf2773c17d1d463a74770c60f1d2538a613c80e49c4f3b5c9678e748ffb0d6c34d86a30b763da477c8ea10b361ff26e7cf150b363baa672ceeb1d261ff613c8b9e8fe301343f5c36d0cb34b1439c460b82fa060475092991d7d166602e87eb2869004604a801089c73bc47a486a30d361bc42dd8f390b36373a245c0ff05210f4e20692a885a33c842088f22850f4f4c64841c585aa32420cfc6f125f90046008819f0d4e1a6c37881c50812103420384e3251a1264119824705a249649818f3f1dee0a1c2cc42d1881a1024203928d033e3bd479c8f5503aa08b471482d0850f0a4474e82a704f22c6a123c6f125fd0716008819f0dfe1c043058683038a08bc95482470cd228b40ea8286848f091c008860b038a08bc9548ef30dfe1c043418059024a3bb41e9808702f64b8c9818f2287a71d4443e87f107a608ac77f43d38de24964790819f00b2183c9fd83d31456375c17c81d9084a3c7479283a919c9071600886ff0e02182c341819f0cb23b8c30581c5045201640cf824700221bfc38086830cb23b9c0bc80870ea221f43f8879d0ede1d3c43d8739024a3b820e2c65900221bfc380860b0d06091c0cf8e27038a05e40bb87fd0a4d0716305865900221bfc3808683033e3d64305865900221bfc3808683033e3b8c3058059010e1d3c43d8739033e091c00886ff0e021a0c32c8e27251a3bf40ea81c5009e0e1c1d0839b1ece3d4c181837d08ee122c1528ea2838b0164043875110fa1fc43b7819f004600140008003004a0f3c09881c51cea0f940a081f900f93b9e3788f491e723c0c33492591ec93b869468f15274a4fb47708f56838b0164043875310d61e440cf81d5252e4f440e24ee1982210941e74e279dc63d6a32cc0110dfe1c043058683048e067c02c86f11e363c7c7938f4b02f249641148f21010e3bb43a9886b0eca3b847918e270cb13b86298848f08ee500232cc17900b2021c3ab882b10a61d5442888290ea221f43f8874f10f61ce40cf85230cb210a4213941b079d389e6ed864f1bb9182e1198231048e182c0bc81770a4e3ce43fed3031d31182e12387fd00220164378860b1de208b40ea8f03034a139c33186651dc24a52305c19f282e004437f87010c161a1c12387fd045a3c1c96185a7070e0e6c1bf83031e09182e02c82470ffa021c3a8887d0fe2)))) (q (q (ReplayFast.packedGroup 6 0x3da2123d35326fd072600486a30d361bc471c8e411c96394c153860f181e48c498185bb0b2e39120d3c0991da103a615393f6810702647654011801238ec07e8f0d044e3c542098eab25ca3b1c0088f1508261d4c43587e501064c0c2988f0708ee0bf46e7837281073c542098f1109ca4f72008c099010d0026004822f0de203a40e480090022020c1158eaa8107020c0088ead1d52075437880e924b23ad41e381a7010a01fc00482d125524c8c13a930881d3002411580e92532020c004801127120b4495483ad048e4b3c96392f706e2183c0ff8e6e86e304fc04e813b028239e404181a700fe39fc78e802726a9091e0d3801127124d3c3079350834f002404a822f048e1bc40e4824701061bc492c800900223aa475a8ead03aa069c95484170b3608ac9f14247801208bc004824706e208947a6437181260024008937c848f091c00483d305a308cc0044247801208ac123805b00ba3c32123c0112712020c00480e9045608cc1d692a9010e1d3c43d87391e3a183c9ed8ef681d3002411582331e09020e112800980221bc40048eb1027e00743ed801100124e240418ef104523c0c30782311e91020e02e801100124db4758813f015a3a0c09d814101d23d349ac8f1b0e3a1cec43e8747010605c476592cf1cd60fac033408381d2002478d801126da3ac409f80ad1d063d3438e873910f61d843a7805d013a021c073841108ee14c47a2400981d20044378808324b200241148231048e01fc042860b0a6249141ef8f5308ee0bd418283e5253212247568eb51d863ba41b683710fc1091e378925900221e4c378824703920b421b8c87b0ff60e4c334842c85a300447568e8b25ca3b0c0498417010e1d4c43587e5248a0bd41828eb3071a0db423b84810a623afa123c01125323ab49728ec30126105c043874f10f61ce49228305277d0026378808324b203a4008800900fe02143058531248a3d4c23b82f5060a4a642448eb31d5a3ad47548ee9005607543f5804e801303a4378808324b20f1c0088009048e3ad477a809325323882004c0e901061bc400481c9827e00741f14009834e0f1c0088ec31d5a3aa499184170126075492283051d660e3491487290012071a0d3c6f124b200441169245003a0c1409f8eb31d5a3ad475492e500560e3404981d5009e1ce443d874f0812021a041c0112712020c0e482291e0a4a647738083039208a4782813f015a027400e80e91e9a4a640d382d11eaa3a747428f0d004e016c1b88499010d0dc63a7875310f621ac39c876506e10b4604181c904523c1409f80ad013a00740748f4d253200449c483ad034e01749ec8011271208a426f874f0ea621ec43587390eca0b443078f071cfe009c1b8c04d01ce0e1c23b837c85a31d4c43587650e9e21ec39c8e891eb6009c025804d01ce07841c384771ed616ac1c041c9834e020c074801105a24a6409d81c902fa05cc305933f1d1907260748083034e0b447a6929903923d5c12341c9810603a40d382d106e2101c9af805d027e02747a69299010e1d3c3a9887b10d61ce43b28ef309b2072473e8e7b0095072602e80870ea621ac3c8874f10f61eb40fc801127120754124864f254207240d082791d1d136674a8e291dd90dc609f80ad013a007409d8141253216643f1837085a300447618ead1d763ad4754805d08260b440be860b26063a2a168c093010e1d3c43d8739012600449e68ea6834f020c074801127120b441148f0525323d341d68ee71e0a04fc056835b25d213640d38f0d1d0a016c013929284f7507c29841a780ba021c3a7887b0ef61ce40089389027e02b409d814104f6069c3078e2709c30b540c644d99e0a04fc04e929906b64ba4008938909b20174043875310d61d9426f84e10c1e507407344e19c4a3c4226fcee11d4513667868e9d1ebe016c2408748875b3c8477f860f1e4d0b461ad808301d20b4494c8f5301d2020c168869b25320d6c3528ebd010603a416892991e9a04fc04e835b25d21384043875310d61d947a5808301d20b4494c84e1027e0274353869b05223d341ad92e9075a13649af81f909bd1386352869b06b6126c35185bb00ba3d8c74e8f5f264e120444a44df83aa0d6c34d86a30b761ff494b859b185e0afc1ea44d99e424ec474a8edd00ba4cf21d6c2d125323d341ad92e91e4a33941b88f2100b60694993943285a30d6c34d86a30b7600447618ea90b36004426f8eac84eb0e4c394408384621fa4074801104ea4a6409d813f028202b411682d1010605f40b9860b1ea63a5473b8e931d1a14c42438027259e3a7c72b81ff07424e72168c0e90fd209d494c8f4d027e08b404e82d10a6211dc1d68eeb1d223bdc02d80e70ece21443aa93d8875b0b4429884770a5a03a43f4827525323d3409f822d013a1c0c37f8701075a075427384870aaa4b3c10d8e5f13550eb679093b11d2a0174203933c85a303a43f4827525323d3409f822d003a0b447768eeb1dea39f477c805b075a3b642d380871df61d3c0f092b685a303a43f4827525323d3409f822d013a007416881d509c2139c1d684d91e6e3a721d6c6f1075a198a273cf371d350eb634d86ff0e021a941bf8385092a0eb434344d9834a016c2c784e7261210443ca8ea1105609e497c42d181d23c8478f93b11d2a0b4402e933d09b211dc1c24e219ea2) (ReplayFast.packedGroup 6 0x7167588ea926fe07ac1e581c483d7025c0b9805d010e1d4c43587e503d6025c0b980870eaa21443e4874f10f61eb416a93b925da0b1c1168eaa858f075c76080091c664dfc0f381ff058e2efc72c81c109322eea0f5c6f10cca19b43318ec10b1e169c29881eb1d6906a600880611d623ab475280971d7601740b98ebf25f6021c3a7887b0ef60b5475f8ea5012e4f3a030c061071a06a2146c009022239020d4c0611e7e06a438186ff09b107ae23b930683533b2c7a284e50dfe1c0c2214061801207ac271806100221bfc38081eb03521a0c0bc80590d4e1a6c24585970c16183414684db09ce4d8c1e4809b0cd2149c3a7887b0ff648f4299852c8c1b07ac0049339002201840f586ff0e021a0c2cb860b02220024353869b0cd203fc1488e3104f22ea2305c60b1e2d0bfe37882a705fd165e2cb8f3489171bfc0bc8059059e0bb42cb84130c1604440048e390136021c334874f10f61eb49a1824c879b00243788e3b054e183c9b341a983d606a400484e2835306a40f580110012122c1e68e4e89171a9c34d84e509b6122c14341a98dfe004417681eb02220a4c07f81a88c1700240888e3c8b2f002495142d18de22ed45de84e50c1e3da20f5c6ff00220bc4030817900b207ac7908f631da20b5404b82d11ebe14b42cb878110a216ae3aa93d685a33b440bc8059251e021c6488bc30e9e04ac43d877b031907ae37f80110e0607ac26c82d08b331bfc380868309cd165e299819285a3004403086ff05e21c0c38086830aa20b4476b8ed509ca3b8a168c6ff0e021a0c16a84e705a23da20f5c6ff05e200243818e3d03d6136479141eb8d4e1a6c0f545459e2a3b1c16a84e78cd232d2169c0090de2394c71d8e350c1e0a9c16944e389c6392a030c22d00c1126601c85ed00a90186008800900c2392c24c84e382223cba24ccf0d054e3c8437f82f11da20b545e143cd82223cca152c6ff02220bb2105c755010d07ae27284db050e0404148406180220f3403081eb02223bba0f5c0611dd60a9c0088eed0e061bfc1788ec505aa2ed427284d91df1018600883cd02f2016410580610a5a15141528499054e069427381f909c607ac3d1882b0eae149e203933489cf065c98d44e382223c5a24cc53108ee05e402c8eff1e1e026c27142a58a6211dc29685450a261c0c380821b0802139c0bc8059080e149c7338e710136021c15287531cae21ac24c8e6c8a4f101c153808f07d60a9453c81ff01fa3a52273c53108ee05e402c8eff1cca3c3c04684e3880e021c33387531e0e21ac24cc2fd071e4e9a030c17900c2126415381a509c6101c02c8f230136021c3a8887d0ede1e740f581f926364b840a08e87014204ba24cc4e31e21018638187010436100403082a7093239cc271c4e50222136e353869b0dfe0a34176828689330fac53c8bdd03fe139479140619cca3c442728060841700441e687030dfe0bc4105849909b314b429884bf0aa912660bc805907a60a9c0d2842d0ea221f43b7879d03d607e498d9319028204cc09780a5282110b620380870136026476443d38dfe1c0c2a88eff1d8e3c4416a82d189ca14e4643420b8dfe004417887030d4e1a6c380840102d20b4429685310aaa1224148820a85a31c0410d87030dfe15441e982a705a2139447a8bdd18162ed453f80630312396a1e9c6ff0e06154477f8e651d8e3c441f582d50a7231621e6c17900b2002471c8e3b1c7a026c20382a7034a021c3a8887d0f3a07ac0fd8e36871b00241b9ce4102223ca217fc60f275506a60048e391c6248c40d4427589a21552105c7030e0210040b482ff054e082c1b982791d8a09d473143739d1a09d472b42ff9d8e3bac7328e9307d6051413c88d685a339cc76a8275828a0fac477420b8de22c8c58d83c9162d07260858166833f074c950401184420042076c3b100a901861f58d3480474c7403440118d461a6c3788011044e091c0bc81770a4e3cfc7788f031e923a64981860f0b763ce4271859b025a30a2008d2e500121c0c37f8011044e091c0cf82750046390479f8f490c1e3ca408880610a5a082c298406186b6502c17f40238d4e1a6c14882a700463bdc70f8e9c80471a9c34d82910046072413c94131d45008e15386f116362c8c1e584e509be183c1e680a51dfa3da40d2853108ee0a9407687670eca214443587250f421dc400981eb025e008c03081f9028201d473a4275833e089c123869b0022002435282751c823cfc7a4860f09c613947a28f29022e044424b938284eb1a6c11386a30b76067c12386a700220a4415382751dee3a747b1932704f22c8213ac19f044e091c00882750d361a9475e41c9a8263bf20cfc227048e1a9c34d801105223c0c7868eeb1d263c5413c8413033e0d6c0e4853108ee0a9429884870a5a002471d87030dfe1c042aa808f1cca00e416883fb06e30eac02a42d18072065c03b41c9a8122e220cfc6a30d363c1c2dd8dcf173d00460088227048e072407e8011044e091c168930306b6067c79f940b1e92183c17fcf451d961c0c37f86f10aa214e46e2419fa6060d6c12382a705fe504c306819e85ff4c0c1ad940f282d0b460e480fd0d361a8c2dd81c90e061bc41688f3f1de23ce47a482ff0b36183c614812b262e2602168c2a709b61c0c37f82750a5a14c4244855484eb0a9c37893ef01d2)) (q (ReplayFast.packedGroup 6 0x44484282d5031a050c0859054834f05e413c939881db42ac8468179227a0a9c146879f0f3a21ac43e87650f8e4e640768111058e434a09ac13522b6464485e917d1fc2425c0bb8093034a01640ea81a7048f07b43cf879d10d621f439e87510f5e091c028427b84f60e1439c858f10f64c3213dc04b00a200ac1c393c72399069e0fd9122826b069c8a2913d1f6242ac846805b054e05e405282c9026a016c146879f10d61d9413e827b22d909f6049827c851b016c146427d8f3e1e74435887d0eca1d4413e80e685930a9c02d877310a21e84146c1f1034643e20d3c1a701da09e484090931f12424402c8179054e06940f8879f0f3a21ac43e873d0f8e0a3484282c785aa0b22146c093020e0a32152c0a120a90a3638e9054834f069c7c790af2102024c0ea817d2565069e02c8179051a05e40d39174852315242a5870a851f0e148cc428d854e06940f8879d10fa1f1c16541a7a1223eec0ea81a684fb147c0434247810e107c12441eb833e07c20d3c0932565067e9c28772823b1c1c17640eda2a209e484a40e58f961fd204ec2250021018643d876c802302747978011013a3ca2008c0112532027409286a70d360a3c3de8061045208c4076406180220494353869b2532027414787bd0dfe018417680e5259e1c0c38081eb0802091a072c09d1e520044030809d02a6039409286a70d364a6414787bd0dfe0bb40cf813f034e4a64351869b003602b40e6811d046201541dc82fe81cb00440d3809d25321c0c380813f015a047402a83b507f502760308011001202740888e4b1c82017409d815d02824b3c94c80091c7a38c49a28e2d1c5e05f401680e500ca1d1c43e87510a4d039600481f903fe4d7c71d409d8012027472081171e820044092936d1d96018478d8f3f02e20a4409d409d80c20044004809d1c963c84768810b012e0b5408b8f5d25323a74742809f1da24d4409d8141031a1dfc435876501ce11dc23e93831ebd027603080e504521bfc1788011054a042c08b801100c209f40be813f013a101c16382d1051a039a168ced308ee11f49c18ed4858f004409d814104fa05f402e82c7012e0b5495d42c78022018411481251d0208c41d687bd04e6020c146c76710a21d54146427d80ba0184008929904fa08c4a0642a5a532002471e932f1c6238d40be82d5054a38bc04f8009253238c402e813b028206343bf878110d621443b2875501ce021c23b84110a62393a152c0091c7638f438093571c5a086c0ff8aa481cb01840088125001203949b68e411e7e3c6c08b813b1e823b2c0b882918282025c02e85270a7a4af43a740e580224a64030800901ca392c77b8f2126a23b4474e810b04f2025c16a8e850106045c3b08f5d10f61dec29e819281cb004403092990d4e1a6c14886ff05e20a1c09287bd0796017413e817d051a04ec09f8141013a0392146c05d085903960be874f0ea621ec435877b0eca039413c8eed1d8a1c8c270427da5323a3474a8173012e0b54043874f10f61dec0c681410275020e04f80e480c3088c008806125321a9c34d829100120dcc09d815d259e04943de92990d4e020c1364247854a0a1a0f5c28d1d2d054e0048e3e81070b9c088828700121c0c3808e391c9638c413c83c908022d82030c01100c23cfc11080091c82069c02a838700ba3b2c092936d02e23bc494c86a70d360a443de8f030c1218440418407010e1d3c3a9887b10d61dec3fd87651e52101c0b880091c82388c374810b022e3a0c7a0809f0a7a0394073842b031e09dc13e847907d2054c912419f858e0a1a076cf010c1e3cd2030c22100224a64353869b0522018411381250f7a1bfc12382ef0d461a9c0d980ed0dfe1c0433e819e81db069c02a92990d461a9407683b9076e047418a80ad0041069e01d81a6833f4a643808257043a4d5c01c811d00aa13540cf41a78e064d920cfc03905a607ac77b93511e1a069c7b18ee51ec2069402d840d0b26067a0f5c05d09be101c0be838d0c1e3a240f5809f05a10e360be8eeb1d8e3c5476d8f1304f202642c981d307a90b4e02a86a30d361c0407683b70b76162c2fc42d180ba137c20380870ea621ac3b280e504f23bac3078efc858f0f2474b828d16c10a961e48b60851b09e4777424780c21a9c085826e81d3021ca1b874e80c304943de80091c96089c729860f044238ea008c061002208a4118824680c301847948061051a03a2030c2c701d20044353869b05a6018408880fd051e08c41688f3480c303a4169806105490bfe1d785b085a7018400882290462002471e8e4b0dfe1c04729868307990b4617f8f2e858f00440748009045238ec0888f0081d303a479f801104523c0c03082311e92183c78d80091c821bfc38187010de21a0c3348c311bae04ac79481c9131103a637f806105e2004411480e91e423b4478682d527d503a600880610dfe0bc4163822905a60b44153838d01d21c0c02a84430aaa14b2221c4d107a7130c29542d18dfe1c0434185451dfd03a61e980e9054e3c8c76a82d505a10e3638187010de200ec01c9315007a395420188f511fa0f2447742d384620042163c229001238f411882d283d7026476b41c586f2125a0d4d2c103e101861118011802201847578009022238ca008c0611d7600447588ead0dfe0bc475282d50352071476185991d59) (q (ReplayFast.packedGroup 6 0x16c9bb47e380b64e5a302c0950c091f8620593b48fbb015c9ce408382e2020a3edc17101cd1f660b893c08faf015ca1346178dd6185a30ac6eb0c29184e375861289d31bb4274457f8d6615fa2c0c6b30b0104be02c812e80d3015c03441ed80b607b2098c0590261019602b806487a301741e8413380b204ca1e7c05d079d019e02b806680d7015c035445d8d6a1172230c6b508c1117e35a845e88b71ad422d41f180b607c236bc6b10dad0aae37782aa89db1bb427644eb8dda13aa3eac6ed24250abe37782ae855b1bbc15646db8d621b6a22cc6b508b11f2e90492068b071acc2c1457b8d6615ea2bec6b30af91f2643988628f8f21cc40a47b990e61ee23e2c87310751cf6441873c8f63220c3fb47a791061e9a3bbc8830eed1c6e435871a8f1321ac3c4475f90d61d7a3d6c87b27c9199e43d86668f5721ec3f747a98fae1f523d1c7d70f891e763eb87aa8f331f5c3cc479b906a20ca3cac83510491e4e41a880e8f2320d43fc4779906a1de2180c85d06011e3642e884e8f172174423478790ba1fb23c0c85d10791c8644687208eeb22344244773911a210a222c7cb08891dbe3e588548edb1f2c41647678f96206a3b2c7cb10051d8641588528ebb20ac3c5475790a220a23aac85110311d4e42887808dd321f4374475190fa1f723a7c87d0f0d1bf644586fc8e8f222437e473d91021bf2395c87f0df91ca644386fc8e4f221437e469990d21a62392c8670d311c8e43286988e43217c34c4445900a1112180c7d90601004e39580128e3f1c9c009471d8e4a004a38dc72100251ba638f80128ccf1c6c009448b8122122a331c0a525a10a8e0b782a28c3f1bb49ca461b8de2186a30ec6f10c3d1866378861c8c231bc430c409d878e0272004c009253d183636292628c170c2c1be46098012394a2ccc0091c99165e0048e4a8b27002472245498012390a2a2c0091c79149e0048e3a8a3f002471c44e7801238da271c0091c6913860048e3089bf002471944d980123902216c0091ca103b6119840d22dd021e076808722b6464424c90e5217a45f479e8f3b09b23f84216907701f2469226dd25503d910b60ea809702de069402c80a1028610b4013871d05ae1ce439d873d10f621f4435871b0eda1e343cd875d0efe004c151813126124a6c0f680c1031e157422082a90d82080427c922489b304048d2449981fe4692245d39f00950d7e049802701420d7a23cc79f10d61cf420f43e99f0205247bc408781da021c857914522ea01640bc82a7034a07c43d1882b0eea462c07f90d9054603e483742a380b202840a1812e810f0a8c0768087215a44f47dd817907d2435416a842d20da03e48bc44438ada0082216c09302864e7c38e43e981fe45e21afd3550e390b1e42e87a8810f0a8c07683e9085a0b1c7c790a3010e417407c90b4858f069402d8179054e0d7c0f8879d10fa1f1c22180f9058e437a221c2a702f20b1c832442d9f6242ac869809302f20a9c16a842d20d603e48a8408785aa05cc0ea809300b61c7439c873d10f621ac3a7877f0f62021c0c9842127710d7e02d81a5054e07c43cf886b0f221cf439080a103d6050c7cb809303aa009c9848013009e163c17a835f070e0dfc876442d828607240c643e980b60a8c07683e9034a03fc07a842d10d61e7c0f882a7216910b639e8fd720e6107e049871c87d303b407f9150871b1c5c90b42a381da0a8c1c6810122f10f563248218879b1b1c36f438d81fa0e321e5c3cb028a050c80543cba042052483243b980b60a9c0f887a310561d340f5800100c90e361c683af820242d21c6c1a5071a07ac05083ad820203dc839438d820203dc1b9d0df028641ca0f5c05b02f20a9c0f5812e854704048a841c980b61e043be885110fa1e843b782a2826b1c5c90c40ed826a03b48ad9191217a45f484b8059034a0b2c8728097039241140ff814503da1e8c415874d00ca00b483b82ff821646920e4d1a5007242f416590e5034a02940bb8059039207b43cf886b0eca0bfc0eb805523be045c1d880e723b611fc8e942ff812e0bfa0e4c03903f24c6c03c850f03910bfe0d281ed0f1e1e7c3ce858f10d621f43b287510f5e039c043824908ee0dac8e98383076219b48ef42cb822246920f7c1f925c103b607690af228a45d417f909281db03b40f782cb215a4244819808d05a2435416a814502f2069c9c3818c8597016c0d282cb2102403c0bc82a7011a07fc0f887a310561d343ba9095022242140a28065000204ba165c1a500b605f413c8373071a40640ff81ed05961e7a1c6c27902fa069402d82a703e21e7c3ce886b10fa1e443e3929b2796073c16a90ce86e70a3417fc1a505a7016c15381f10f3e09f64358765034d07be89e90ab211a40c402d8179054e02940ff81ef0f4620ac3ba812f028a0524869810520d503b6076827d215a42440bc8059034e1d843b3887b10a21dec3d6875505a2435404b82d5010e06340c98141263607e4210824a85a304448bc427d84fa420414682d1012e428a168c27902fa069414690a305aa0b44165c86b059642d2168c05b0efe1e7c0c681ed028207e498d42cb8eca020c164c10b20b90a3608890b484fb069402d8179054e07c43cf879d10d621f43b287910efa1f1c13e8097051a09e494d824127950a3684a8111210909f60bc81a7212a) (ReplayFast.packedGroup 6 0x205495f47af83f620cc019900a8dd306943c48f7902161ba23c4c097028a0da2374c0a5034a05bc04b818307960da48058117209e136e29e886886d307fc416428f81da052c14790ad2032428c0d281ff011a07b43cf932902220d7e7c781d5004a012a147c0ed02960dac81990d502223eec0ea808d051e03fc848428f804a012c39d92ab014a0a3c083906c851f052405f40eda15603b489e414b810e1e240a59145215e45d47e5835f21b202440b7828f212603e483784db004e05bc02c8368851f0a3c26dc1d1221d107e026873925be1eb433380e70812103417a8477233246842d38384851f029402c828f0052443a147c1a500961ce496f92cb0f5a199c073930908120bd423b828e86bf42bc02c80ff020e424c8378177004e0d7a147c58f051d0d7e04a841f06be013220fc3a1022a46721b4c09500960d7e39c88630f59052e3c48087029644f48568fbb00b20754049835f20da03e48488177014a440c0d093cd00521ce439d86e925be4b2c17a80e7038e11dc1b4858f070a460a1afc093215a01641af90d502de107c39c87d70f590d7e04990ad00b21f5c07f909102ee1fd20c6c79f031a4bcc1398662848f4ccc395414f803e0d4a0a5c82b0f12053c3c4886b029620ac3d78247007e0d7a123c4db048e07e40688074848f05bc04b81a5048d136e0b780970306069426d824682971e240a5886b9f1e200c853424780b6091a1afc80306be050c834475ba5be1d6a415c0ed21551e260438789215e016443181110216045c86c906f233a05bc04c882a90c7103411991a08f13021c3c490ad00b2026c3eb81110216045c86a906d230a05bc415c14310551f5e2068233230d1e2601c805b0f1242ac0d2809b00aa04440858101214642040b8886b03da218c98f81d70fad21ae01c84da90c7026c02d81ed10ce4c7c33687d7a57e432420483b121891e2602d8039010e03b41b581a50306025c08581170fae05bc3c44855812e016c0f68867263e4afc204866d236a0ec48e0483b80720dac04b818301da0694043886309b620ea22bc457018120ee0d281ed25a61e7a40ac421031d1ebe04380ed06d61ebc085809702de069402d88151f4606940fd878f1076219a40ad36f275221540f647af8f5e3e0440a8fa290d34abc0c7485d81ce4eb4098418d82de063241ed36f10331d8432b418d8f421d4c9a5818c8f5f060c0d28039022e1ebc3ebc1ed09b707e426d47af812e05bc02d87898f424c7c3a992bf02de1e240a1818f0466103429e91f88f131034119907e89b7206403a436b81da052c0e790cf06d611e60e7911a86d704440a7c1cf03aa3e8a0a5c0ed034a016c04382bd0296024c0a7836b1d9a3b3c81081ff004a07b426d886727521d343eb80650c5a140c0a6881a86d7053c0a5809301da06941b58107208207fc012883c86d7053c0a580ed06d611e238fc48f07090dae0d2805b01fe04541b581ff2016403c82780a1004e107c0bb873925be4b2c33380e726120bd423b847f0b1e0e14826436b834a07b43cf932906d511e60d2904120e607fc20f942b03d9067e097819f03e1053e0a7814b1006433a0a7c14b029e03b21b5c093083e01441d0907c829f200c88d8803034a016c08380ff06be053c8349089028207e4050841f004e05dc03a87390cce006402092df259644a4073930905ee11dc2c7838522590d7e0a781fb06be41a20a7c093034a210c0f6847920d1052e04d80ed034a016c04382bd0f5e052c7668ecf204207fc26d8867029e433a0a5c1a500b6052c7bc81ff0f1e07b42c7879f27524bcc3a6878901ea3e240bb80a501ce4dbc23b836b1fe20e1417a83030e3e00c47f447899ef20fa442e8f80829f07b43cf8789106600bc0a6814f037a18ac40d414b820a0af408881a5208207fc43381a500b607b426d93a90e9a41cc820814b10bb00b403247af8f5e21747cb810b21bd217608281071fad1ebe07681a5010e1ebc7cb803910ba217c433d2f503d9217601c885d034a016c0fc878f03da4ea4433936f02ee421408090de90cf194c11990ee90cb18ac39e4815834a07ec40a81ec90c700e402d82cf09b6217e0fc885da636206603c850f02cd1ebe076808710323f5c3d7885583f63e8a429c63b0e151ebe0d2805b0f1e07b498f93a90f5e092407f8f8902ee4dbc41dc65304663ff240ac1a50f3e1e2440a4819903204440fd911a903303b40d281ed0f3e4c7c97987af0492044401c9073014219b48e080fd00aa425408983b102ee039c8de847f2369205601981ba82970ae416d8f2b1e5a41cc3e7814b0cd61cf2076c087102a434c41d80ed10323ec2428c81d09d1213e032800303d9211e40e851709d120ee40a90d310763ec442381fb21f121261818354908f025c87c8843834600a441ec1ed2856012a41dc81521a603b40434835883a063a419c02f034620b6032938103d903b68a8809702de016c085811720d645ac0a180ed10571eb4414c77b104b14f40c7481b8dfa1ea416d4309809a04541d0916a860f0c2418386ae902b1ff47d888151033076c87c48158ffa3ec440190f8901f009c402c0a10fd9200e01481fb034607b43cf878903751ff608891508dcf1c3437347f982921faa3fbc10121211fd696d841e8fdf10e418f84588fdb4d5402547eb814207aa3f4c10722a1008e02b80228fcb))))) (q (q (q (ReplayFast.packedGroup 6 0x16c01493cd0e724b7c96587ad0cce039c98482f508ee0d942c7838523a502fe0fc8843224500ce03282250065021e2b085848107106c0c740338006021c85e8f8f042e00cc80c828d214605cc75c8eb7034a016c13c813320ba00b40a88083013e1d8c3b4924b0e3a4c94955931f254a082c42780670182072c102820709fe0c6421d855d06ce0c043944033842e0a3485190a704f208340a081c9010600cc04f80be841b069498d81f903da1e7c979820d042f0ebc840420d84f2020c0e4d05d0267042c85a40878006069402d8087042e1074165820d1c8e39247f08f97054e07ac1dc800d039207c400080a9040a081c3a2818f0f424c7c03384fb25b24afc3958847026508361069123034a1fe49d783ac8597017c0d2814507963e5c87282a703e21e7c97981a701ee421210bc1a506d6085c7f087f9275e107a10bc2cb034a1fe49d7821686d7017c0d2814905fe3f841f482a703e21e7c97981a701ea3e2217fc2cb034a0a9c0f8879f25e6069c10bc0fd020a4152043c003034a016c0328087042e107417f8fe11f2e0a9c9d781c903e23e240c787a1263e14cc96c92bf0266145c7fc92531fe2089c20b8ffc85ff000c0d2836b000611e417f8479034a46948728039083a045c8ed848b0f421d4c412448b90be07b223cc1a503d64ebc05083ad875a41540859094842f021c00181a5042e3f840f593af0142107e7c480f51f01085e0438003034a085c1b5d04503d64ebc050900f01ee402a10bc0870006044410b816306bb46940d281eb014241ca10bc003034a085c82282a703e21e7c97981a701fa403a10bc1a5263607e40f6879f25e603f408891a5034e42520d4c17902ee425a043c14100060694032808703523f847cb82a7028607c47c0879f25e6069c7c480f91fad06a611381a5035210741138141034a016c98d81f9042e09440f68619263e4afc1b5835c883b05e40b790e486bb10348f082a71862108460c408780ca06941ae819d00ca089c02d81a906d63f840438ffc86d714cc113931b007207e410b805500ee07b41c383e50a0e1e941fd8765075610ac206840923e90d7612782e720824c6c7eb41a980b641148288087854e05e420681a88007021c7d880032062022489e835d041a43e21aed0ab000640c40a2814921a61fa4835400380ca089400143098c821c2a001c35d227a42ac8ad8003215644f418490d322b60d740438fb101220a9c0b781c9031e003439c8059009a43e40d181f1263e107495f435d80ca08940a090ab0612434c0a1906b007e01d40fc80871f6202440b790f922a200a489e81a300b2456c15387e30f3e4c7c99492f3257e01341ae80a506d50d761c3913d0fca0bd41ae916306fa11dc3ed836b81f24232184c0871f6201948a8913d215602541b590f903460a9c0f8879f265243e401483088007000400181ea801b0a9c030933b025e00340f8412f854e05e4097408780ca42ac89e87fd21a64544043836b844a456a1b4c4b7088e1cd2151c53d0855067e17b836c810f0a9c0b7810b20d602840a182a3033e1dc4001929c80cb0194043918a86bf02ac07942d7831e019c992877c810f0194043917885930c1c1aa41fd804a0514245418d86021c8a0a5c48f070503b62b0861c810f019485a80ed034a021c0ff81ed27521d343d08753011a016c1b5816f028a063c3fa936e810f019485a8065208203b403280871fae0754401911a810f00e41b5816f01da01940c6814b010e075c02a80f7212a470408683b1237a493c8da4087831a052c000836b01da0194043810d051e05bc04b805b1e563cb48de82c903f207f4100931b02820b5c3d6931104161dec97992d9031e039c098853b244e4802164c1a500b607b4433878f263e4afc32982332385052e01c80ed00ca20ec0a581d7006a01548e083b7235d063603282c9051e0b241b580ed00ca06340fc80d126350b5e119840d23850b26076806508f220ea147c0f72129063604b805b02de06940f6931f257e1e7c97980a501ce1c6c23b836505ea46d41be88550762075c8e0414ba0e601960a58065228a42bc8ba9039031a43640a2808b221e08361018832831b45d4857903902223f2c0c6810720dd06360d280a1004a022402c818d03b2467c07f8115212646740bb820c817f1d6c05f420d8742107a0c6c1490142009404487ec80cb052c04380ed051e025c03290ad203206940ff81ed0f3e4ca41af90ad20320694164809702a200b41b44065831a136c8198025028a3c2478581d502de025c245804b05ae1ce439d873f00c24c94955875300ca019c0c7820d09f61bf43d1878920da03e484880a50fb2480c0974789814202fa26dc1a509b600943c444db83aa200c814418d831a3eec3fb818d20663eec26d802d021641b226dc0a5031a40cc0a28fbb02de025c085811720da136c8c246e987e2019a0c6c1a502de016404b86e9039e1f5c0c688150f5e07fc0a281ed0f424c7c9d48753257e1d340c787f5883601aa0c6c1a5039e025c0c690288faf1e2481446e9834a1ba43fa87d7102b3de47c4802d01f23e023ebc10b0fae00b43d747f58dd206943c48f790f5f040480746e9834a1ba43d780971ef206360ff8145031a07b23d7c10b034a025c0c183cb0f5e1f5c01690288faf060c1e5816f00b2025c80581ff03da219c3d0931f0ea6) (ReplayFast.packedGroup 6 0xa0444186d683631bbc15981b090d31aac137486390c621a2442c6bd1109218e431906102924072444c7bf0f6d21a6434909e910f18b43a3488585021b64441c1ad10f122063c98877241d091e0958247055921fe399845a90fb1b1c371487b8e621ca220fc41f0e4d21ce391845890d720e439e86910af921a682c81512029218e0a18145200d217e020807890ab284c4ff832113e103c6078844708da049c24b41b18c52079c3959333055506be0d781b10d5d049e1818126909f03541384847873646c2421d2210dad20ee15b82da891b1134246830f0d5d16062ac8580906b1af436a48338d6220b690782b726e120ae15b823d245d20a61b58614902b19bc3988874901f12cc3b38742900b00941f58066900713941e747fd8d6a48ba22bc03508ad1fe631d861a816f02dc09f47f78b161914323807c816702cc07947f5890e0e0a3f6c4b509760d423f5c50f00e605b23f4c5050aa91f9647882b917611f8e2ab857c8faf10dc24f845a8f5f155c95347a185424daa3c4c5050e1502b605681368ef31a6c38547718c6e1c2a3adc30b06fd1d3e386870a86b318fc343434f869e00641ac474d80820fd418283508e6b1aac2c547238f261d1a38fc70f0e151c76278853e86e718941b94667901220e42bd869508b1194e2f985848c330a7413845ad8682157622384708aa70d0423a454f8e26155226dc44708dd12661a3858a89171c4c38544798ac21842221c7790e8d11062b2802088771e4c43b86d8883f202c22d441d8e2a1c2a20cc0dd08e5100e2b2856300410d9e27e836687db1dd439543e9895a116418b8404860313cc18043cba6f60b6a1dcc0df04dd0ebe0878166875b4dc436a437380ba016c186436b90e221321b3c05900ae0d9615c818902b10d76410831990e21b62186c5590c2d0c0621c84ec85ff017420987ac85a70c0c1d3837c85a3167c3c587228597010403b42c587be0f8c182923a8553159c30842a5811a0fb40188022851f14240b6428d807201da13ec0b3026d09ee3248402842f1344102c5530e0e153a0f8c0b7026d07ae01e9234839702b40ae813683930c0c247837c81db18e407641bb8ade110a0d4c40b081247ca0d3c5ad0b5e1aba0c6c50d0e1504be187830d0d5d00ce28383fa800700cc001812f012a3eea097c003006604bc04c90d4825f0b44001c033012a000a032c2e90e15000e01980031f1e0a3404c90a280070194112818d025e000c0d481a71fad06a608591a5275e0a3a0c6c003025e06a47eb80bb031a0b2c0a080f7037506a608581a781f207220c6c2ff03963f5a097c003034a00cc097818d034e0d7408081a9013243920d4c1a5275e0a940f541a7800604bc1ae8003034a04bc088818d9fc21fac7c0412f834a081409782a703e21e7c97981a7031a06a40808372840b05041b581cb037603f47eb41bb834a06ec0e441cb81fe04440e4c1a51fc20b4c7c441bba0824c6c0fc81ed0f3e469413e909483533e040a18f96831b42140a19054825f41dc0a190e480670194112803322f200cc001812f031a0744881418da15a45f40bc8f37212206348198025037620140d441bb829206a20c6d17d215a05e479b9091031a06a607c906c831b05e479b9091101e050407f910321aa068401493cd02861cec836874f007e01d40fc81ba825f0194112812e8267097c135412f80663eec001917d22f242b4085906d02f204040889091022e43540d3918502864b7c414403380ca0894019412787520dfa025c40b0f5900ce02590bd006605cc0be90a3210203fc85a40338066012c0018127025e40640d281cb03da080c8534127a17a049c09781330e720632099c1a525964cec94d82c503e1049e85e8127214604bc79b9081034a04cc0c687390e7e4b2c99d875325364fe40f8418da79a429a099c05b0282429c42193cd03f21ce403a92cb0f5a0064984858f0812102c862871f218d049e85a8127025f07448534127a17a3cdc07f9080817f00941cd83f1009a020e9cd80668097012c0bc841d093206a2030c7430eca10c2025c0030066012c0e89123034a016c15381f10f3e1e8498f932925e64b643a992bf034e42240308083025e000405f804c818319ec38540bf906a433a041d11b219e050c07c906880c303fc88d404b8066000c0d2813301c601840bc8083208a00940258739267607b41019122810705e479e8f3b083a069402d80bf25c241dc050802700961ce439d92cb2676199c955929b261207c42ae86c10552049c060843b0d3206b41404061800600cc09981a500b607240e581f10dde0a9c1548f3b208a009402587390e761cfc96587ad264a4aac3a9929b26121b04030907701ea43940a2808300cd0186030818c8397016c3cf931f26524d1c95f804b00a24c240158025070e0d842c790490f7641320e4c065000600cc09981c9234a072405f81cb21ca081407c9076841b18ec30e4207a4ee0b62102c0a1004e050c3f641cb834a016c97090770142009c025873925961eb4333930905ea0d9c8e9822704f64784247841923b907260d2805b054e07c43cf931f26524d1c95f93cd00960144984802b070e0d842c791290f7644b20c6c0a10292199c0988067018215741b3844106320632099c1a50266425c15381f10f3e4ca49e69088826706a49598279014a448c9598279034a)) (q (ReplayFast.packedGroup 6 0x3e2e629850312113e260c4881a9f0308d410c4f7d8c4e3dee3128c5a9ef3073c16c4f718c4e189469b4f6f8c4e189449b4f6d8f2611827b5c55f0bca161a7b4c5c10dad379e3188c0a9b63379c24f8db09ecf1b2c2d84f6586160f727b1d1d50712473a4aac4a312a93d8621c8f2e9ebf1bac2ac86251ebb491c2be4f5b84661a0a7acc5e30b9628fa7abc6cb0b753d5609589269ea74814236846f060a032c0104f518ba2174c68144198a160d2420c4f4d896212a46d34f4b857e3c5a7a4c7c3055d3aee35d8eba9e8b12b41f486da9d1b0cf4746444d889a008279fd3a10db10c36312830c9e7b176452a4f3b862e3a3279cc6bd0dad0fa6287886f10120fa279bc6cb09213cbe375855b0d722184797402da44e0c02011c02d00450dae35c836b1ca13cd619e8e3e9e67128c18c4f2f90de1b5a796c73d10de1b6a665c4a70962332a795c4390602499c22c4f278cce21ba792c09b01d1211e4238fd89e4712b4230412382460482426c7c9109a185a790c32324bd3c7e19e858a9e3b12ac24f8cdc867f0cfc2024f1b83123c5e1e5920e9e2b0d2c2c54f138be60cf41df4ee584aa3b92788c62b0df93c3e3118e049e1b21bc36a41578312055a6b2c4a51ac9337e25584ad093e337a775c6230c4a25f276ac6230c4a3612761ce170c56380275dc4a70631195602b86549817170476a43d9812a0f62591cc0b16453ad6048818e81e312e407845818c4a1602242c6bb09093ac615a8eea805f00bc7584e658c4a3992374c08f0dd13aae38986869d53190434340bf811e02fa3f0c0990fc11f7601287dc9d1b143c7464e7d8e2a39f2728c6231ca11f5e27c87d691330164378805d1d76496475a805b1d5608a4754822d1d861a8c34d889888f318e423c4e378e1e38da785c0d11cb53c2601c80549133166c2dd889885a7121c1694f07898e1532782c8710dad0d7635d835d24011f8e2e281b70c661f8a173c2e703390dae1b586d89e07158431c85869e031ce4026435f813e009c3ed92b10099048e1af81228fcb1f9415882b512113bfe15882b512153bf64af82b5181124ce2798932984317442e38c208b030c942c04efb9df63bf4316862b1a853bf677d8dff0c62354a77dc6230c4e18946a24ef995a218bc6c94485894610dc24249338a0213fc4994ef78a0a11ba2f0c5d30bc13bd667f864f1a093bce2f08cf90bbe27d22f0c5e10bba2912778c325064627ba776c8bd118a0c9445f4eeb89ee4a12774c6af060e3b9e2b580209dcb1c543414eb98b4e0dfa05cc0b9027d39ce73981d51d713b8e3868ee185421b8276ec63b0ada0f5c3084edb8a121c4c7524ed9808201d276bc6310af53b5635c85571cd61b5a769c50f02d93b4628584729d9f13cc21c84589d9721bc27984391d953b3639786da9d97202422c4ec9889e1aba763d2f301cd3b168e491bf0c1e45ea712c17f1c493afe11e82b705bd3af628683509d7307448864eb78d5211ca759c3891fa53ac610480688e5b04540b6442f8e5a10ba757c1e724053ab639986da9d2702447494ea78d761b62078c6cf01e13a96321870a9d4750b42934597813a165a44ac4f311293a861c990dc9d3f21bc40484609d2705147494e9d8e661b52003c7e7261e492c988800701cd3a6e2ac86250af93a66354869d092d39be7378fb49d2f18042ff855f0b1516e62ab857a8b6b16e434e85b49d2b142c26d4e9380ae009498e80669d233a448508149203d3a460a88143202d3a3e1fb870a9d1b192403984049d1714349ea4e8985fa0f3a743ce871efa3db40a28f7a9d0f3a1c7b881491f153a1e0a881431edd3a1673d8fd49d0718fc2c24e818056013419587510e7538ee3198e3a9cff10dc9414e7d84aa0bca73dc393073646b214cc6c90532391273cc6470e1539de21b84589ceb090c16f4e73a1ee076c8a14e71839e07447e64e6f839e3f3a736c1d503a24422614c6470fe71cd413547df8abe16da1ecc73f0fce0e4c1ec417982ee05e493c47a585ee0e2c1b6479792ae129c4b6476f8fbe1fca342c3f50d030c141ed4655805e068c101871b0f3e07b2189c17f26dd091618986ae847f1a043828684847305dc052814310b9071e02e860f034a08e495081c70f1e1e5c11f876f0ca908e611c81ed0f4a4c7c3b792bf048a195211cc23b047230a432a48238f1a208a735c86f107215ea72cc6311cb1399e22483529ccb0c8c731c5590af5397e28485509cb70a549404e598642175c2bd4e578646199a72ac70902d2059c01f80789c7f157c71f4e5384c603341374e518c9e156c3094e4f8c9201cc10d4e4d86660d140104e4b8c660adc0db823704253926020807c9c8f44e48a8860f22b1391638886e09c870c5c2384e418d6212c427e831890a7141c38b88529c7f17a42c24e3d8d82156c9124e2f9c5e161a71dc1b70b0507f60b781fc9c731b143704e37897a21f271ac19b05e538ce0cd82ee9c631a5413880bb08bd38be355826a8e4b1c94716c79308b138a627f83189c4f18fc3854e2387924802710c55f0b0d387e3d1812b0559373e82f9057028a4012672c505096a136a614c76126dd0c6618c87269817080c0fd9036964740940ff910a94ff1ac453f4b218ab215f253fd3711313177c36b4981879213a244ac43908b5216e42d8728911b1ca43c0857a87db079c1f686149117) (q (ReplayFast.packedGroup 6 0x1c4c957c509255d4b4e0cb8216858b0b1492052d1987e12a463352cf864648228dec43909e646f2965c6cb0b654b0e059811aa26f156472c51338d7a2ea230bc1e5078e185a88dd1052266183c89b50ffa1fe447c307911aa5830c0c1c052bd8bae17642e889f8a577065c10252b7a2161b5263cc439086e31e2959c4d10a9d4ac625d854ea55f065c2aa415f887213cc284812509d60c0428983c7040a057c1fe52ab836e296a8ded1bd0e55481e903821288bb02ec22e45d38646174c82252a98642176c71d52a7887210fc6b452a58a1a11ba411c82324294a8e65182b715f94a863148afca53f129c6b04ebb8d623aea94ec71504a60bca94dc4f51a754a5e36586af1dcf15a477352958c820cec1fd5293894636b280fc6bd203d4a3e2ec8a3c866b0cd4239501f8ab2189480f528d894e12b45655285862e11d2910c625244149e62ec8a28a4ef17644ef5267896e136a80fc5d9203d498e2ec89aa9edb0de41dd4581864a3db42c052358c6648d2397c5d1047a1cba8a1d143106d2c860db8b210db5495604d8669252948fe2e085d9146948f6319862515a1488636a8b21a4422c8291bc05f1c951e661928323197d078e420879903c521464288836a03b40746bf52358d6620aa918c0db00de3b4a914c4f909e235ca913c3231a39484e1219212a44b130437252138baa19ba848d0910c4618a43128af88c2b156430a52098dd6491c73152078f3a21023e9c7d305b1375e37686eb1bad47e62ad86c10c9e167e0e0859ea3c303e407f8166a3bf0cec85e51dd9046184a7dac01f089d350e7da8d4293c32a5c0db89e0a3b704bc1c24f5f8d663d7a8e9c32520891f4e39887d2a39f090c54751cd81a209ba8e4c29d26d5470e31f8586a38308ec33751bf9012116c05d826ea37b207427551af98a20adc55b5143903a450a8d6c0db04dd3136213842318994686020816aa33f39342c2519d85361b928c8d1431921462e1a28588875f04541d748578ee6215a8c3c4ff1a79461638282f2a2fb1bac70d517b863e497a8bcc55f22d9429e09290a68ca718fc3294f6784623d9a8bac37907851c6e0d1871b0f3e4e428b7c55f0b1145b61bc8f66a2d71aec7994d6d8c7e1632695cd2b1ad9456e31f8f6aa28b451431a862715a1451668b862915711f5621c87d49abf0f246af51438872485289ec017003e0d426b6cd6d1a1f13ec2788d0e9adb344427a8d6ca25332e427d8ccea1571bac8555123a246189c3148abca24734ec31a8aee905320a436b4ef99df2188c3148ad2a21f1af435c8b6aa21b35fc2588cd69e572e442558b4c9d5b3ab422e4cdf99be31aa791c23705b1337e2588c3e99b32d9c2578b449997336466f8ccb221936ae27c8f229abf13cc7954cd99abe33646d54d5f9abe35f42548cce99b3128c2578cd89b5733bc2508daaa21b35a42528cd4a2171af435c8b9ea2131ac418c510381be143487cc47321ef1ab413750ef88e64396354858aa1bf1af435d8b30a1b31bb43758c8ca1ab13ec2788b54a1a71aec35e8b76a19f0d1c84a50c7a18e189c864c6291591431e58586351aad354e6a986290c462c3a583cb070c4e18a43118ac495cb431c6eb862915c9431e311862f15c535be6b786290c462c32584cb090c4e18a45634b09961218d46aa50c58c52188c53850bd8a1a034c2668474a16b18fc3a74f358c8a3cd2857cb8309ea2d5a856c12509d942ae3768ddaa14f060c0b350a389aa48fa84fc73d0f9e0b7a6b7ce170c5e2c226a9ce190c5e2c2a680c4f909e235ba583cd011aa618d4583509789fa13ec49c5095860a0f82680c62d0c5e2b0a67acd010ba2177467a4d019bfe175c6805091a12218bc3158af6a1271af45d250919bfe18cc583508d89f613c4697508989fa13c44b2415789fa055a842c633181542064bd8633119141fe21f84e8a0fb14545c0456b8d9a15ac3575077921a13c448743ad8d620eb2839c317108541be2ec88b2a0db488436a506b8c7e157c2f28584a0d31b2c35750658c4a18a446250178c4a405a830c4cd08dd416682c84fb09fa24da82fd05f18b2140c487505f89f613f4483505d8a0622a282ccd370a0625b282bd0571a82140c4bb505789f613f449f5055846e48ba7e7c63f1f9d41466b984f51a39413e31386251a253b963218ee4a09b413427884f7128941366b684fd12851cbe39786d6908718944218e629ffb08d47fe50498c661cf2822ce631c5b38b441f5041886e367a819c501206540e62b2858a8aeb15d4912503789e613e46e2503389e613e44b0502989e613fc69a5021864a199a80fc1b7244534ae27984ff09f234aa80ec4f309f2372280cc4ad1715405e3148a9a8a9b141c2a65015846a193411f4f6d9eda20fa803c3630b9612a4803500f89f2237a803d0070db1402e3b9886ca00f21d43c5859ca00b155c35c935a888316342c3834b08810f3626283cc90e71ad4439415b80be056a7fec18305bd39962eb8e649ff317b433e4fe98d821acc2e093749ed31ae47b44245862209127e7c70d0be219f27e5c4a3095a368a7dac6251f693eee03183f29a87350c31986311585350e57b86351a853ed63148627157d3ec621a845e9f47018c3a3879107e53e5e2c585870be60d427c7cf8f1f2e24bc27d89449f2f13f42818d109f1f13fc27c85011269346e4a785031a35) (ReplayFast.packedGroup 6 0x14fe0c484fd0a7d35569758e170c5a3552975c6230c4e3562127c24f043d490630d82290b7544a62b183390b093cae21c845e968b44a427c84ff197d06465a28f2a8183064492080c0a5d3189c75dc4fb1d750f861f08010a5cf15942c352d7a69e32da968d14b03a23f421eec56507b94a1e0e89152a48318fc8775135a26a3ffc0e89170a1df094410f40c1a1de030424e92d5221a03028bbc65d0cee1a0a107c1e7041d20b696884a3095e3102125c0550235030631f80c10e260644125923b24820cdc922922c849745dc060824b07be18fc24586a30b0e1c4c986882d0d05497e1b18dc2a2ef030431f86f1091507ee0fd82d8818343bc06051058dda1bbc60a50ef8c7e092c06f90ef20770d34982503586721124239502b8c6a18a45f24ecb8cb6186a416c67b044a004438545998c6a18a462f40c1818237dc125819125ce18fc202833706964c621eec63f0b310306060863f06df4d142c340c187ba092c0c8863f08021fbc2de86db0bca03041258191239a097c98a933b06de060c068816c86df0dbc97443dd8fde17943ad85bd0db621bc40487bf0182092c0c8863f239a0964355826104c6097c2c58bcb0696010c98a83dd02d6049441692e88183030476585e50cb608fa765c5610c7e161c3f7824b0c7e1bc438585610b7a19cc36d861b10de07942b0858b062e3b2c785928687bb0c1418b8351008646b4138816b02da1ab412c86a1024a14b408a849125d24bb41ee4209841245dc81d820322210f765fe8c1f09f2497a104c3dd03f6082481a43dda05607fc882436f90f21ea49c78a3d08462832060c24b032218fc060822507ba0044385867b25d610041b792d6a5d703440b552d78b0e163435591ad06a10f7631f92d707ba0f8c2b183370b090f769a083dca5af18fc33d870b248a0f7c19b8404a4bb16d4965860aa453178c2e58a4e8cef0884113861a8183092c2b086f10c7e0302125c50d0a12443412585090a1e4baa125c6770a1e143427787070c7e490c2de85e51e16092a8e4c5e314613dae15b8f6185622a32751c0b704dd1ba601886e897970c1401047ef853a4be23c1c783179612bc5f84783895a48a2125c6b104951d361f0856325ad19de287863f0ac24bc4340858a8b33005c00f8f9689c7095410f41918cee1c540c8863f0a1a037c9b4870a86331a9c8e441918cee06440b2861885c307044fe424ba18e42ac88586d510de20243f78f6105660c620c8c63f1ed61c541678f090cca050438586a302a6139c2c5874d00220b84171854509c64cbc92e816709be03e40b785990a6606443c187b31d4607e41254ea384563a8a2ccc69b0d4a043c2cc8ccb0f76125a92ec74d00221bc409f935d24ba01cc0fb8ea28fdf2ff460a8bd70fde2faa95bd245002133662b092b6968b33642588b449e470adc79150f19fb246340ea91528fb343c47ff91a321361f648b85327a64e2c429a7cc3b057e2eaa9a5c6b11e594d262b0858aa68f158c2c54f918a1e0f5c1fd4ea19d423e4233bc677268b1aac8e646778c7e19dc2c55041a54e41046b84b45967e2d142568b4ca68718d450653418ac6161a99fc9fb1476108c50546778c7e3dac33b533d85660adc5e142678d9a099c357533b83f2335c8d78d0519fe27f46788d0b09f21bac31486b90b9a0eb299cc2bf18694cde67f85cd13f9343e1819316905b0adc4169337055920b635881f9218e30d45948c1f0dd6343c4165337857e079c5d2533584c24732971c9c113b20afc4f64e6da5c63e7473690f4a45312c45e3501da4524072993ce1b03ce30ea991c39107463f527b0ca8d16222c2c56b8ae9160a29d412d86b11ec14c862c386ab0ac61594137931d81920082554caab095a2aa233bc6770082217c19b9319a39a4c5e130826300414c565468af516222a9486386ef0562343c989c6b122160c62133c26504cd4c3633990cf0e154bf655a8af309562b52797c6b11e5d4bc632e8478a5c74bf497852b7a5c6186a133c2670041433e11980108cef19dc95b90cf0e9903060608586a617173452a52b78c7e4adc983c25104314ade02092b7260b0ce40699300a607189c62c53019ca609bc1308020a5ff35041e48dc8a56f19dc02080730c7e0d442b18587045616f4008848b00e6079478592e9221a4adc6f88d7f1bda350460f8df70dd6189c27f86b905620eb295bd2ff256e4b9a97fc86f0f7e4bfc2118beb24062d8297fcbd724062d3a687c4f91a1d19de02080730cee1a1423c52fd83b6073c7d552fb857e0ac478b4ebd81be09c233bc63f045a086433a86770b0e1a8c2b18ebd0e154bde2f98586a31f3f6c8c781d522ad122e284848aa5eb04fc0b5510da5ee4bd488652f981a209c2795cf2b16e1337e66f8c4f18ea12ac64c4cdf99be12bc2568c44a5ef342c6ce84ab1bed4bd625784ad19e14a1e3df8809250e3b3c5b9920317f94a1e5c4920318293b2e65b8cab18a231dc6488ecb250d4ba69748c9aa5e345047368fc2a5df2dcc5fe920318ed4bb615882aea4bf2f5c604925f17f94bae9738df68e3f142438f472d8a1a1cb423752e1a5c245040ec8fc284f7143c13d52e998a2108c63252e38c7a4b8a973cd5d0846342a972c62d07594b8e1138218a5c3075c0f08faa9c531ac42518e28a5b718b453f52d980e6087296bc3050b1541468149050a5ab)))) (q (q (ReplayFast.packedGroup 6 0x128ca0ac437064a13fc22c5413856e4122947d28f1bd15046070826ea77f4efc28084fd1af9503e38283faa37b1bb435a91bc8ebb0fd484a47498e0e05b2025c099009514960208bca837b18ec15441a18a721492027c4a7095a319a005c1d1034200a402781bd0eba1d02003c40902e20e3c23f800700161d22003c38f02e211fc00354078606501aa06c63d043d502e048804c800f001c1b653e98eca10aa0cfc389033d3c9604993e887a30be41e844138cd23c920e3c413038d013e04a804ea8130eac01e4f4f9e9e126aa03c3a91d7139563208e54a80b0e241c98feaa803050c85b53ff8c6618c456453fd992612b463653fb895a2baa805c4ad14c9373e7b4900b25c1292e5258dce973f32ac61782bf173d4fe65cc8ca3057e309a9fbcaa527eb29d415f8a8ca6d3483c5cc52e18aae4da295fcc77193612b465b518f96222bd42568ad6a23b26ac2e68b04a13f143c1fd4fa98d8a3e6e32d92be8e931d2400381d9801e0db20e9c1d3223a455c0e88fda83a73e6c0ec81d31f393e6e87a81df1f553e66970918e9cdf39bc7d4909f1f3239bc7d4909f1f354fbe5b98bfd057e31da9f6cc0917020afc6424fa99cde07740ef81d31f513e660eb8f9891db314415c82b111d94fae3778bd6a5171b2494553e5856e0ae445d403d807a01529f1c4d3098a14aa9f0c1891d6141a62239068a7bf14240cb92b2a7bb1ac49174e298d7638a29edc4370946116a932d20f24ca480a3c4c7130f11153e263854ea7b314142638552a7af12e406c8e94a3bb0f2431391dd09d14f563208ff88e471f5c35a8722a7a7192491650f38d421aac2d8482b8c5e20aa14bc25f052e09aa84fc1d903c2077c879500989fa0ad43778189213d3a467489008a7a305140c744418c8a11029e7c6450b093ade321874e868f142c1a38eb701194f2e37586270a061cf29e4c5d70d764f029e3d3c711ee13e447853c789fa14045f853c598d613f448453c1a0da12629cdc5d727354efe4a784f912e94ef627e84f9128d2fbe5f784f709e623c25f7c8f50a022fba94dc96b09fa372283bd07709fa13dc6434dc5a11a4a6c6e253bb80ee0872844d08912e213dc6e253b98dd6188c88453b7857613f439e4659864a1262222c65926c9004e2228012a65f025499752098c4a48221e5c6bd07954ed6784811a9eaf4b2c7ab83790c01167e360859ea76708c433fc2230cfd20a62ad864f0b8e20a29d8c2b1057e480c16c8f8183ca3e029d7c2bf275b1bbc158922e8c2b08d430a53ab890e182a188c31107c5083e159820ea753199c78653a7845e16ea0a7c017029d01f601f807ca74b1bbc1d6535b84c209aa8cac6471c4145263238586a2270e6c8ca50fd8a160d1c2364fa783824d6a737d0fd1cde3e9a87ed0fd03aa074488950fda1fa076c8a4527d8812103489849798ba225e2367c4470d9e49f23b7c4c908e90cae17c83d10ede0caa01cc03900f14e8e95b83050021214627984390ab20c9476b83c910a14e6e73284af20d94986021846c9d9739dc21b9260930310fc4c049898d7a26226fcc5671d95292e9cd8a4b1bf14e86322858ca73f1434239539d8cb60aa29cdc1511bf142760b980992829418e36081c12689416e2858474a0370c8476b50138d6a140439e5009a012418c0a2905a9bf3406c0a190129497052484e45bf947e4e6c5228a570b7e293251fcdf91496290c2e38a3e949717042e88a4a9bf317342ec85df1bf14e6e9cd8e050b9237ea9cdc5c50baa38429ccc5db1c094e5e0f08050a72b176445753918da618029c4c13b09bd4e1e012804ca70b18bc3158aaca7071af435d8b40a6ff00549bf538184b60ab2808c05b00b240429bfc01d06a54df63878554904b0264412537b91be22a40e0896ea6ef157c2f385869b0337846c084ad1bf50e16185838485470e3c15153638c724d8a9b6c70504314da62e085a0a6cf190c10c52c981b209c238ec5150e3948963998ea6897b1c3c25e4f078d8e48922b4d3170ad20082413c5050e263c1a2b4c0c504d914862b4837b0b6d0a0e06c84cd08e105f613f828302fa039a098c52102624b2441352bf8ace16ca149c29325013cb615a873c940f0a4c09946158f1a18523e1c6b10a060ae479643cf8f8613aa17ec62d140d03963118627141101ae17e840f00ba05dca0a92bf01ca4c7c99283cf272204ac03541ab835607323d2c40908fe1e929b2c40f05fa0db275ac53702ea3ad29b1c5610c354d7e27d873ca6bb04ac30f50618a1a034c830535b84b609fa9acc43709054d56998804ca6a70d043295247a48e3b5a9a8c2590e414d3e280887f886e21fc36a534584b60afc13f46158c2a079410c53418c861c5412a867ea67718fc71fc3411c7d055e15c815687b310241ec44bd8d8e12f2765c6371d9509ee039827a8c2b189430a52958a164a52826d0332099398e3248f1489331894731408d8c8a1262017c08d005d484632392e69c7b1b2490843ff8dd638f20bcc16f02f10ff61ff870907f94cbe1cd93bc8fe30f641c9924b0fb6003c00087f08eb301643ac50498d6641223d0d3170f414c661bc84c3078521ae359886aa4df0494937531589ea1c9a986c56906f912f625e86dea60b090c917517b89fe45ea978c0d925d50d460218350a5db03cc131826ca5d7132477b43cb87961b5a972c5c725c9) (q (ReplayFast.packedGroup 6 0x1b5aa4ec5e91c41526e6c986271a3141be837897ea9330afc1e55497844a3d6aa4ac951095e24b2a49c62d0c563522a48c62717cd523e0f28df8a91b0dfc74c548b8cc20aa28cfd211233d0f3e280812b08720f3c9c05485a90a246a7c4c4fd1f11373e35c8dcea913387452d8243196d0abe3df82aea90f0afc9c05485857e23a29e2d3c50a0213e4487548397b212b45ef54819a2e188c68c547f9aea18946bc547d8f7e4e02a3dce190c4a381aa3cc62b0c46380aa3bcca10c4a32b2a07c18907954c263508496850b0a1416652b5a7020aac9f992b5261102d605a80f2a7a31af45c043098a160c2206bc6c31755031e06380d700414e5e0b793d0a04318c481042938a1a0a4a0e2c6cb038920fe015883e800f026400340eb82e203aa107c629041d260627a8980a5c31ae4970538781264e5a1b2c4fd06c93a262078e888fbf13343ef419f8812067a070c0e121ed4bde31f92f69f5317ac7d443358a160cd2019c64100654d9e04493868d9f09549b345ad89721b3a290c6cb0a4112de25b85ac89c7190c27152738c8249ca9cec16308c9021e31c8086a5cb18dc9ce501180ae404292ac6b925c945ae35a916a8e4b1ad439250ef8c8643ba2e9c6250ba5474e31291d2a2ef103492a4f978c7e3e5a822c6252089401e35d90069d2705c4749472d81a61cb22c0c4ff0b013d4e2868f528ad718dc8bb42758a0e09d2132c2650ad549ce38692729eb3175c7ac54058c1610029e8c08b27a14fce0bb93f2a3d3141ca0785549fe73fcc1c794049fe73fcc1cb83a11fcd3fce7f991e888cf1a7435586a308cd51d6283864528e70cf41fd454d8e26153214fc711053d4ea627d8325095a4ea2a38c0d909b539663588727075a1f143458e588aa713342a94f279e4e1b6aa37d34d055d0636321818ca4ff133c93f546d8bb61b0c1b1855703821682a35c72b26664e02a34c6c11f4d20c64188ea69cd70eb436a86911cd51f7e06b834308e116c62af87df046216c2a33c25910c1519635a841ea8c71c5c2848554a8c30cc4236545f899249aa40ac8150dad408627f9020a8bb155c2cf424784b6091a982c2b92609516e15c8726a8b31c4c2838550a8af0c5c83551678b9e07048b350a38bde428aa2acddd0256263aa29c6cb092d48763128633153d084e15d80630a06487410954518d661ad4668544f8ac20304a26c33d0ca54d3602d934ca3f317248fc544b8be2470a14fc29f289309ac35086e290470f244118612a88f04ac9c042bd857a4e029a4c63926915116377825b10c1510e14d9415898a21f2998c4a71d4d4bfe24f9414a2c3342c67884a719c1077e0e881df22c14b3e12f86aea55b1c543b847f188121fc28eec171031d1a662ab86bf0d31472631292cea0f70cf49d04ff99ff222e415888b69ff30adc15988ea9de30aec15c8a98940b0aec15a8a8a90ab3bc442a8a049e5b006c00f913d08820d5242ac8551de20c7c4fa4ef19de22152758c6ef1e5938fe2f98f029b5b0afc628483f873a200e75a93312815115e41292ad08ad1e4620888028b971c9c348857a889b02c422645918c62189c70144cb8806506a221c2b508863ac2232c03f00ed0a4e149850b08ca133c6ae44658526119426784cd1a15119e097838088cb0a4c2828423099e37da149c2930a16355c2828df1099a108c682429389960a4c282850b25fe42ac2c8870908ce119469a849d099a12e4664852b1a521aec28a843f0b961b54437886d10ee1f34408879b0c3e120c38e8143071241ea2e5c5d70b9635222c8c4ef093a189c1e484cd097233ac6d086bb0b2247241d64591856a30521aec25904dd0a4e282850b09960a4c2c88627215613bc24e835d19e212dc6d686bb2212141415a8c1e86bb132c149849d099a33ac25c835d19c11dd64fe85d919f516462668cc8852742ac233850b0b220a4c31294211a910a4e285846709de1274a108d490bae0a4c1d682b517d50a4e24e86bd16c24d2c15c829318c9172e2de85cb0b0a157c6a84591a156119c24e84230c4e141427787070e1210946fa94211bd215642eb8321203620dc41f87750f22184c1f9864d00c61a0c57a82550f86326a265c50b0a0a25dc49f898d1c7e25fc2ac94430a0a132c4c8850b127e25ac1e4897709de1c1c38484b712be10fc28a91dd084e19342c8898f1ff2261a71fc50509962644285893f12d60f244bb84ef0e12511449684b71c7e257c4c3843f0a2a156c2c891dca88b1414285893f084625da265c50b127e14144bb84cb2887108c49654218e12508439ac73504dd51063898770a87f4c5c95b86ae838b130c0e246858c3a1a1410e5201803e07dc1168edc8b23129c35d843f2402145441088710f8e1b542c88482a40f12b41d64e558c8639522bed2070af950f637782b52211485e3208713242d1dc63788770a8771c5432182550d0d50e636185d9094621faa1bd31704dd50d64348588a8670c9476b4ed186923b42a18c6912445462e2af85e9231550be35e8b89285b0a54099542b86f21f7a3e9c7d30cdd50a618283e291eb0ae415888f4a84f140449154258e0a0bb27f9d40507363fcaa11c44721f9136e25c84daa8430ce41a6846b88d64c02064c263019209ba7d1c2bb0c6a3e8aa0fc33b20b550761a084710d52194aa0dc6470b15426e8b88279213550662f69340a82f) (ReplayFast.packedGroup 6 0x2d1c6718aad04b6393a123d45127d6335467c8d07169a2f54674892b284e18ac1234027804e12741afc0d1223e4432013cbad059a1784300802708ee478c8d581150206045c08790e721323f9483c809106bd09f636b86bd169d064e438886f28a24fac660873d29e2333498a8cb8804f2eb416686010bc2009c476819312422ad4a888d0b235612744768bad059a20b49e895070dae188443788790f7e1ea416d82d9169e05440858fe5224e4ec40ed89c482a3060c83c81510286411c8608f0904fa046a0c9c6010bc2009c4768bad059a3d1ca28892d23c6544468584d72a1e3ff429994e719822acc43c850724721ea42a1854b23ca439c0ba8099081610ac400875303260b643358d08804f2eb4166802723c6332c068911e804f03440134ab592425444a288ab32a0e2ad2559cab3270a33da490c921123d2ad69f58cd51a0e313c55a94271055544628084f71999543e9f5873d10de3ff46854badaa1a2eb4595511f8a12065c14781671e1236b694c811a804f050416684d70a6614240cb828f02ce3c2494c8b4f175a3f9483c909921ce02440138171223d2eb6a868dad175954365eb82bf169d15d62ba82a889db079c27641af835e07da7a4c6b31119078e0f187e2909b079c42644ed879210fc0958f4909d9542e27e93749063129c4184cf38b9a33caa84c6332211541e9f5938326e95416384821eaa0704ac90a4cbd89ee140c65e491d89ea2472a80c0d91cb553fe06c9280998b235427b8b429983539c6628cc0a9fb1434237844b25e9423e7b98fb704063e72806d00d210e080c8474cfd8a1a11bc23a844b089204fc67e83529ffb4e0c36a4dab8fd63ff46d554fb99f2311c1e58b46a9f31434a2f80d329ef065c05c8166924324ac2518920a9eb1aec9ba457d80c615f275fc1891d7d20c628a8830998b18c43158cc4a9e74f9448282bb151d2ace319862b156553c627984ff19791c963138e288aeb182c2dd45738d7610dc12d94f10aea15cc2bc8724a9e31aec21b83ad0daa21bc40494450aee39da439c8730d1a442276bc0d10fd538b627f832527521a2c3468e2d1dad53be8108f0ca6fb134c0cb937ca15b01cc13d816b078e42b21f1c40100ea00641f152418ace4902a13c4f3284d2ab69f58ce3188e2ab45a384f3057e20aa107c20f1d354b66a2285771d9d19be32492d88c2b1cc431586150cdd4ad6158825b057e1af49a2916b256a0a02a76c6bd26e9393e158886f10f21efc3d482ad05560b6409581e5046a393c49354eb8fc606dc11b820f841e21021ffc25b07fd53a62ec85c113ed411621b90449f6b006c7da54a9a66652a2a73c62d0c6233daa72ce492691538e06c84728fa7090c3e9421183ca0842a70c64124754c7606d931ca9bf09446d554dd8e2619f2a6dc6471c5d38ce14e87171c650e36322838ca38f46dc8a9859b238d53663189314a9af1c1c17953098d5a4c22a6ac6a1103d534e21b9444a9a318f430d54cfa99e09ba2dcc5c50b71533e3568ef6902b04949aa44dd8b8e2052009c4dd002507ee15b82bf03f6480aa66c63d0e15205635c86230c9e205298ac6ed262943de87b92eaa9971334935d26b0d5a0ee26d5c0730c92087a440c4ad110236aa9d4c6312751489625192251f6714047d945758aea21ca923c6310aae491a9aac2b1290d468615f82daa23f4d540c75119a232166c88f432b86560c027d9c4a31ced37ee0ed8fb28a9f14142a74cfd808646822e7c2b3056a23322e1c5c30b9e37ec2ed8cfc8b9f173c2e28cf88b8727ec52285c3149943ce35586a10b6e08c487954b78c2208b430e5399a7322f142138bd2a733108c2148be6a5cf036430c52bd94ba0aec468528d8aae176ca5b527f8d9249fa42bd1f910ae19ba7d3c50d08e90fbe32783ee9ea34b9c0e64883857e3e9c441949e9c2f4a3456c84a31599380601d805499eb33d47008f511c2d3bce26b8a5799964712107c79d041d17862f092bd1de633dc2f18a428bc31784683939914ad17862f08ef30baa27eaa64c2371969531e2518db4a98b1dcc2d054c3846e090c58654c18d661ad46c353d18d764f42634c43f18d1107e15a841ea97f065c2848166a97b12b450c54bb925e24f4498893322d552e625184ad143d47d6204840d080e47d24f5ca57135208f44f554b78f021e1c3c5857f074a07442d054b587ee0b2a414c6b91051417627d905ca9671bbc61d4dc19ace37cc6e0849f1b3107b60d281eca96305bc0bb9082a90b17d478353758d624dd28f8c47d27e547b6a428902823b08cc08e46138a2a33821f7c3ef07ce184a8c0d1f12302183c8f654af895e12b45554acb895212bc5654d1b9a36140427f893ca95b0aec53d4413881a104a926d24d27e5016e02d93109d1326d44df84ad13610ece74483b326c952ae32385f30b1a4844726457d856e18cc11b81b70af93b6635086ab0b6510062008ed907f52beea558d470c6a2beaa55c6330c622b1a411c43f0256208aa54c62d0e5506ce0fa81b2a1fb43f4354808ca94f1334a0f522b8a6a48aaa52c12b290d528e359862b1d61081e15f820720c54f56a4388899112418a904c6b32411107e21c812b0dde46f420f853708854a2615f9289290d16b632d93d4810f0cf404344db888e136c25c85ad018e0c0c23654a1895a225272cc5d70c623962a4fc6b90b9a))) (q (ReplayFast.packedGroup 6 0xaec15c8996aa4f096c276500f8a02403a3bad15b0ee9549615a82b31135548e25484af1ac13aa63898ea8aa43328c7018afd184e547e0f39264aa3b1c5412982ecaa370dec98b55198212043c17755178dde1bac54354b9866e4f3aa4dc2292971285650a85cd1b195206a40862d2935544615b82b1132a177c54454e9a9d2177c2e68ca681cb54442e685c701ca2942a88d5111c16189c6a6551589463692a89d1db077d5446311862d1a9546ae8d58d3909fe35da8c3c6eb1c1d38867108d7b09f63462710c4f9230d0eee92c83ba942b28542e38a18944315442e38a15094628822a8ca1909462892169ce210e121c148b7855505a61542a87c9ff0a062292a83c4ff1145498e4f489db13ba498c4ef50c18c8e087a580c5cd160128d6a8394bd0b8e430451a54bda97a28e2a83c5df0b9a37ac2568d8ca9f716f42c4943529e3158c94f4e138b9a384aa74ca590b8e279aa73c6eb14a952e61118218a91b52342ef85cd1b1a13e46f5548da91a171c51a84f91429523651c84f91431521e1598996a687359c2ef8e4fa972393a2d8d34313550b4e16985b0a73f22cc2e68986a2eb12ec8ba5337802a4cda864c6eb0e7a4f2c86440cb81964e7aa31cc530c6a2a4aa28c4ad09463482a23c3412179509e6f685cd1479508e3778bfca7a736442e68a1ca70b2fb42538bf0a70335fc2538d6a809f013c63d84a318d54d7e89184ad228925564aa8944a66f16f42c68587069a100a986c0ab04dd4b6628a8deca58f16f4a1d529f8aca031a93cc4b9284549be2b1948ca45348a499b52638dd638a2930c2b70572231291cce4900720f128d5c4f909f634528b0ca9d05662eea6b1c4a7095a358a6c0c63126bd1a1e2de864304a21a1a509c4ad14263602873c5c10bb248fc860c4ad14293fe664e85cd13c933367fc8ccd215b0ad415d8a769a27140c6894a138b9a284a84ccb05056630ba679ccf3146541e67ac8a470b9a37f27acc5c11bc317645274cf38b9a37824facf5929d23d6467989f49f3737e41148f9aa08f13e427f8a02939f13d44a149cd857223ca418c9cd139620c44e74ffd86860f1401d84749fd30ae49e54f5582160f0a7a3c3171ced3c6e50e85d91b113c5e94f8d749c9f283c2538a109c6b498c57e4cfd856e2a0267cc9ed0bb2328a67bc6bb19cf49e46d94ce38a16112490280c7069211d266ac03d023516ce2da930d0b65334666d84a319a1333615c8ff88eeb1dd42f185d7148d33069e59315128532f638986410cf9313e930846e988f1c4c2de8bd38c82490a5e6c4f11061248e4918b478bb2174452c41938dde064a55ac6eb22d5084e31a8212956702ec72d4aad8dd6380a491ce070bbe291a48fd3bd0a0225b248ecd850bbe284a3dcc2b9202515de65e891d124509f618b91028333342c013cb4f004e06640a88bd725ce24b467d86bd0d62335c280827d221a1b64a1e886f101233ac2a1c43925b10fe62bb944484fb066c14e929c833305440138bad04fa2d3c4768bd719f624b4628819919e206242a1419998a224b435e93eb07f212742a1818302d23324318850303324dd22a1c54325110fe6628892d0d7a483c78b886f030613243df8169270233240a38631287905a6389816884fb2d3c35e83f902a223b4358802727d62f5c67d8cd7125a3144251850119c2150ca4387c10f4621c43dc86fd04fa3da49a286250b7a33fc0df8d050d963e6a2a1c12b19d50fe60a888ed175a009c5a783f9125a314478d8cf087f32d3c5d687130d7a23b435893eb17ae33ec66b892d18a2140478b943d0ae6060c3188ce1199212fc0b4c5070aa905460a892e702d106662ec89fc82d3009c0a88169169e1af49f58bd719f6335c8868cf109f21b644378193156e095438a89fd0bb238b466493d300e64b1a0c9c2b3209105a6a7c8151004e2d3c35e8bd719f6335c12d81990a121c5435893eb0ee227f468285d90ab21b544378861087233aa0a8cbad169e05445eb8c5129f205a4936916082d30ac4286920f1e9621bc0c187bf24de4e020a8cb4f175a009c35e93eb17ae33ec66b8c51056205448868cf1241e3d2c27c886f030644243df90490c624e0455b8cc9024a01cc287816882a3142438982b10d624fac3b88d050c4a0544a768fe90dfa17640d687a3256905462798cea804f342c2f0802725ce2d3c1fc8bd70a862eb40c9849d02a2247c437827c82a32eb41668027124e53ec06c860102a1064e5d68b4f0d7a0fe45eb85430daa21bc3df93810326247e3df93811a1224b462894a3028e0f2a1fcc5e1004e4b9c5a780270a862f5c06f850d175a247c24e846f1f4e33f4a7e86a507f2447c494c7192459247e35e850d0daa21bc3df9381024a059c0c18f4b18a12356114925c8a9733f403994fc8a87009c5eb82b125ce314215ec7171c69066624e8198804f342c2f088d50a96009c2a18bd70cd651449f58cfb169e3424675910d125a18ac095872b26660af47194543969e1af4a28854319f523562a58bd7056a24b22a5c7ef004d150e9f58d0919ae33ac36a862b09e64dc20ccc19928c5091e28790ac804f178401341939eaa338a013c027175a23b4123866b11da2eb4a2893eb04fa21bc0c987bf0e7a150c315854b17a6339ca2389288cd7509ca88891e8a972d2c58a88d5198a528a2a1cbad28a2334467b8c47179a) (q (ReplayFast.packedGroup 6 0x1af45be4f678b9a2e6a4accc7f057225627aac5d914712a6e1bc855f1ece2a6a1e2cd190a062532065c5dd078a3d540654c47868235b21e2c5dd188e16f482e90f306ee0f1498b505d81b209ba1e2c343099a014c1e2500f899a11bc2669461018d311e2ee80cb1e3641e462380cb0bba16f48e690f321de0ddc03693169ffb303428a8c009ff3156ca694b7789462dda7e5d381095a4a4a7aacf1b20f133e63188d16988f032c2ee8f1b0196190c2de8f6101964b1c8378cf90572311a78dd4ab0ca63c5e062826e9c6b43cc1378f5504d52a168b082b705622a126b1d18715824422689c4ad17e533ce64984f918d9218e4318d1296f7358ca8a8d7686b33f2c78b41b18d722dea065c5bd19e618fc7b085dd06b233cc0658f1b218e34ac85581b1285a38d498990990b9a26ac15989d8819718fc9a98341266e1aa406584029ec31c4c92146538d5609841318e4d0ca53c6e67983590c7e06c42ee85bd0a1e0cf4a2694730d460eee355869d26d60eec26181172a2523ee06f926686b316f447d871319e60d6431f822729b9344e689894691f73d842ee8cf311f6127478d49e79ff217042ec89e691f716f431f935322524a7ca0e48c791f6231c15a8a8491f70aec15988fa9f1736242568de89ec33c6c0d88e349e9754a445082b711353c6e0d885dd0b7a41e49cf942709fa41ec78d4f3d9e66231c15b89129e670ae415d8a9c96d72e342568b6a9e374e7c78d82bb22393c6e863942d22164c4c864930b230d2bfe7578c1e95832bfc5604ee9aa422e6271ad427095a4f4a509c4392a05071687386d3142607126afc2bb151933ce0d89078935b07c4056826c838b48fc67941b18bba03349ef85dd019a06c42de89ad093a071406f8a6d9f4e217ca7e49ad819a06c428685dd267650b46af80df24ce4f444d686d910de1efc6a190ab14da4a3c71a953f19f2552c8848eaf21193aae1598bb69d130d0c19893169abf03340d891df0bb906c68ad81b09a97319415f8bea8363177406693df036133de67b8b5709fe2d9a67bc4fb09f22d420d8c1b1251e13e478d41b1819a06c49ef85dc972b4cf45524b13972612b45b9499384d609c406d931686334c7413741b18362456c4c941b1935a0c648ad81b088c74cf47b08aa4836342ac6a1846303621af48848a6d9c6a0accaa549ad8fde03324c9d229251d153e2a782b7056229722a7cb130566297a18cc3190bba3cd42a789932a9a0acc5364993856e0ac4aa3454f8632177479a8463036233e42a7928e83631ac45ca8993135a06c4159868f1d11153e78d84ad0a9d0c6632080cd0e2a0c649164ce7aa1e13f42818b569147228c4a884ff127d228e28084058a0634721dfcf8b0a0213fc483433ba01e2d9c27e88d8819b033427785dd19ce4cec19d8f4b11450cee2de864106764a54202931b24b20efa673d15b019a41bc2808f1a988f3cf483748a3a0b2176482e8a0309fa228a431c50109fe24da066d15b019916be15c85ae904f04ac6af45af856e233a2a7c6bd21564424907886f2a42504c3128b0a819b41bc2de80cd0cbe08fa173d21d202e327a066c2351a9655143588ccd08c603346238cf91a8648ba066d54508c650b41668ccd019a17742de82e71e7a036426694a7247204ec4314463a85a4fe42ec8cf92a960afc4e040cda0de17746738f33019a55146668cf6819b16f4263854f0a0a209c755823f1ffa0414066870107860f142d78d0f08c63ba267bcd4b285a1ac467c928f1c6a552c67b81891036402415f823713813cce67385dd1e663d2e06c88269e67551411a86b119f24a3c71a954b201233de31986291c05339e67b9545199a16f42ee8d4b1e7a3aac31087091e3645ac673837922ea4ac487992cc99ef55147a58ccd1e36352c2ee86b12a92311c67b8ce71a863ccaaa6c9c30bb22ee27a5d545199a3cf6a168cf9251e3c6c0c484ad2a963d2c79e554b93b2176461355498b7a0de4111865f0b693a266a5942d0da62e544c98629173244242ec8e88a10341948405547932a176454155458bba0a742de826b04e243cc1bb954381aa4c5a4d6d42d135a176458f5541803201d2a9fd42d1e79543e46b84fb11bd541e84b8970904f209c6728530a47b0c946324acfa47a2b3c3148d82a85750ac5a8850311b150ae28084ff11ad4ef6a8785012a0d2a6e365942a923f4ef448f8d7494db2a6c2ec8996932750b453685d91325071619d83bb252903be2de844706f21f7c0e290f301de4a5a914c4ad1e353cf64e085d91731352e3758f3d15592e56a168b950bb226ea426c25b109917762ee9228969306249c74a61969218a45304b7b8d761af45bd4aff8c6a189c57f4ac19a962b045ad553d857622aa1f6c64d07d92b065608c5d2a3e2f8a864c6b10db24324437553b845a0862698c4f92211330e652862915392a9e282947092cf259c55386271561259e3148635198524b69f58cf1125a4edc55b493b9a6224ec27a89669a63140c27b8d30a8ab515461c55398a0613dc5aa553792c613d449b553589ee34b2a99cabf09f62baa3bacc1709f62f822eec7750bba34242ef89fc977f2efc15882b715112efe55082b3177d54c635e86d90e6654b22eec7750bba178c52c4c1b9bde325c5c78af12a3e306aa96d52d10e554be28084ff127554b63498458aa57140427c88a8aa53) (ReplayFast.packedGroup 6 0x23624dcc8e109ee2e124d9c91109ee32224c1cb6909f22e2a4b6d03712d925f645a84fd14d525ce13080c71da24c5a11ec23d26720b624b6cd011af125966cb9013131925366339013121524ee3df80e92026240a455cc6918cd227e44f896509ea24e244fc4f70a0634ba2eed0972a0e140c69d45cda7a24dd20d6c6b10e4e4dd43e2868b0d761af42bd8b7880f317340d680790b7a0a74a6d40cb83ae463203cc1ad00f2032c2ee894d05761fbc45545dd8bba17348c589b7103e06b22c6d525113e0aec4ca41ad8b9a01e406585dd1276191c2de919529d2163415c8345035a22aa4a6cb010b8e177c4d1493b80f2032c5df85df2a22521c4e1491d929a0ae463948ff9856170461248fb93aa176461245cd93061732123c317048d232e069850d02cd22be45788f905762a0a457c2b3056a2312072c0e511f20ae45dc4897912e23fc15988ca912f0ad415d8a888e07316c15c893685a725cc15c8c9681df25b415c8c9281cb0ac415a891080f31c0c2ee80e50b8e177c16980ef285a01e44dc470395be0b4a28ec50d11f50fb647c84fd182d03be07782d393060392077c2d30bba03bc2de834122dd0eee27f945085fb411c50884fb13fd0b4e2ee80ef00f3462c4db8079239a2472077c5dd14a203942ef80cb0bba171c169807914921bac35e80ee85a7188c5248f3505f903a66cb8bfd18ee3abc56b40798bba294407285df0b8e17740748079149d06b690880c91c9a132a03cc19701a20a3c2de8ca700f103a607285df0b8e06b452740e581960394894942d01960b4c07285dd137a03a4a2389cf171e3cd45ae84fb07d903a61698adf1239039607280e905a6032c2ee851d0dd651ec44b86bd0776034c93694a712fa3aec4d943bb912e22bc6988a1881cb03a435e85dd01ca532c1dd918b136e47321ddc2d30196289437580efa91a28d488440e98d7a0b4c06585dd0d620eec50a80e901b2529c6eb893b1df61cf443786d91b1a51c438180ee942b28fc1ddc2d315be247435880e5144a1bac06588ab05a62e6c27e873d10de1af451a86d885a70eec55383bb019617742de86d314420b4c2df837921e64732169c0cb077617741698a14944306b40658a159c2629621ddc3bb0b9b032c88e8a58877750b406591330bba13442de80e5144203440cb926b051e329c1dd80799e6a465403c43bb832e177426880cb0b7a35dc50a8a250dd638a42e6833d279e51d491983ba9443032c35880e515be06b451088ab142a289436c85010dd64dc21f6c0cb0b7a03948ca8dd72212032c6eb85dd285a16f4358868b0d7a41bc5d08a71164a0fb48bc4ca7868a036ca1a45cd941217346a64b019602269a5cdca390b9a37aa56fc5dd14a30d04a7d4a25819629442e68e0a81cb032c2ee85bd144a41ec0724a259e6a465458349b3941217646a2497d944a17646d743c599421704653415b8db23cfc43782350eee056c10f41ad8b1e032c2ee942d0d6216f448e897d232a3cd45838b9b05a60f142ef94e7277a1bf43d19263035a26c450b899b1d5e27220d6c6b10dfa1e8c0d6916b13664ad44e543c5a85a1774065891d12fa0b4c5cd85bd232a3cd48998dd7078a2c1c35886fd22121e8c56f42d3a31626dc2de86cb04d609bc08382d295bf2b7c2518d9316de31cc5698eaf17f12b7e5be8dbb19022b7c7578c0492fb25f44c1c5df0ba2291a4bec0cb130625f42808a199b0a176450c4b9b89a216f414e819b173645d40914b9b80a626dc40f4983819624742ee8dd70b7a260c1bc84d11c69290e080826c930750b40659133130642648844983819651ea48ec5dd0b7a24748c589b7130609ac137810b2631260e2ee891d231626dc40f8982936f16f428d49838196177448e93431306177c79a85bd232a2c1c5cd86b1136e1f4439386eb146e22b44f48ebf134926dea1688711d4e483c4d949838bba24742de8a9b285a032c8378d670bba247479a85bd232a2c1c5cd8dd7221124765cd80cb285a03a42ef85d11466290448e89b7095a461a074cb9b019644a435e851d0dd622bc884851d019603a477548af912e52f425685d91b09225e7aa8de48a3b032c6ff85d914a103a62ee85bd01d20de42618e3481d3032c89488af1486379448e8efb07ca17741c38d671b5e483c437887710f220243cd87a90fae02ec074861928ed146e8798377262d03a644b8de5031214fc16f851d0a36090407448af819617643128a50829b05341f948ab915e171c2ef88aa92f3260c2e389789af754dc28195349aef36d42e68a2484eb1c5c0cd827496ef35dc5bb8b669aef12b42538b629a7b52042568def0c4e34f24e7cb8f095a2dba4bed39512f9260e4c185c112f910164998405139d2e6e06585dd1f1e35dc6bd8f350ba2247a5cbd42d172e17045cd4d779af6171c6bb84f90a0225ba6bbcd7709fa252290ed21d129613fc49c521d8a02140c68b49cf8dea1bec49989cf29750f16a9783c4a30f1af49dc4f67971613f447042fd8c460bf2457c8af0b9a260a4ded42d1ece26f28b0c6271a4944a6a168b970bb226f284cc5510bb2426288ec5d91c0d36366c685d91472129c51250e7864a489251fc0cb147d36366f284a71b5d35ee6c6894d09fa35ea6c6c4f90a0225ca510ca210b9a531c6c650c996d2128c5bc50999b0a128c6d7508d8d761af45bc506f8d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af48ef804f0daa21bc3588a7718d631ec21b872518b23cd464a855b176d1c965d986eb0e492ece03c86bd0daa21bc40486fb27b602ec9668a999d562a6253bceeb00f21af48ef804f0daa21bc37586b117663cd46b18c771bca3a343148cc3152a3fe453b4d639dd62ecc7468b9497673bac03c86bd23be1bac5d980d11ac63794966906e9ac71bac63392e918a52ece77580790d7a477c02786d510ea1e2c068919f259a2ecc96680790df61b5443788091cee10dc18b807904de50d412c85e91e5e358a966c0c904de1aac95ac2611c9a506a8cfcd930192405c0368053068a011280bc647080652ac8cf8c7313ba17a48fc8c6e9dd7477c7759016a563314c89b8c3ea02f01e435e804f0daa21bc3588c6b18f6324c21b8559176f51145db4eeb80f21af48ef804f0dd64ac477592b518da31f46f284370c42405c963c0731bdd4ad603c86d510de212c37586251e8a37945498b2123593bae03c804f0daa21b443786eb0d621bec77592a31b2635345d9cbb305662a52775c6f90daa21bc4258eeb00e619246368c7d086e37ba958d1df009e1bac35e807925624ad46368c5b0c4e379295ac6d510de1bac31290211bca3aec62952b180f2477c02786fb19461af436a886f0d621bac43690212537353463b502198aa408463351df9c264a6a786cf0d217a0c5c41c87cd0932477ca23929f98b6324c63e8e2319114a6e94d8ca2987b313461e529b8d7a01e413e8842a52b48245cc52938d7a1bac9ba495392a64c540468930a51f17cc83d526f8c4e53b2933d1f918fd360e6c18ad0934b26940fdc1fb13a5360e79182bf17ed33e667c8d82964318a4590489d936a458444e52639d1a030291fd31704d546b64f189dd132e270c1598de4983731cc5df8c1a8cdf08843374a9b8bd22a6a550c6d510de20e424c83170ab2189442591ad04f62a82919cc97241a458448b522997b2109c5f8520785622e2ca778be6a3a733cc81b51ad98e653bc63043478dd61ac445089e3068e265a8d5c6290f71461e19c9316a2f3156c0e0917586c616826b1ca852356358a4cac2b1056e26528b7c5f301813e0611182310d05311e62380c085f7190c38582cd27f23ca201bc6eb209e2fcc15894ec80271af49e0920f10de1ac4375855910c20bec4368625002653bc229902b29d9004e907886f10960dcc35e93c1244200dc2ac86250dd6364ca76801305fa06dc53d4a919f0206dc54994ef152138d671a9354a2c313f49a54f8193ba53bc4ed44dd9f021372894cd1709f635e288ec6290c462a8284cc4291579425e311945aa0df18a43138a9095ff2bfc57a4c1b8dd601e45508c1b0c523792823d375277218a455050458c46189c630503b9762079c549503780f24a8c9ba502b85620adc53c4fa395220acc5d74f5584b6114a0f4d4ef273630f2009d20f10de1efc35e86b126aa49940f494450152004a7a2c6251dd53cfe31a84ff063e54b213bc4370d7a09da796c4351d593bfe907886f10121af437593b929da39dc8b0436f8c8e0dba778c62716b93bb6375942b0e7a298e314862714c53bae2ac93c11b0b0c5c13d4a7d90664d2c1588a7c929b13eca7648dd85720adc45f44859b0a253213bc55b1e5e0d8c2d08277090916768d6932087670ecc2ce48d7aa72235c98a88dc91a30ae415888d09da30ae415b88b49d7f2a544858c7b068f18a49db408d868e0232729d02b150d0d1ea7883469c6b050c97d4e2d9ca6132ca0d86ab282125ce35689729c53157c93740278da6009a6ffc2b127a927d62568e2c8b8727d42e148838d72220a06bc6bb01ad375e3448dd68343102c0d048298c4620a2151c09905451fc604887f0888337fc2204e13a076440a623c5f3188d214e37888529c1714249be4dff8ac652e2144c6b1298102d614480b4866b112419a4def89f23d121f4c4f907d1172e35985ca88871bbc2214deb8a063e8a6f2c4f9240d04c60bd81308d331acc34c4dd78de650c26ddc0171e59012e0ba804a834305d40d04db589524f22151c4090545336631e8cd895532aa497e461789fe474a13dc66f0c2e09ea554caa9295e12c4566495592aa12b4253894091e323c415a94ac91e323c415988be9ad735ac15d82b311f936be15a88b49ad72a1c15a88c8939b3bfc4e68d6a9b27363454982b31761363615b82b114f5234e46982bb14bd243e778890e9b0b2a5415d890a9a9b15646a64d77921e0ad45db4d6b9dfe2eca6a6c43726a246fa698cd01153e0acc5de4d01856e0ac45434c2b984a30ac86f94ef194f2a4c15d8908985715c437d82b7057223047769045117d3096612890705762a42612c2b7057222f25dccbb9153e0aec48a4bb9856e0ae44644ba191de53bc3f24b9b97ee0ac463848ef91de2ebc15a8906971f2c945de82b512292e2e5fc82b118e52e161588bea94a31b5443788390df61be49e08e57226e29441588c5296f3328c5b2c2b1184d2c9615c82b111f923be15c82b111dd24be49782b918a52c0649f94ef12a12b7e3218788947f1b2c3558a3f262d2a2603c90ab1a564d2a1abc30700860d5a538c3ad29da47f2528c32306422f62229c6b10ab2210c22987209443288467084a319ad28fe1bd85ba944b35e427e894a944312a42578d6a9433240c27b8c14942b4a6c27884f712ed26f64de850109e623724decb6509ee) (ReplayFast.packedGroup 6 0x57ea918cd082ab05546d184b119b505562548cfa829b34dc2538d2281c31dd4a8f9532809f1af40af804f029a0d7407086eb00f21b5c4378155223a246c63b90ad202505560aa882d0d7a1b5c323845d090a157c2c5831718ee14049128c81139a4ee2242c8750f1631f448b445d8c8e20b435e86d710da204443a878b10de20244858909175e24148bd84370abe241c2c58e63066e0c5c22e943682ab1af436b88750f1621bc40486eb09a222844d9911d090a154c79a85e9077e48e49ba8ca709464f6c0aa90528aa74474375855320261f2ca9491f91e6526ce323949d0aa6140466a89179902499c4ef48b9985209ac1998345262d22864858909122e228427584a30bd2465445c82570476468a070c4c90a0a036477b903501c24c022a9cc7318de47e44ee435d8d7a26cc027814d187a20b403c86d510de057c1ae906b062e31dc64288091f66246a1aec6bd105a01e436a886f0dd6246c1ae8553152a18a424245538d7a01e436a886d102221d43c586eb184a14042a983ad29e609dc79e455380f218a46618277151d0d7635e882d0daa21bc404855318fa319c63f850108b63cbc05d835c98fb21d43c5886f10121af461285011f6631e69ed8317017631a6434941a987b18fc3898a718be6490a4d9c14d0c7e013c264891181b23bdc352878891571564375886104b209aa0a6cca3190a1af40a680790dae21bc2ac86b1115651145e148ab886e31da2a9cc7911550536027815f09920364282846f08ea1af418b8449086a036403c86b10dae210c4378911136632240a68349869250da0a6c7cd0f62316c39286270792053490a404f809e47fc0af86eb0d7a01e435886d510de21d4436878b1022154c53893c5187a3afc66693750c52447445c8a93151e489413b831720d6330a61ecc3d1909310618b84ca987b154c0af86bd009e01e48ff8a71278a1bac3698c3d18824dd49dc9045122e31cc9128317183531069e291ff0daa21bc4048c4104de1aac3f28f47283531069e291ff0daa21bc40480bb27b61f9261ec5530c8e057c35e804f00f247fc36a886f14e24f14436881110ea1e2c404915b175e309491293db0e6b0c5c05d8734984b30fc637917913b929c606c9077184a1bac03c8bb714e13096487808d20dd2ede666890fa84238b41379035069a4c5a2a9c0790d7a013c8ff85530daa21bc41c890f188231f47328c66921f057c2a98079009e1af48ff8ca3278a31a22a9c6bd009e057c238c07920ee47fc23880790dd630f4538447181b203941a3c6d510de20e4421831721f2142c476913711dd013e5db815f0dd61af403c86b10dae21bc43a878b08e2013c2a9834719023afc32389df293a499a1a3d3c50d7a1b5c43a878b10de20243758cd5208e20249e28cd50f96243c1a391f91e7a3cd42138c2499ab335413786ab04c64ad266ac0bb01aa03149ed90168aa74f1435e80790dd63c6c2a98c8b999a4dd22a9c5f320f641ba238cbb701b213341a0c3410aa611c438490e498d31b5c436886f0dd61ac494d4bb782be1bac35e80790d621b5c4378bb1278a2edc39e8c3d8c4a328a5dbc9cd0d7a2ec465193c5009e1af436b886f10da1bac3588d4d0fc92ece0e08dce97631b5c43787cd0d62036426694a7253e0abe1ae82ae975f2414485890904ee244a392c6eb0e7a4f2c7bd44eb9142245c8fc8912855f1564375883910c2126421a8e4282bf1c940cb86eb0d7a01e4369815f055e2ecc0688217018213ac3f5911d26ea13cc64849e1866e4c5a275c0790d7a1c9415782170da603040af8bb30dd6411463284ff26e9085e0cb8531042d0abe35e8079055e1144275882d0daa21bc41c80271cca328a275c72502be0abc0688509032e059c09286bd00f21b5c437883909d61fac10b82e70a2646f465189e11d3513ae03c86bd055e1b5c436886f0dd613ac27f8c5b1eaa2eba157c15f0e4a14240cb86bd00f203440b38125016630f45db8c69105a1b545d8903b10de096c1574c69832e132466a8fa6987b1344a678c76976f065c3f58b95105a41b453b4b95832e14240b6806d0fd6517c2648e671f4d29de9588c6c82bf1c9428481970d7a01e437d86d710de20243e6884b14ee092c5d9815f105a03440b68bb71729306e3228e9727412ede064806d09960c5c63c845882bf14240cb92b309a203440b681670166046c9668039067a51d479a83c7196a057c7288c8a976731dc125c509032e034c264855302ce3e9c059834d049529de5d98a770946321253bc6bd00f21b5c437886d0df61bac3588ca31a9a3212275c0790e4a20e43e684eb0d7a1ac453b84a318fa196462a4a7794ee1bac6a68ca2976701e439286fb0d7a1b5c43788390f9a13ac63686bd0dae21bc2ac8c670dd61ac4068826f04b231a443044eb8a12065ca2f80d3099210d40b38fa7024a0c5c24c8c8909d6144c95d4a77a04231f2392cc9b0e4a3bac03c86bd23be013c37586d3176629dc27c8de527722edc60d80c11901306e31086d3086e4b1c060911c976f1af43758de50da603048224bb38e4a3bac03c86bd23be013c3698a77176619140608bb700e637bc21b8c41085232025dbcc1b085246ba5d9c0790d7a477c0278eeb0e4a29dc5d98c41084631525d9c6d510de202436980c1187a45ec2148c6094ef1b4c61f80c1085231ca392ceeb00f2)) (q (ReplayFast.packedGroup 6 0x13c03c86d710f21ea443787bf01c2191c9d8803705f619bc28089028cdf1af436b886f0f7e191c43c87a90e350bee35e80790dae21bc3df864710f21ea49d8880910e22ff437586b1075e301484b88f2806f1af402780790dae21bc3df80e10c8e21e43d493b1118600dc1a388750f16202433282fb1421038646183470d7a013c03c86d710de1ac4070866f168a14044af843712fe1564a228902968b192456cc6bd0dae21e43d4886f0f7e1c6e9d88bfc8cdf230c1a388a285f713bc3898ea517de0b3415f8ad91e5103864618037068e013c03c80e105f619bc38d86250c46381a38dc6bd0dae21b443786eb0d624dd43dc895f1a9a039217dc5070e26485c38d93f9059a0bec56ccf41022e1362070c8c3068e013c35e80790dae21bc3df86eb0e360394a7686271ede0384696812b26a926063128d4884bb097418648c3806e20c60cb80d10a120d26751816681c318943138be0806f0d1c35e804f00f21b5c43787bf006e03844c08831199a2b649e3951f26aa4bec1a4814709f2230a56cc6bd0dae21bc37593750c520d245d98bc50c522b645a28a80978b062497d8a8c976718a445b88c1168b10dc303434994f622fc1a48acc9063191435e86d710f21ea443a878b10de20243df93b1278e20c49dc8a1194220ebc6044a1197f22fb478d915b178e27248bc8bf4930326045084a7d828e22fa508c07914fa1bec37b891f142254ac28084f9203e230a508c6eb16024584508901f15992c06452901f117d29f635e80790dd629f493092a126e929f635e86d710da21bc37586b10c4a504ca7682b911ba3534460498180f219244c086bd0dae21e43d4886f0f7e27369d893c693031af403c86d710de1bac38d80e526ea26044e68c0112ae0d246d149cd886e309c303c6bd0d62181a4c0cbf328fe0d244a3471b8d7a1b5c436886f0dd61ac431294ed0fca35344e6466f8dd63b54a76848585722542070c03701c209de32291cd0d56098c130858b066e0d2c01040e184ee01e40278347006e03847748079009e0d1c01b80e10d7a1b5c436886f0f7e1bac8e6825908a603a213bc079009e0d1c01b80e10d7a1bac13b93750c4a3ba213bc6bd00f21b5c436886f0dd61ac437c8d932546353453e40e181a21af436b886f10961fac7a2807303064bec070866f218103863248bf3182e12146004037868e013c37586bd00f200dc0708f8f04ee333438d937484ef3e3c35e80790dae21e43d4886d102221d43c5886f10121efc3758647276220c49ba93b90c4e2f6c5ec8be71e36456c5e2827717c520c63f289cd075f31e473b40e1868e013c03c86eb01c20ebc38d87759a5653b238dc6bd00f21b5c43786b10c52189c8a28abb14f210dc303d2650c0e51121d7c0e11ed6013a070c0d1006e0d1c35e804f00f21b5c43c87a910de1efc36992cd0c8e09bc9d886ab0b160c5c06080e1075e2d147109399084a2f7a1d7c6eb0d7a01e49ba8eff2901038636b886f10121bec9cc8bf11cee2ffa01bc347009e1bac35e8079006e350c0098f8f194e30ac9ba40139a861bac35e80790026038481b401381a21af436b886f0dd61ac42ac826f04b2004c43084371b1a53b417e901f15723aec5664037806e0d1c0278079075e3e3c375871b18fa53b238dc2b912fd0ebe1a380371f1e1af402780790dd618949ba82b9160100de1a386bd009e01e436b886f0f7e1bac35880d1075e1c6c3ba935525f64994092818302ce13bca7680370c4e181ca698d228eeb1bac3ba926f17c11c6e3128a88875f1af402780790dae21bc3e682b1075e305c5f08c01181a3ff44c043af809e0ac41a386bd00f21b4c528819919aa0ebc6689206875f190c87783af10624c1a186c3730e360c32418c7070c8608b410a8682875f0344027807904de43bc03693170c86098c35586a70d5a4be415886fb1d4a04fc1d78167030604444188bb3043219ec1119134976720c435e93c1062e1b5c437884b03ca08a41869135078e17b418a835b176630ba66acbf129de2f7a668c2b10df61b5c436886f0dd61ac491484271a9a2f6a1a3c3471987036487b4ca780f2350c930937498ff00e49614347868e023463f4c81857e4de263fc04f0d7a01e41a38e131506036448786eb18fe4dd43148627224622f41a48a7898ff0d1c7099056976f40d487c834d26012a0e06c8bb687db0fb4314906515d62a0c1a4c18925f50d1e1a4834687db1baca7683ed0dd61ac4a8f82bf15d63e2446248cb824a4d54613434981b20cd4285834921f10d1e46580d9009e01e41a386bd00f21bac612905926ea31f63138d48984b1bac35e8625278253b418b84ef21f10d1e15c80d90d7a1b5c43787cd068e13345d78957126e03bc7118962975f1ac4157434785721af41a3897e93bf036419a897326d6529c3f581150a95232e02780790d7a1b5c43787bf13be4d5497d81250306232a4efc50d01b21af487c83171086309a4d9c6d3128212a4490496180f21bac45194ec914334442538d0c8683127448b83411141245e35e86d710e221bc37586b10c4e4f2c98a94ed09f62582450c8a1096212a469048a19976129c65f482d832e05a21c2c64509a23cd419e947524760e1498d83bc8f973f5c7ee860f1f6d154e31387c286bb345465c8d0d06ba156c8ba4485886e4b1a22ec09500990d7668a81c113fd) (q (ReplayFast.packedGroup 6 0x53b427d8d7527623352029c037009e1af40298b6482ab1bac31384ff29d9013e37586bd00f20554837804f20be33341d6404f82aa41bc01b86eb0d7a01e493686d510de013c1d6814d18a613ec635404f80f21af40aa86eb006e49b4837804f235a1b5443a878b0da63e8c0f48bbf23f22a1454d8425235d07a6060863f09862a6c2f98a8503823d448b8415582aa417c37586bd00f207a41d682fb8c4e31920f4c15520be013c03c80370df207a44778d77042f108c47641e98d7a1b5443a878b0dd63c6c54d84eb287a270c5dd91f92465055601b804f0d7a01e493680d104de4b3435586d5283621bc18b880902aa3b3c62b8c870846310a0aacc6b02a3314c2118c3e829b1ac439e8de509fe3162070c6eb18d6314c31384fb26e9013e01b86eb0d7a01e407082e7009e324c62d84fb25460eb2027c6bd00f2053482f8ccd009d053635e807924da2a4491040e18d7a01e4070905f009e038401b807919461af436a886f174212e433740e1806e1bac35e807924da03840a68cf318b6189c1d6414d806e49b435e80790daa4f044378317107201140f48a7681c31af401b80531945011606891cd008a1ab435580e1286d014e03c86d510de20e437c926d01a21b4c2ac857b062e473435686ab14a205440709437008b01b4029804481c30dd41ef8314809f1bac35886d5075a21bc3928f6e806f1af403c804f0dae21bc43c87bf0f5200dc24e80e1029a141c0aa90fd05f6085c1c28a20842f065c068828f02ce02cc10b93b485f7127487e864527621c820aac04f006e03840a686bd00f21b5c43786eb02aa0bec1dd8341090a128c22a895723562b6a22ac6eb0c4a210c22a9374890b01e4027803701c205340aa82fb01d10eee03c804f006e03840a6815505f6141c24e86bd0dae21b443787bf0dd6065c068816702d20494848935506360adc9ba91cd04b22ff42298c2686372b5c2518ae085f70bec312834685f70abc35e86d710de1bac17d9375168a128c3dc84551086255a17dc2b912a2128c4af42af832e3b5a0aac14d01b21274a67414d893a1af403c86d710f21ea443a878b10de1efc375814d090a43f470b82b70c523abc72794ed271e14ec5f884a317fd05360a68359055e1af40a683590ab2189442183170dae21e43d4886f10961efc375864904f64ec44aa87b92709053624e86bd01b2507c82d907302a9038601b849d009e03840a682fb06ba0c6c1dd86290c4e45142518aba8777013c01b80e1093a0bec1ae814d063625841a0c2b9056e237425188c0863701e406c93d906820c6c314862712ce12a455d434185720adc9f284a911810c6e35e86d710e221bc37586b129da15dc2548953279613dc68f42fb81c200dc35e804f00f21b5c43787bf0dd60bec70b935f056e3abca7683bb27090bee0a68037093a01e406c926b15060d020a6c0e1006e127435e804f00f21b5c43786eb0d62350c0a68cc306ba0c6c46e82fb10c62c049de93cb203e2ae218dc8390dd61ee418d435d832e1424068828f18fe059a0a6c14d06b20abe70b901f1c9d053624e86bd00f21b5c43786b101b20d74157814c86bb127493540e1806e1af402780790dae21bc37586b101c20d7445284a30f2e0ae49e587b90c4634923cbc037114a12bc251804f01c2127435e80790dae21d43c584850f2e0d740dc86470da6256c49088a70c4652748fc895912c12296027803701c2127435e80790dae21d43c584850f2e0d740dc86472902258415c891d13662294a4e91f912911e5e0cb80d1297e0a3c96680b327690d7635e80790dae21d43c584850372127443786d30d623c6c8ad92d506ba128c25789211fd232ea1aec6bd0dae21d43c5886f0d6226cc7f4835c890b06e432386d319963c6ca4e8d671c9e47e45bd41b981b2243a070c037093a1af402780790dae21bc41c81b91df603843cb88c312c20ae4242831b89460c6c49848c381b2533a3cbc0e1006e1af402780790dae21bc3df80d129f252fc09293550e432ff42518c08868f36242518db281c300dc24e86bd009e01e436b886f068e13bc07088c30299038601b834707761bec0dc849d0d7a013c03c86d710f21ea406880e110860c5c7d38e4f1ace32049c241b983f200dc24e804f00f21b4c321879725aa24440dc84058dee10120dcc6bd0dae21bc3df86eb03720ac49aa94ed0c4a189c7b7812b1a5906e635e86d710de1bac35881b9094623cc15c93cb0f721894691431b8cb2255a0dcc6bd0dae21bc425886d0dd61ac48279375057224bc4a08947114a250c2ac8843244606e421f83c9063609743904797806e127435e8079068e13bc3cb905911873e3c42180d925091e5e01b83470776127435e804f00f21b5c43c87a910de1efc06880e110860c5c7d393b127090d1e01b849d0d7a013c03c86d710de1bac1a3814d0c4a4dd415c89550cdf1ac406c82ae829b1ac43cb82b9279605321a3c037093a1af402780790dae21bc41c86eb01a20384312855910864dd418b82b11f4e4e14a19948281c30554a658358806f038437b86fb006e230c1a386bd009e01e436b886f0dd603a428088cf2a3e24ea074c6bd00f21b5c43787bf01d1038601b88c3068e1af402780790dae21bc40487bf0dd63334a76862901d22ecc54680e115c10bee03c914511ba4dd2070ce3527b500de46183470d7a) (ReplayFast.packedGroup 6 0x1af403c86d726ea21b46518c770a02114c12d88ea858b141c3208713059a1c2c1629541256d085e009850f01a2085c1a0c1970691085e07082e7006e004c9eb86eb0d7a01e410b91ad203e2a9210bc2e723a5038601b801327ae1af403c86d301c2085c17d80bb01aa0314220840309960c5c19b931704d60cf4083810f068205a42ff82cd0dae1b2c437943f101210d463b8ead08be12bc33543418d7a1b4c9e28cdf0daa21bc40482fd18ed0bee324826f05f61aac9f342fd817603540628c4108c10bee13794370d56398a12ec8950e6a3b3a10bc0370026085c03c8ca30d7a1b5c437884b10724f5c3248c770a0e07e437586b10ab2210c74d8317064e0c741fd83c705f62184a22825c85f710e464840fd897e19240b48713242e486c16692430d3600449d1825124b24d847a7865f01fa0ef42fe421780f200dc00980e1042d0b4e35886d505f621ba10bc079042e328c35e86d710de4f5c36986b1257e4f5c9e2862505f610e416942fb8ab21baca3391be85a724347588bb4842f4f5c63b40e184ee537c35e82af24da07e416982fb0c46038436b886f1096085a17dcc97194212b455042d398da08e679d8842842f15646c2884281c3192464980e1191107a628383e30589038621c92c6808b12fc4164013806e004c022815501c208e458386eb0d7a01e46454155897e065c28480ef81a20a3c0b380391b5903860098037154e01140708ccd20a201e437590c729d9038638984bf255d011635e804500f21b5c43787bf006e03bc32388790f524ec400980e1154e21c4358821703d205545f541e983d2347210bc2b9120507a63138cc081df1af402280790dae21bc41c803700261bac55381e91df6085c11c94ed057203bc3f24239954e228a10bc013006e2a9c35e804500f21b5c43787bf10720344a5f812526aa2ff411c821702a908e635e86d710de1efc092935517d5085e32c8b7883d3011403c8037002612fc37592d503d224cc10b94ed02aa260210bc6bd0dae21bc41c82b901df03bc49f41e9806e004c25f92d5154e01e4375904f0fca4144a764053a7be0302022c0370026014c0708045077e07a4375807905f653b2070c4bf01a20382029c1e9008a01e410b8053077d085e7be929283d3014c0a6c91b056a2f0a077c65901c90386966911e80a7004c02280791e720344a5f812510de1f34632919118ed013e28184f5121901160098aa7006d004e01b86eb00f2004c022804f199a014c9af8f8f29d9014e03c80530962448ca7684ef28e1014e03c80d928e213bca768d43096e259a027c045002600dc35e807924da038402786d710de1efc029814d02aa03bc55e414d959a3abc5f840538d7a1b5c43787bf095a014c55c80ef9d5e520a027c04500f2004c01b926d01c21af402740e19b2612b454c82b119f9011600980370dd601e402280e101de3e3ca7686250c46189c69e814d1a6e344478d84af197d053631384b1095a32e478d904e81df01e424e80d9037251c42ae84ef122e0c5c9048d4881c3011400980370d7a01e407082b90dae21bc43a88390f1605340f48945126a12bc32c892501de22a478d8a9b05a647e44b741e9895a1f920a6c079093a03640dc855d062e210c07240e18da61af40708cdf0dae21bc43a88390f1605342568c590cb2278c9fe8f1b15360b4c8fc8c94829b1af43f280e1893a03642ae83170372210c6514045806e004c35e807924da034407086d710de21e43df87a9008a053432392cd27621e0a0a6c6bd0dae21e43d4886d0f6a21bc41c86eb029a3dc4a7682fd03d211540aa8d3683d335d45f88e9b057e3de49a2414d895a0e12022c0e101a200dc9368013056201149668782808b038415886bd00f21b5c4378839006e05340228bdf0cb2305a022c0790dae21bc41c926d1aea344489b8045199d053607082b1006e49b40098783002612b435e803724da01146c440e1802600dc93680d10da6337c96693fd006e1af4022c07910860c5c02240538dd6189c4a6404f8dd61b5c070886f095a4c0c0a64013806e1bac35e807900a6004c666804f1f1e431c1d6404f80f20364a3894210775004e029804f006e1bac03c926d002607a43ba8079009e014c01b926d002607a411c920f10da1ed423b8629224645145838a791332096c83182171582515c44042398dd6189c0aa94ed09f62b34a8f8bf083d31b4c15882b720562654540842703d22efa10bd20f10de1efc314914514f20afc9aa92fb0c0e221421c823880a7013c90788790f5221bc3df86eb0d7a01e402983410c8e06e49d88f8f042e0eb4313920f10de1efc3238879090b1ea41f9d3b117d5085e15c88f711de109c9068f1b042d0d0602986eb0d7a01e41a083bb1f1e0eb43128c7c8777036461289171a910d060298037009e483c43786bd00f20ae41a08ba101c90d0637d86f903f21ec403c84b901b215745d78317212a1c0c0778963079247dc1f984230fba249c1db8ff680a700dc027920f10f21ea443788090f7e1af4369926d01a2014c32392cd04de4ec469586ab28360c5c060834115124ee4a48434186823b3c5e48c11084a2f721a0d2291715014e01b926d0dd601e402983411df61dd21a0c053006e49b402786eb0d7a01e432183411a5626041d643858dd6413c3ba4341a41e21e43d4886f0f7e1bac35e862702aa)))) (q (q (ReplayFast.packedGroup 6 0x4f5ca5381991e9a26341df864901d10efe0c492fb18690eee28084fd1af10d0640485428153004c35e807901521b5c43788790f7e1ea41dd864727622f9400980450d7a02a403c86d710de20241a083bb0f7e191c43c87a9276223f490e83bf0c5a2fdc6188f1b17a2303c1f1c4af04b90efe03c82b9075d0eee1dd80131aad0eee2c880131aae02a403c8013008a1af436b886f10e20d041dd82b9243a53b434888391c0650cc6cb43bba43a20e449c897b129618c41928b250b950d061a08cc303720eec2c88d5687771af403c86d710de1ac41dd8d3b09fa3ac45f243bb857201e428183afa15653b21a0c1b900f224e44bd8cc30c62541c47e8b25063b1bbca7640a9808a004c35e891518be140c0548647037231c464690d9063a18b46568f1b22b6312c4f48ca5095e527c399825c863b01e45c7937485a7128c070ce9d075d02a60228013122a317c2818c9f0c62245435e80790d6202a436b40bd907220242bd869508bd02a64378eb11779011600986bd00f200dc36b886f10f21efc3d480d10152143c039816b024a4d5402286f91b55011617d89df0fd6065c4378079008a02f46118c19095a13e479d8666808b01cc3248bf71806011460c40a98152004c01b86bd00f21b5c43780d10f7e52fc0929355186902f69368bf68153004c35e80790dae21bc40480a924da02f40708d3b1a2e12b49368d170c8e097469740e1817a004c01b86bd00f21b5c43780d110f21ea43df86d301c218b432392cd2762030461840e1817a191c35e803700f21b5c43c87a910de1efc00980e101d34ec460c40e1817a191c054926d002600dc35e80790dae21bc43c87a910121efc27d80e1095a4ec412e8c0e81c301e407040bd8026355c054926d002600dc35e80790dae21bc41c887101d2378c6bc8631064a13fc05e40e9802603a43188e0281d313ec054926d00261af403c80e9095a0382074c4fb0152004c35e807901d249b435e807917ee2e6c9d240a9802600dc05482d3068234ec27c831c868302a427f82d30d7a01e436b886f1012004c1a08da7070b128c1d7434189fe00dc009831d895a191c35e80790dae21e43d4886f10121efc1d793b118050b4e0098d570d7a01e436b886f101202a400982d31b4e505c6f142d38d7a01e4074d3a91c0502a600980a90372365a054c6bd00f2004c0548d791a2e33e427d80e197ee2e6c3779374817b378c2e582b1183102a628680d3006e004c6ab859121f20c5c05484fb1be102a635e80790dae21bc41c88711c06172c1588c34808b10dc1f440379962004e35e80790dd600dc00980e10dae21bc05480bd24f20b4c07480450c461ee42d794ed05cf13cc4b54045806e038402280a9017a004c93c82d301d21af403c86d710de1bac4c78d530f710b4e0098277017b02a402286bd01c201e436b886d10de1bac84882e705a61ee42d794ed017a3d5448142d3802600dc070804505ce4f5c03c82d285cf004c28780d1068200dc07086bd00f21b5c4378045015249b484887bf0dd603a47b58de515fd02a602286bd01c201e436b88790f5221bc40487bf002600dc3698649015249e417382fb0176035406293b1080611042658317066e0cf42ff86cb059a2ff45f78fb1287d0b9e0548013048f034417d4217912a3b3c05d82468153004c01b804501c201e405482170d7a1b5c43693d7061a0b4c43786eb26ea02f4229825b17dd0b4e35e86d710f21ea443787bf0fca0b4c173430d85720ac448142e78dd61f9476a94ec85a72ff44a88147a6aa051c16942178c4651ea05ec6eb0f7225fa034c0bd00d102a600986bd01c201e410b40458d7a038403c86d710f21ea4009803708ee011493c82e7061a33340f4831d070a4fd41e58af50d7a1b5c43687b510de1bac2568de5031202a445b4385917e2b3453d83278312468218ec6bd0dae21bc3df86eb0c523abc9e394ec861b004c13b804481531efc15f935525f605bc05442e7806e004c02292790c821af407080790dae21e43d4886f10121efc369926305ce3c6c17d80d5018a4ec42658337262e09ac087810702d21e0c9e382fc81531efc35e825b26aa181c14080a908722172173d2790c822b62169d3ef05b501160708013006e1bac35e807905a601140f48ccd27ae0b9c9ba86250c522b3c9fd83ec85cf1af436b886f0f7e21b4375891f278e096c15f93551d5e114c53e83ca808b0b4c17380d1006e004c022850f01c20b4c35e80790dae21bc3df86eb070a0c349518de507750c3632086bd0dae21b4437884b10721bac358855910863a6c18b8327063a09bc12c83fb08a621841e39375282610f4158830c8777305c7578aea870b00dc93682d301d10b9e31292a083d319040f442d3802600dc36980fd00f200dc00980e105ce190435e86d710f21ea443787bf27ae27341c282d30df218949fc83cb12fe06246f442d38d7a1b5c43787bf10f21ea432093d7139a0b4a1c2c0790dd61f941c2937485a71af436b886f0dd61ee4a7682b101ca23d447b8439095a0b4a1c2c6251b110b9e35e82178dae21bc3df850f00e608e406888cb02d50386009803727ae038410b82e7223a333437586bd00f24dd463b850112350b9e03c86bd006e004c9eb80e1042e0b149e28ccd0dd64dd43148aa4842f085c13b8012842f038401b801327ae085c66682e70dd6) (ReplayFast.packedGroup 6 0x4a432492c70d1a08e41d7cb3505622c7a11ecb2f05622c62054c01727ae277c05441fba18a4dd200bc013002e07ec67b8e1319cd07ee0fd823d00262c4a11ec0790026005c0fd823d0dd64d2c36d86210c4e21bc5a8880904ba2d5211ec1fb002e004c369823d16ee06441d781550c8e3c6c54d89cf16d6137441443af8a9e0344966423d80f21b6c009823d064f2ccc1588b1c847b004c11e8128858b2cbc15c88d8847b21bc40481fb002e004c2a78647047a0ac458c825d163508f600b80130a9e034436992cd165a030462641fb83f6005c00986eb00f208f406c81b914c64dd49a5868d093a173425b855d062e0b1459e84b116ad0b1637586b1058a237c5358b83079237aa162c6b1096248ac5a1423d8dd61b4ca23926d23fa4d2c3118627188e2d720fdc017002607ec0dc815483f7004c069890f0a9d005e009801721aa42ba0bcd00b14d5005e3758013006e01e400b934b162601e400980170dd600dc9a5849d01b217342ae83172529055676888d2802f005c009812991a22cea054c01311a201e486f8bb108e1005e00b80790026034401b86eb26962c4c9a5849d24da3e9c18b81ac802f01e40098017056202a458c8b1d163e27d458b40fda0322da2054c0d10a1a43e418b926d002601e49e888431731005e59680171669017e589934a806f18943138b58802f2ccc4fa8b2f24da2cc486f84a71e1a4f041908b2a8027004c02f8017006e02a435e80790dae21bc04686f50dee1bec4b240a980be09dc01bc0170152017c00986bd00f200dc36b886f0f7e227c277819701a203f440a816681fb04a45f284ff17ed00de62f84f51919005e00b80130d7a01e401b86d710f21ea40aa80fd17722c2c11e8e1881fb017c13b80fc82ab017c07e80a9002e09dc16240fd802e431c00b801302aa2ee407e41558d7a00dc03c86d710de20243df80a900be005c00986d3032e142406881550252059c1ae8125093a13449aa80c1160e05e415b883327d62fdc79f8be482f32b0c5688add22f62ac2094cce5049502a602f8013025202a42ee808d028f289427c850112e102a600b801302522ee402f86bd00f202a401b86d710de21e43df87a9011a051ca76817918322bbc15f81fb240505e635e80790dae21e43d4832702f212b44c68189271e4bec4e94327950e0c9c464417992962b445a48a168153005c009812917721af403c80a90dae21bc43c87bf0f52051ca768e5322460afc90182db05b2062410088c8828f1af403c86d710f21ea4377951711fa30640c4938f13a502a600b801302522ee435e8079153e166405441298026017c09482771c260eba094c017002634c402f812904ee1af403c86d710f21ea443687b510de1efc85594ed1ca6448c12d82bf26aa480c9a282db05b205e40d2818b04024d3420d8ac28253005c0098d3100be1af403c8a9f21b24dd413b859880bf005c00986bd00f21ac401b86d710de21e43df87a900be2ee4094897b15ee051c61182bf24063ac40fdc20105b1051e27b8dca8253005c009805f028e1af401b80790dae21e43d4886f0f7e20e41dd83e909de0efc0fd84530a0204a20fdc0d9099211d418b85831c7607ea1f4c013002e017c5dc86bd00f21b5c43794ed07da21aa1dfc8c909ee2b8a02fc1470d7a00dc03c86d710de1efc00981970a1203440b3812526aa308c01b86bd00f21b5c43787bf01a2051c0cb850902ce04949aa828f00be1e9c00b8013077d051e35e803700f21b5c43c87a9002e004c0a383e912f62bdc6f18189271e29021f4cbb9087a42241f4443d80f218cc8408aef150e0624a4c43e997721af403c86d710f21ea443787bf10d64dd4a8b81b713490eee3198b0a828f1af401b80790dae21e43d4886f0f7e005c00980d11a02051c6118aad15ee0afc9aa920310760b64092820103064dd42778166828f005c00980371a02034435e80790dae21e43d4886f0f7e051c28783e907761bdc37a843d08a613e460c82bf26aa429c41d44538d7a01e436b88790f52360c50b443d80f22bbc6f28ad08777004c00b80371a021af421e86f3077510f603c86d710de21ac9ba83ed8dde545c0db89d287d303440a383b9866a25cc1dc43bf950e392c4e943bb8d7a01e436b886f28262c2a1d7d12909fe13e469d41479a8634046e280fd80f20eba074c6d710de21c441c85ca815343649ba40459bae4dd200bc0130d7a01e402280a90c92005c0dc82fb0176031406a84cb062e0cf407486d710de21e43df88090f524ec447e8bf717a21404257846081d306e403c891518e2312c28084af1d3a0bf200bc0a9008a004c35e807901d200dc36b886f10f21efc3d48017164a04a407e8501028e2fda07ec0131c06004c022803700f22c9485594ed28f2386405480e9002601143698037002e42ac59286b101fa36fc6cb8c35094615ca094c0131319005e06c84c925d604a400b8ce28253036419a943681d302a402281f9002600dc59280e9077e0eec35e80790dae21e43d4886d0f6a21bc40487bf07d235e460c825b057e4d54901934505020b6c0bc812903da050c3cf93db1d8d0fa603c818926720f2a1dfcb250d7a01e436b886d0f6a21bc3df86b112f6252c4b888fd095a13e4377825b057e4d5490193450ae60a040bc80a503da4dcc07340e98d7a01e436b88790f5221bc3df86d301b2)) (q (ReplayFast.packedGroup 6 0x4e748608b0704664f449d383ed1a1e211a1dfc29d04e203541358261077d0fbe14e824b07de0ff638b80e087df0a7436984d707c50fb635886d5125a21ba1f4ce0104e101a613880d500d201dc86043e38266048a1dfcc1b066e15a21ddc6b5083d0ece675861319e1046613680b502310ebe17280e0871b3ef4800860f1fed0e2677a8d08870b010c13843739ff63efc307900286d7192c03a83fc869315241c48592864f4c8c19341e983d23a1219dc3a1071e3f52193cfdb072646e218ac6ab06290b1e50583c9145d083e0db820e8497092c13b83491a1609dc163836b1b390b1e14e871704ee0b1c1938f31071a346c6ce89911b8609c405d82c506750c9e6ce832706d712846e14349849609dc685824b058e127413b83271322127413b829d0e2e09c405d810d02a60e3468d8d9d058a0cec2128d26867710dc31186eb140a5192193cd9d1322140419385d31c110c9e21b8dc285a714042798968858f09dc70e42c5853a30a43238e79049f52d41274277853a1c5c2699448849704a46858df70852387211ec4231ab107ee14e94d51c8907a673d8eb2835b08cc9d341918d6647220c0d2e71b2a14048be946482f32db450b81c11b1505560aa8cdd19a6127c676415b853a066c091415582aa3c742508da682ab35946bc4129853e0a7413887112a320a7408492b881c30bcc11282ee81a70dac1f7864f076502a64a884f71ae5017e0278c5709ee241a01bc0d3172900ce7738266802f31641928c6a8027005c0098ba4802f004c02f8017032226f200bc013015200cc02f80370dd601e40c880e1002e04a40aa90c502b504a637586d305f601a405d80c501aa09a409482cd0882132c0ad85ff062e4e8c311929716de05e47964017802e038401b86450322004c05486eb00f23cd419e910b247606040aa81fa83030bec03880c5099505e65b784af169503860708013015205e40c8805f0dd601e4094815a81c3004c0548179032200cc01b86eb00f22a6c88580e082b74d2c5b984af169d02a600b805f006e004c3698053137a1b4c00b803700a6017c00980790d6202a40f481551dda21bc37586b10dae442ca178a7516c223a483583c9062e37aa054c0130066005c369803700a618fc25f805f00f23c6c8ad910b02b61bac36b80e110de189c40480a882b705a417d810700d102a65a88b5507c62cf2019c0a900be004c4de8032815300cc277815b002d00ce0c8805f006e005c375801300f202a40aa8033218a1732019c0790026005c01b805f032202a461e81ad047a06043148a61116a299c56592250d7610dc36a831710da41aca708033102229bc98d860b06c64a0c7f98e850a260454a2c418182aa1bac12581811681092e0aa8ab4847b2d8c53288d916322cfc35d8629047312a4a1e41ad82aa1bac53181ad22d62cc446d8b53168212bc3e140a98dd608e405482fb27a2031406a81290dae132c9ba886f062e188c40488e516de3ecc5be40a98c8e1bac0bc823d0152092c46d8b5305721f0c9ba84af036252749c1424b8d760b4a054d0df015108f65b182c529e908e638982390a0e0bec0348107278508e68ad81b11e361bac0d686d710de20240708627070a2d4a070c12926e902a605480e1166106b63758b2f16c62d4446c8b3f0952154a0c8c831002d0606257934a82f3188c7784157a4da092a01bc013002e00dc0ab89bd09de056e0cb80d10691055e27786f70df601e435884c9154e036423a831729f226e424c87c511ae529c6628db516ea13dc46d40a9965e128c598403780be004c03c803702ae02a45cc8017097e0f9429986eb002601e4358862524123d7c39e872926ea0c5c3e782c70f1a0dcc0ad8b7311d22cec88591c9169e27047b681b70bda29d489986490471056e0cb82af01a23b4c53a89c1246e2cea054c0790026005c02f80a902af056c0ab8b7282b72cec1588b28806f004c01b8b990dd601e431285cc806f00dc00b8013015304a4157854e806f017c375801300f200dc054934b26ea06b486486bb16a60c945b140a980260ebc02f801300f24f4436b884310de20e405482b1047a0c9458b4157a52a2e641928b6081532cb432c8b2e80bf330c00bc0a900be005c009808d04ee0cea054c0170026055c03c8013002e017c054815b130605e427c8a6b164226d20bcca65164226c20adc0790026005c02f80a90dee1bec375815b1ece25f4590889c82b703641dc40a98152055e58993d701b2529c8fe40a989de1b6c054886f01b2277c41c8f6709320c5c87c40a98db621bc42588390dee0cec4c185591b0a1262034c2fb185209ac06a89e080bf005c00986eb00f21b4c02f808d0152153c03481911e6a2dac35c93750c5205e2034c01300f2005c02f80a90a9e02341f286eb0db64d2c437887710f218a43bb879b0f52299452f889114d609dc45a81890a7e0b7c16d840b0302026c3d6874500d229740958a688153023432286eb0da60bec05d80d1018a03542658129062e0cf40c886db269621bc311880908c22cbc5b388d916de06240ad915b221d017e19380a900261bac03c815701fa189402f42398c2a090c982865105be061c9f4909c82af02a400986eb00f208e2034c18902ae01a40ac43278152005c00986eb00f24f5c06c94a723fa08e69a58625173102a600b801300f2153c0548327047a) (q (ReplayFast.packedGroup 6 0xf5c10641fd8dde309a0f4c1e90c5e18b43158abe83d307a457c86351a8907a631886331589074e6fb8ddf0a2a370a0d5c8cf161e2bf4a518a8c819b18fc2c5400384961fbc14e8003057a0a740018717075e38cc0014077896a1fa2001c29d02a6000c9348a0700ee0a7406687150c8206ac7ad82ec835b173c50289008357094c066c1ab00ee0a740e981e904e217fc3ad829d04d61aac0ff93cf01aa066406681ad0212535a0f4c29d03fa09c20e9c29d04e201dc0d581fd0bfe1d6c14e826b03a61aac13181ff088217840f48221041a089c52a918107360dca0fec1ab00060dec14e954304d506ae14e800304e209ac35686a10a5a06aa0d6c3fb0c9218ec1b54077940e000c9348076835708bc24d40778356093403b92e70bfe0a7413581d30d5607f4a6d8589035a0e146878326849b0a741388003053a09ac06a951b0356000c365824d0446157c11385ba849b06ac03b829d0c0207f40e9c22303a506ae14e81ab04e106b67c793eb13e227ec4f984ad058906ae03b81ad01aa17fc14e800304d61ab435086ab262e06ac7cc81fd0b1238bc1818705049a0bca0fec1fd033106b614e80d504d609842b4826b0d561ab400186cb06f609340d682ea849b042407a8496845f03ec2484077800649a4129807683ff0e146874077940e1c5414e92e705da08cc341863f069e0a7438a82f305da08cc115822f135a4b9c13887150d0618fc367807b0c6e1994167810901ea14b40cc8ff31eca0bbc80881ff012a211c03b824c83ff07fc878838d14a907fe0ff8aa880ef0bbc03b81d5072e3f4a126c24d0f660e841cb8f871fda102c18942ef85de0e841cb8fc685df444c7e642e984de1aac8a442c7858e294a127c30324a10336127839f019907fe1cb8fb91f8e07fc7ba42c593f627dc4f789f90b1a495213bc6f10ace41a20d6c6cb0359093e066839707423fba104c01d06a9080ea108bb683fb07f42118429141107f651c8425140507ee23687090b1507a601389fa80071fbc00140cd819a0e641cd8ffe835f341c663842719dd000e97380028347196c97288d51bf105e632d924082ab478c84d87d8828f1ab422480c704dd048e114823126c504660bc8faa80ef0e841cb8fac80eb0f3c67540038496000a034cdf926c617f2001c0770e2a000c31b82cf053a055403480d5140e051c40f81fb1e0650ec09182f30d421aac13089ad09ae088c7cd94b70ad2214c03a81d30b860c1442a811882ab0a7400180770e2a1dc440f861904c6098406a856902aa066c32e8edd0a21055638a863705e619d4110815480ef281c00182cf053a186406a812903463c0c2f083ed05d2088c0e98ef310a60d3c03b8855135a04620d1c1290c32035440f826104c6000c30085ff0c724d240c0cbcb291505e61c9914e82ab06ec30d40cda3de0e8c7f5406580ca39c47d281d5222101968a38dfb21f5000e14e83e900060a74032806901aa281c13586a11dc603340a3c29d04d601a435591c30d423b8c1f685c32a3a08bc1198ed8819b1aac8e186a70e2a0b3c73e82f30246088c0f884d700ea074c90b834f10aa04642e18d431db219340668a45144e22c452989d7141628bc2ac8822823343ac861904b03fa3fba034c29d0e2a09b43508ee30232066c26b806882330a7408c82ee80d7182c2cb4003853a0fa42de829d00ca1c5400182710176035403582bd05da332c26b822f045643c43678075041226a44ce889b133e266c35d84fd10fd01ae129806480d34a040344003853a019438a82770bd617c4503826b04e20a7c35686a70d42098c13080bb01aa1274084951901f606ac0108e7d05e608ac0f886790cea01d420e84ef0706051c68282f503d20c5c1a7830507ca000c035817908c2201c40881551d4206047c18fb71ee63e347ce80a50ca906060e89087214a49f4749902282ab288c51b8a49145610dc28a928280d743d4868902d21163eac89c914f2152024410181a300d5051e1c18155156e27f42978181060a051a0c0c181201a423c0e891172196429493e902307e23a4a0c0d0f5205a080c89c415583d20c1472390ff1d4202643e593cd07261ce48dd90b3236a52c417f414787663b12032c29d07d20ff40d7829d00ca04a40ad814702aa281c40f861902461aac13080bb01aa06041f6843d19ea343c2c44181835e35ac5038619017616f430083bf160e42ac127898b1b7a365421b8180849f424c1d6415b853a0b1415e4069a5da047a032c29d07fa06bc14f8a0702b601943008cf51de5019640f86a7053a30a4323824f00d201941f1443d8d42391487981cd03a6294c4568a171376288c03c86bd269d0ff614e8619021204a41fe84d687df21bc404887108c20b964788726835f06bc125c29d07d106be12586d300f20a7413881af05ca0fb60cd810914ad0b9614e81330da60b94174c29d057a135c09142e5853a01e43698ef3058b089471941af85ca092c36983ef0336332c9c8829d04e202ec09980790dd60efc7c7939d035e509486087f3160e0c5c9e883ad0daa3a7c47841af87de066c12586d327220efc7c785ff19960a74138810904d61aac35086a70d5a04cc03c86eb05d2088c16281af044e2c1c2dd93d10c160eb488d838d250e1632172c29d04d60fbc172824b0da6066c665827102124e4406a86ab0d4204cc03c85ff077e) (ReplayFast.packedGroup 6 0xc94122c6ef17d5057e36c886f0f624dd43778903151a3eec5f54155a27e441c0e88fc0820f45cc88081cf2275017e40f905d048a017c13780bb0da2041c0af80d502a9091602f826f01761b4406c844f103e057e29582cd00262c2496b81d31e86107a02fc81f00be09bc88286d120ba041c06a8155002611546a182e509b9055637881bb0489041e13786d10bf216fc12b82d10de20d5c06a81bb0d5e3ed40e691db04d607a41668ccd220a03e4083810f021610140aa83c1087a0f140af405f903e017a169c5f31ad9017e13786d1199a0364227801305a2017c1698b090b321604389863f07ba164435a874d039a15cc53884ec889f1bc425b42e5a08216641728592848b1abc2278245057919ae0fa86848a37146c4f544b78c72158425b43c3820a0f0a325c6450c96161a333c4b90ab9197e7398faf039e3f2232cc2b91f1119562b385748c371954791861a8cab22fc45e88c122f622ea28dd4c31966530c28d4651818a0354010464b9e3e17fa30dc9051212242c8bd89068c2f318c65783c9191d185679a8553066e306a309c85f2205183e3078d190c6a2b4a307c62f0c5a2ae22dcc5b913c9173e15892888b73276c4f189f513b915de45c85ff29b5156e35e825b1115152695e82b31b5d146e11d8aa289d717a48ca449ba31617a428d447b8d62216a1ffc1b70589047614e811c85cb0b945ce8b2711ce2d7c5c385c50256450c32c42e58ab21ad417284cf07fe11ec12d849b0f9232a43e0854888f70c942ac8c2d180e304c0e085c50b72185c428883708f6531224dc25b0d6a156ca2287c90f6e20848318c8f142624621ffcbe9127a353c63185771a650b460098d551a360b948be84cf0b02410435a83ff0b26173c2ad82d116fe2c9c4738ba716be13ac5c342d1899e126c12d82d10b9238722e7c4cf1a9e173c70842d18382156c168864f1c39126e24d8c2c87ff004c5298a4d137e0ffc4eb449b986e126c8fc4607a6b607322eecdb11b0d174e0f292648b9f32a4a5485488b970afc98245818b0231d22e3c325248d1266744828287df21bc095947c85cb0b945bf86bf17390b9636086c31b6d034e00183870c3202ec06941b1869a4d22069d0ab209a06c40698dc11c2e126431782b30b8d034e03c86b12156413436a886f10ea21c4404884b0f16172c1d683ef05ca225c4638d6b112a4f6c06945cb95ca225477c40d38ab6034a2e3d375268644222b6c56d134e18d4504459380262e8c6578593131516062c0894e8b3306b42cc89a88b5f0d8c8b34599945e22c427b8a2f14a622c451389bf13ae549c50545938b3230ca2b9d4b312d224f44ae8901130a239c4c592a707921afc2b944ed8b2216042c985af04b61664757888909d916be5a68b5f16fe2e1c5d1831f0942209a2cccdd90aee38322c9cc2d164e304c5f48c3303820f24031807b206116464d48a7316062a2c466857715cd162690292ea8b0335c45b88d8f14362fec2bbc12b1bfd15ce2ad884c889b1134563862d161915b6317862d1331133e2678919056a2f022afcec30c4a3c3a2a1c26f0a1e098c129806f25e913a692f8d0a89bb150c63a441f883e133c26e8bc0883f52cc9df87270dfa107c3a344dda77e13a448c44b7896e162a20fc80b0f2a1e8c2af85770ada107c26e85728aef253c4ae87d712e9107e2b68573083e04ac9aa8b908ae7367c3eb8dc68adb35a46b8935d1af9157e5fd8c070fae3072221c4f70885154e32286ab1e2a4c5a2a7cd5d0a062642276c4ed1859152661689851ba652945ce44ed930a36dc6e98d4f09da2c0a2a1d4b316e235c46b48d8f1b0e2fec2a192a704b61e8c34c454396e2365456a8eaf17f514ee0fa93ba89f31bbc7c4405f85de2a8c48c8b3918c6320c5e0805f191e549c65744eb8c9e208a274cc8f18ea137620f8c98899f0ae41588900889b18d43178d588673008422680ab0929031e19c80c6896f0c1c764438da7fe0e3225acc85094631da24dc7730e550b9e34582c4815302a428082e688eb13a483f84391ac10f16358849b12f211d41e285d10b822e5c37e8dd104b60afc70f449b8d6253b439393750f8a1a2c35c910f0af60c945ad4499a70a128c2568bfe878b0f142e885c7193911d661088fe88e31ac43978689105511be32d856722d911560098e08871b352431a8afc85df0bbc55182ef0719114e6818cc7079233a221ece1d25ae52cc704843d16211106158873d0dfa1f3c3d193b0887b48d465b441da3da4fbc9f6922525ad0ebe8f684f71922286415f8b8886d70ebc1b543fd8c6a24da1fdc0131622004c70d8c3b196e3abc5d5434d869a461a1f6c6891cd50d2e1a589e0879f3d8c1cb838f23950efe197863b1f210ebe15982b717810dae54582b115450c56356831485db0bb41b58e04841b15b4900820c873f307c64d82bf17250e668158fa2871b0ae446643738dda2e221b5c62b0c623562169c2d31ae213dc4a74355a9da2e62193d2d7095e4fba189cdf71b86357497f8d9c85ff17444fa42f58dde39a44818beb00c62a320d7d1fb035d0bce267846f0e0e1b8a177c2bb056e2462176c62d0c56351a175cfe307264752129d3172402094a162c6b31eb90af631b865d0c21094e355820d262d08be6e18df71b3a127c117424d9b3612b46fa424ba7263732117ce1b1aba36742c08e08841b))))) (q (q (q (ReplayFast.packedGroup 6 0x6e432380d30db621bc0d6880911460b9417e93ee80eb1bc40628043229206cc3288bcb060e169423c404180be06e48a481070bd2396c0be82fb04de191c03a8041271643020d8c327175901d64518a21292a127435686b11a1e3cdc8828513036212bc5d68b4f11da01d45eb41b19a3a31dc50e8d9b27de18b4982417d81a6017c72d801305f606e4323817d008219dc86041ad90f21ea443787bf138227649d889ec82fb1b6c43788090f7e0c5c9dd81e525de3b3c0bcc8790f5221bc3df8b89182a4ec4648410780be452432386d30c9617fc2bb834506660a54a1b93bb0ca207d4009405f80be3c2c06892f9053a004c07093490c72150c34094b681c31aac2b185650631017ea16805e814731dc56b8951169235fa02fc6d3008a191402f8003067a0a743f94063895e3b3a02fc0d30da60114046801326920c5c19e805f16e62d3c25786db10de20247678b8880bf034c3698045011a004c9a4833d020e0c5c02f820d0aa6158437886030d7a1b5c437887510da21e4404878b0f6a1ea403180e1014612bc55b8c512a1a3c8a070d1ed01c1028e046806308ee140422c8461086a1a5434b80a30d5e1b2c325866502f209fc0e08cab1e462c120bccb9f175a07042cf85a102fa0d8440c876880c74fbc0314107999a27b44d588b31382276450e89fd0a021af437782bf095e0eb4766820124c9017e9e886d710de21e43df88090f521b4c20e8a2100be018c0708501078903864678f231235018e56b8f2318ed017e51488b3244a2872022c05f00c60384083804502f201e2022c0ed071a041c0d681b1008903b60768d5f120506c697388a2808b011437793750d161af416281b714e901165948a8d0d7a06dc02241ad871a22bc6bd815f984e0c745cc4107800616341c68a47116628344e089d90a061af437793750b7a41e403c85d108de2962070c01301c205e408384ef28e2228a083cccd020e1bbc0af41798b7a41e42f185d90bbe009c2378e0682bf0e349ba868b0d7a2d8459d88e9173215f453a4107871a33346138bc31652240c5f58a8d0bb215f435e869126e903861c68013199a1ac44d589ed148e22cc50689c113b2140c35e82bf0dde4dd441585bd20f2175c52c846f004d034e2de8f0300f1018e02f847701a6018c001881f0c320a7426186ad0d42098413186511c9a0dd43f984970e0a03d407040ed85660ad4467406391461ac4666801329ca4d2478183170b7a048c08386ef02be05e45b08b3b11d229d403182371bd618d41e386fd01da1e7410841798dde004c30186bd04b61b5c9ba886f10da21e43df87b50f5206b42ad82ab055a09fc9f98763263e07b47918178835b4fdc15f81798c6a31920afc9c10b6253b2083c5bd199a2764594890317d62a3431a806329da397473081d103d638aa069c05f01b25084a38407d8c6e05e202fc0d3296606b402f826304c21aac35689911aba2c442a78063020e38241ab86b302be367419281b10c32056c05d807d01aa0c4c117902717961e4c15e88871c3906c616692d7204a3924890415f9c121acc6ae8b110c6a2644a5981ad25ce036496b8cb725d63e246fb410781a6357458886350a9e370c0d6805f04c21aac0838d9d0d6a057ca59861902b602ec3918df682bf26446ae8b1100c618d452d854f175652cc16692d7196e4c1470e863f22b6162c0e68e151c920704817410780be1aac35681b1069a07ec14994e281a7057c30c80d50006034c02f8107136e41e2083c15f0c3202ec08380d31146101437783dd071a17320afc0d3020e0e349e8815f114608e42ec8347184e50f44bf4239943a291c4598a0d21ce28a20d5c5bd034617820afc8a3059a33349e882d106364dd2083c0d300be1ab497380d9199a4bac083819927a20e3482b815f0bc61b5c9ba886f0d221bbc41c8c2720362faa0afc8b3145208e44ec41078d5a1262069c05f04c6098435581ab020e000c14e849b1c9a194c9a4858b01a61c140cd80e0820f017c0d593d104c6098435586a1199a0b3400994e526923c0c31c83171c9a16f409194b7078e0bd48ad857504ae08b436b841d10de21e440487a9114628840af856d0c1e186c0838fb316462b8217ac3c7062e33349e888a314421b54437886d10f21efc40487b50f52057c51088a3083a16c430d82f5078b11847d98c09190a38d45c042f5a8c636445fe906316e50b969689114835706c4973801280bf3c5c02f4181a6ea0714989405f80be09bc82e81ab103e03540c0807d059a4b5c4c88d5d16220d5c031902483034b5c16694b31a3606b48ad818104ae146c2268f190dfa1e8c1fd41aba0ba09bc03e80bb00be207c06a80131dce06040098ccd27a2228c1c681ab0c6e196c6fc92e503ca08a417285ed29ba3f2c1e242e5999a066492e85bd05e906ae45184050dde0e3466693d10d6206ac39e82d10f9e0b920c0d3490c72527489e8180880b27646138bfd165250e460443c58db24424437880907890f764788549115e1634a1c8efc83571ac436c886f101206ac39e83c58dde1a4c22d8bfc8577196c6fc92e50452496c2da41ab8df606ac15d82b312050f0645984f714610d5e70492ab16210bd69e882cd14421b5443787bf25de395c9fc82f526e90c6e3778edf13b2309c0db8a8c85cb12d418d834708e23c8c2a842d1a7f24fb49f7841d22d6) (ReplayFast.packedGroup 6 0x2b8217ec5710da617f40278cbd044e3aa217acf4b0fc63cf2168c987149e2d246f641fb8c6627b40db87e31bae31244898e41192907b653a910b0dae21e43d4886f107227043f1938f11c606245c641e1966e297c3f189ae823f155c80340ed8ae203b449180ed00f2013c42980030de217642e085bd0ae21c54a1d85ad06124134064910b038a047c0f0950881db013c00180ed0d1a1af49e88369137a2dcc13a8b130db621bc40482f508b503b697381fb0dae21bc07686250dd60b4437d88090d6607b414e8619115602ec17e8eb1182a10e45fe42fd92a252844b5411d903e550c30c40eda5ce1b5c43a878b10de07ec0768003023a29544c68ba512da0bf470c94a318690bf6772943b0c9a17b412d8e0e823b07ec08e86f90df61b5c43788090d6607b41838eb1182a0bf45fe4307901225444b582fda9420bd605d8618823b1b5c43781fb023a0bd488282d085eb1acc3158d9b049a2ea46ee83411871047607682551dca047495640ed83f603b415ec68b0d121af453a8b9311d215244e0863309fa0ffa076d2e701da0af2168d37520662544a858d7e857b07ec82682bc858b06dc06442bd8dae21bc36986b3220a4dd48248ad7231e29d4546834115d10a36283944084ef18cc9ba41fb809e09d400141e1aa7a047a0a6c30d029907766f689f51b21057e32d941880c70c8c031404f8016013c6a48045a85a013c005815f008a01040ee86b1194625fc1688de882bf0104005804f01c90116022804105890116a16804f001635ec005804f03fa002c02781dd008a36cc0af916b124618dc37887891b110776a16862d008a0af40ee804f001625fc6138b991b6637a40c484a725f50776020804f00261bc4310800b184e291c5cc8e0711061e246fe83470ba637e20d2c1a510cd011602082c5057a0774a16804f001607ec02281e1154e41620fdc00b009e218c02281e18082002c027863d01ca4fe40fe93dd046a503410c828d04520d542de8e6f148d07760ee950103ba1b4c00582fd0b7a41e42b381fb03550776a1682770c6a1be415e804f0082002c17a93f9059a25fc17e81dd0fa221c45cc8f8b241d077616d82d9031208d4519940d03ba07841468f9e85fb002c020804f057a1be413b897f27f22e64a078de885eb013c0058afc84ef50b4316804f001609dc0228e070e261a1a022c6d3008909de37c82bd009e0104005827717321af436b93f9184e0fbc6e642e78bbe2742168d3f909f2309a13bc621009e002c47082770d7a1b5c43788790f7e1ea49d888f8858b50b400942bd8082002c0278ca2855b0c9422f405f8d621f3c3e8805f0e79013ea16804e84cf159c13342ab8c620c94074404f809e0c3402780410299013e156804f055617645b086bd0dae21bc43c87bf0f522d8402080130da6011415e8bea855b013c0208c64809f0ab4281804f0556176402080130da623a435e86d710de21e43df87a9008a240c15ec63d27610ab631882ab0bb203a418b8325055a4414a7642ad96e62ca4377937527a20364333404f8082013c1558631055a1af42ec804126ea1bbc5e142ad80822cea155ca0d055617440208013001616f452c82bb20f10aae155850311650aae31889c1019253b2074c6b101d21a2c344888c8387070c4334293896218c472c832107d909de1fe88c4817b02ec05e425b8b8a517211cc1b913bd08be2f6846e81c318c43158d5a8083038400580410b7a41e403c89230cb64d02020c7ef25ce01020f6c9771d62307a020c22f0472056c82b8a070016186405d804103da2d846a08d5b127e2fac35e84ad292650f20f6c63103da27d4192824d162628f405e886f131108e60ad9057140e002c5cc897f1c0e37a46c486bd292612b4a1e8c26845f0384271829d0c324e7473e40418082084635e8b728403375c173937481c3281c07041fb86f243cc13b41ed93ea53bc35e8b9283670c941908cd683630de425d945282fb0c942c1411f934217044d14107836e2152070c6d30c32034402240dd9ce6197c7d040d38a1a005406e92f481931bbc4ec40c7a7da2eb41b18b9e811b44548a581cf231101d6079811e80bf1a24782400b80be01d40058f0b00be002c070941b0192384c99a8e4d011a1274369835e811b002c02f801319b20794709864701a61b6c43787bf1012031c977400b80be034c005915b011a1ab435086ab04be194ca0d834d0f76041c3698003036212740d68a21095e125c5a78bd701c6156a0bcc1891675041e005915b011a097c88580d30daa21bc404805f0d56506c1a686530006191c0d680c784ba05e2046c05f001609bc0be826b020e017c005826f02fa456c71f808d285a031c0d684af169e33fc4fe8bd7110631420d6cbfd18ee364450e888316e505f600184e3251e1192063c26b018e041e14a8012818f017c13780d326921b6c43787bf1012023406383370ac209bc09181b30ca1031e021864711464eeca1682fd03ca4bba046d3490086191c046853b018d002e02f800b28361aac2b185650ca209ba005c05f001601d6001829d117101064518bfd1a3a254450e8d9b0dde0ad496d400b80be50b40098f030ac2041c2f48123037207e43698571059a01040be8075008606c41348d0f07d23f448a591150676002a0bec04100be452408385e90da6004c09180750c2a09a41f482cd00be)) (q (ReplayFast.packedGroup 6 0x6627281308013006402a800900d60da4008406b8de2006400e801f24b22f2c1a44009803201540358d09001208c411186090cd21512004c1530dfe007428f8009046608b426c8527027e2eb426f822705e20a9c07f8b1504f21382004c51f02a61a8c34d86f1003a18241c4858f0b760d6c1bd830b001200442cb82cd045604fc17180f30a8a149c99681c680d7006402a8153039a16f400c805504b6147c04e89c500d60d0a04ec01900aa07342de825b0a3e1a8c34d86f103ae4cac1108597013a1364293925900122eb415385b70b2a09543de81e7155d075e0e6801900aa15140eb89fc84b71bfc38093b280d716f4351869b037e075c29085b700d615120e6c3670032015412d8199085a17ac5a7801900aa007c0e6851f05c233fa1b4c00305990d0e58a89c503822f3a12dc36919d20304495825b06850da634d86ff0be21b7c21681170dc10d9e378800300250d0e09d86a327120d047604313898a0c4a179c0d906860bca1b2c70f1b510d8631791c086bf0a8471b4357854253fa162c6c505890d3636283478bd63b8a1a1c6ad24e90d0631f81eb0b150cfe02e840f26210cf68c9915d03aa3f8a199c2b720a909de1bb90f280fb01f478580ec83db19cc33840ed82b2004a03ec0ed03da0aec03e85670d9a1bc4967407d8d9a111c03e41ed8cb64b946fc863707ae09dc11481ed0bda0cca0f6c41903d903b60768df90cb60cee1148ed9239903b62b8818701d90cce34f84470ca903b62b392e50cb637e411485ed066618dc28680df0ee23af493681150caa1d2434f80ed08e50cce286925b0b761a7c627846d029e3d4a15dc5ed0575092e1258db284f7189435992090e520c5c3c6827a848310dc120432789d6000a18ec33d01810c6e0db89be863317142ab85a086271b1c372430d8b4e0e0a184d26d1d2a0b2a059c48f0165076696f92c5090210540ec8e24860f0c1c121823b15250c1e569823718e50c061c78fde85fb1c3c90c4209802a082217ace8707263a42168c2d10846109457842d1a1322b12162c5e70dc10996323903881e3099407842c383ca487a160c62f10f6470215ec46725821612152c5ed00f9086e8c2821a851b1acc6c042778d9a3e6a132c44704ca136a133c6b309fe171a11ecd5d064a36720d9c1b3244d06be0d78df3047a341a12dc12b17a9094e2748e1484831acc3d7423fa8a222820a1c1430c3d01f6972860b00f907ee33087f883db1bc413341dd8c7a42f483083430d5219ac90240d38de25332036c06d01a506b6191832118a5061e01181ad29be061a0dac5c30347159c0d141ad82b2008c00980d10a8506962b3866122d901be287806f067d061e01181a5055e061a0d2c18702b2004c01181972462094c8e6418782b2004c31d86f100461b4c49441598fde008a0a6c6410e2a1cda076c14f26fe1492051c1dd1aa1017e31983fe804715c4011892301da053401186b3220a028c02f86bd0dae21bc43c87bf0f52061c31581590e79061e61c945526a9017e076814d220a028c01180130c061acc5d489c111d22ca45c4862b048604ac27b86fd00be11ec16f82d926ea08043d1818702e6103434781b7036a51ba051c02301da2cec35e80a282b30f041d79378814732d44f6891b192218ac27b8a7e8047008c02780ed002618ec2de8f590cb6159c0fd402381da004c051802303e637e2011c0ed029a442c36b886f01da004c378804f0146485c0fc8665004606b40f688790f5221b43da910b01da05640d28b9f24e2261a0d2c8790f5221b43da886f0f7e03b40098603034a0e1c43c87a910ea1e2c437877701da013c1f291ed05860afc1b3818913b20b7c209825a82b305646f641ed90f21ea443787cd10121ddc0fc8b93171223a40c482db05be2f345c0836916524fbc589812b05821f541808ecf06ca145c15241ad809e03b43598cab1236324464d855716761f348858bc326ba5114642843906d206b2011c6d301da004c378804f0146485c88586d710f21ea443a878b10de20240fc83e50ae217f401381ed004608fc5cf898724e237b211fc04f01da004c43c87a910da1ed443787bf0de2485c0fc86650c06056411f81a585b20b6c04b8189034a240a11fc8790f5221d43c591ed057e06244ec82df202a096a0acc39f147a51a460f4023942a21e43d488770f3621bc3bb8b93171227044748b29096206249f0812b0a7e0b7c0ac85170a32090401141ed995627b459d8c9128da018c64293d70359028e02780ed002618ec05181ed0cb6159c2f681fb8cee08fa0f6c0ed199a07b488586d710f21ea443a878b10de20e433280ed0026180c50a81fb051a09dc57a8b051356233c44981c104b6062497083cb05be105c161824110790a3665589ed0fc62a920d2d203268a51a40d241ed81da013c1468012814703b400980a31bf207840f68ccd03ca0af450a86d710de1efc0fd9203151a09de3199413058a21aa0fdc373209229d20f6c0ed199a03b483b8c91154a0af4376827683c3159c389856a8147442c36b886f1072202443a878b05fa078443c87a903da028c1688b048147285440480ed009e07ec55b8ae91356018ca368307014507ee41c94130fc603220f6d10b0dae21bc41c880910ea1e2c0f681e1a21603b402781e106120bd40fd4309952e2a3c54e899700c651b45498307a7ae) (q (ReplayFast.packedGroup 6 0x10248ac914f07520eac8ab838d22823e643368a390dce197403c8a3a821300048aa806b01e604848a7810902ee0f7209cc3eb2059048604e914d000a0eac7d580950eb20f72084c0a722a600141c3924f001e1ce4084845d1f55042608280f3813a45340539153000a434407983ab01ee453c003908a801f4b1496f836d001e039a079d0d1013a453400283871f560344028902d05e200aa028c09908ca0f941fa9151080e012e07d842a8057026401293670e764c94033880507ca0d9a000c0a722a600141c3804b0282000484580f71f56025401590d11d6a03cc3bf402b861600060258141014e454c04e914d000a0e1c0bf847d00563eac02892df0242039c8688001100500ae0258141013a453400283870756453c01583ac8097029c8a9809d229a001402590d101ea422c09080eb00a311f41c3810900a2453c1d4915682434b7c8f883dc80a3025420585350e721fec40b80510862177c2594109812a05fc92781d91e01012e053809d229a00140259153211611f40c185350a260e1c09083ab076e453c249915703b2287c40b84b30ff6177c3f0404b8132102c05391530a6a02748a68005070e03dc7d5810908560f94165902d00ae4d9c02587388213026407dc7ff01e74ca4058d40321e902760539153000a0e1c04e91550a6a102c07990d10162422c07b8fab265e20fc3a181410eca013430240b1881614d423e81a101321d5c3b688010f0a10ac05891dc81e70f7404e9155014e454c07a908b23e2492c39f932f01d704147d5409d81d6434408280eb21a203d48458fab265e1ce496f81cb013a42a2075c317014e0014075908b01ee494c1de40eb81e60bac079804d000a03ac7d580a722a614f404c838701b214bc23b93f300b21dac8a787650ece0ec41bc84330966455c3328a3481e705c40539153028220943be93250dd240b40b080f3215103ae07180a70306011e0238120814f00142618109021a03ec8688fab2116029c8a783a7229a03ac294915481d74cbc3a187650e7e1d4c04c85390816477430280b182820132053c0fb21160424868810d1f561fc4240915507a6001202cd24d033d00ae04c853903b21dec8ee4005875e02c402c800507b200aa002c005229a01361f2846507e240b2015c3af01f6422c05384c519c200148a6847700560bdc17c402b81b20ebc23b810d1f5600148a6802b0122013439d87510e72016424e901d01760ca421b845b100e2044075914f0c1645440b290a903e20ecc8a78477093a3bbc8aa93590fea04e435b81a70b4616ca0b2c7ab25be198c3c886c326b103ae1d7810d1f5600148a6802b0122013439c80a703b20e5202cc3af021a3eac0538005229a050402c80bf205901661e2814103063bbc0b08165215203ac02c816f1a12043404c8fab265e1ce439f8753031e10843d640eb9caa1d3a053c3af000a453406c84d7021204348688fab014e19941ec802b012201343a1876506921f848aa40a7800a45341d780d9021a3eac015810921a2024407d908b09ae11dc24e901d01760f6402687390e764b7c3a880eb0fb6003c05383d50ae23a0419683e508b61e4c43b920f035d0f661d78005078a45321eac6010bc2455a1d7c0d9075e44348a943af875e14ac1d786d322a600148a6847710fa1c441cb8e011f564cbc39c873f258a4b7c3aa819f0966453c29e848f21a2422c9f9819d02ba42a21d7c6d322aa0ebc1ea8e011f550f568aa91530a6a454c8aa8477000a4534015839d07aa434425980f5102e422c96f83ec87ab14dc407940a875f454c002914d075e3eac1ce83b2875f00148a680f7211611f41cb8ce0800b0ebc002915307fe453c1c78ce108fe422c07a90d10a7a33c21d7c0d9000a042486880fb211604347d584d707fe453c3f88481072b4f8c8aa43438c7e17c43869242800b0ffc8a78477000a04347d5810901f60d0c86840b182124342002c47707fe453c8a980b11f560ebc1f283d92496001486883fb07a90016204839505461ffc9879329000a0db21d7c3ff229e0e5406c8351060a45441d79365205a1f9c9ce82cb02c21d4c8688141215205bc41240b180860152057c0b1015e0c0c77785a887ff010c1ff4405812201646dd94070b5645621ffc303247d0ff601e812087f70574001819c87df03dc7d5438987b20e2492590d107db4fcc1eec1cb21510f5e07a90d087ab42a407a93f321150be68a782f90c1645421e2c39b078304347d543af872a11149b343ad820a43421c6c40d044e45621c4c47f0fe10d262438349229d0dde203915086e711fc1b4c0f721150d9e3409150869311dc24483438fe2422a185c0f521150016002940a86030f941f5925b22a10bc60a0814505d702b4854402f805e43d2171c2a123110b863868e3883c708ec0db81e2854f3cec2bd421f8d8a1b7a10ac4a11cfd04b63519149054e091c09d88990d4e1a8c34d86a50c8e096c19b81eb2712139c096821f248a165a096c6f10452147c0fc875d042a00442a281cf025a08cc304412d8c9a19a48bb8683145a04b44ea42a78d46398c37882470c8e08743fb83d50eba07ac2cb42798a0a1dba12fcf192759096e2c587010d5d079e7368a5a83af0e1c001825f059a4b5c0e6c2eb07420c020e3c3870b163fcc2b18eb8826335c4699831f19d103ce3bf92f3013b4fcc035c4770a55) (ReplayFast.packedGroup 6 0x4b5c24681cc8117193404480028023013403383df0c7e1c4ca4b8010811318fc2f994dc80a71c4c326863f0d0501361a180530a0e019c31f87130e161de435286a30d4e04b412d94290099020e041944b0be21c4c34e8ee0810718fc0418113022a054c14840838e2618fc044915b0016525c92185f31a16020c1e781eb03990226005819b010b50b496b408386fe049c187858a81031afc6e1406b8016342a033c7130ac215aa02cc4bf0409015e2f884bc80a3074488c404d8c821002025ccb71bee06244c840478d661d1c7a487931c61010e0c5809b05bd00fe03c88428067070400040318d924672017c439042d00ae386887c804b181c000401b8542000200cc64f0486215a007c2d325ee0eac1a283b50d563a649868402801b0a7400e801b0ad1001e0508149003100162f582e0800309c40128007229a003c8a78001211603dc7d5800d0816455407a848f07c5000606280e3005642a40bb802f00663eac01d90d1001e453c003914d004a0014000853300aa0ec48ab804d013200fc8168031028a0b5a01fc03b00aa0ec492b929108ca132c0b485bf136e09aa019c025008d00be003914d000a0004777803f22aa151c02681051f5600bc019902c807f00ac854802522a647c4925873f01d6001c997914c80674a4490c846480570014056400f86b6001c012800500023bbc015800f205a00fc9488033211602ac07b80f502d2132c17e83bd07a900ce012915308fe003c8168007229a4d5c02c90a880570014232902d001f00948a98007229a0e2c00280010a661024026808f001a10ac7d587ff01ee4c3c3d2908a800f00cc8a7802522a60014204838f000e1ffc3fd932900864544015902d26ce3eac07b81052116434423f8171001d00ae1fa8464800f00cc8a7804b004a454c1c78409000214cc0038fab012a00ac215915107ca0f6a003c033229e00948a980f7020a422c00390d0809700948a9838f08120014182915100861ffc0158fab007a041419790d1059604e4151402b800214cc04a802b027210aa021c02522a60e3c00280010a664c3c994936508fe0dcc8458fab01ea4d9c8688051205900ce02180331f55010e021902d060200be012915307424d9c3a187650e764c9404480010a6610ac017838d2281010e012915300663eac04a83a101f600aa019c04306e100ae0028465004a454c0008533012a0e840154025806600941ff914c804b0094019810d1f560034205840722aa4eac8a84033800204347d58533229e009408c8409012a00348a6846900660f940254033801a453404a8005000214cc1658351205a0c149b391510e860fac9f4402589a20002006c005000214cc026932f27e21812002c0010a660504002902d02c6058486890a902de00948a68099031e1dfc994932f1f5600340869152801b0004002902d006600948a6816321a20584854816f0a66050404c818f0efe4ca49978fab0f0a1d94987877b072e00348a78373033d0036006925b08560f9c8a8400d881a101c8ac9151046608b47b2914b2272180c0064033804a4534002902d02c643440b090a902de000429981410132063c3c287650ef60f94019915323d20e5c151842b229e10348ac8233045a452c89c800d0c064962019c025229a0014816816321a20584854816f000214cc0a08099031e1dfc994932f07810096002902d02c643440b090a902de050400085330132063c3bf9329004a00cc7d58119016100ce012914f08120014816816321a200042998141013204348a9838f0105009601294091f550096002902d02c643440b090a902de000429981410132063c3bf9329004a02c2015c3e507ea0ddc215402586060014816816321a20584854816f000214cc0a08099031e1d4c01f838707460e848ab915308d202bc2028020800b0504019914d00d63eac00290d1005604641818992800b01ac019914d00860504000815d21520c2c05281771f56022402b800522ae009496f808101ce10242038477229e45441d4860a804b3eac01280890e8a1ce4402806726ce45441f283870742046418291530fda182a040c1770f59001601283a3000a0f941f5836680d70eb40008033229a01ac0869153028214cc0c182050102453c1c7840901070da40b891dd08fe003c3bd4081875607241fe406b8116065c86840338066022404583ad1f5500ce0199153021a050405f8faa806701ac845803307de42a40008533073a4d9c39f8753272e0f5a019c06b21160504019914f07160fc4018800507dd00ce0ae90d100d6422c0558031028200042998eef01020f94033874b0ea6063c0ba817322aa452c24780b3016a0a2c06791db025e02e4019408182ba43440188141000214cc1f880670e8a1d2c3d58753031e02140b9914b24b608ac11991511c8e0f42035c06b08ee11f4298915480d70504035874b0dd101ae0a080010a66492c3a993f323ba42a40ae90d0800b4d9c04480828003029c8a980f30a7a434407a908b014e454c04e914d000a00048a7847f00d60edc1c48faa80d7422c053915300020014079853d07864342000c005013a453407980a722a614f4868808100024554035812081030e1c0408409083610841c6914f22820ea41d591571f323eac9c3873b0e824c943d9802f049207bc81640f3813a4534053800501e603d48458109081a)))) (q (q (ReplayFast.packedGroup 6 0x3a42e8824d2a6103ce07680c91ed2379c4378879064a1efc3d48ad716e618f438d40a381c2061c2b890790145038628e8022815b008c936804301da056464d8c7713ea17042e88cab045e32d2021c159030e3194011851d01e603b4301818701924074070910b16c235447b4886f10da21e43da87a917d61efc37782b1057e4d148319203015a010c0e182d881c303b4117818701c203e4076822f203a061c5a3910529da2d8207cc187170903ce0c38d4081930324075d42d030d032606480b3019203ac07980f91aa213ec07d886f032630ba07dd33124da36e207cc0c900fa03cc064863303f215c449180f9062e03ec43788390af638ec3488a0d051a010423140fb8db61b5c24e927b1e164f4207cd103019103ce07580c91a8237b403e8df5084a532c67840eb819209f484240db81be133453640c9809207e423180db285a008c0768187019203e4075865b1bf208a48e686a1054a3b6206dd42d203a18cc0fc85710da6008c07680fb01e603fc06485670cb637e48e681ab045228fc06d854301d2041c10040ff82b21b4c15b8cdf01da407431981f90ae2061c0648567033206ac0d68f271b2503ee0ac80eb030e03e415b8c9b02b231942e889f518ed03e62e8901d0c6608040db8a3d084e2832079c0ed045e03260ac901d0c66061c07980c9200a378410040c982b2061c079910b203a18cc2b881b701920602079c6330ae20adc07985c1200a06dc2dc40f38ae232546378c5d13ce27d2075c159203a18cc0fc8a590bb206dc0c38201056e482c64b89f518c1039ea168022800f036425c80dd088e157407c80fb01ba15749bf950124da03ac6728137000e040407f80e706060d4c079804f04a206ba073c199059a0bd48f681cc800f1574340926d01d6339407c819d01ba15749bf926d026e540423b8a4b01ce47b485891a721b646a48d29071207a14dc208800681f7124c127849481f3339429640eb81b212e407540f781ba000a079c4b9088e541462740eb8612199a06ec44701d60a0a00fc01f0c7a15bc0fa80dc81d751c419884470fbe11aa073c2cd044a0b2c115821a81bb0f6c30e40d78aae171402f40cf8abe35541238d6e817f035c6e14099a8661a5404c405380a62032034c6010bfa196c03440bd81b24b9c72d8012816b3c2c3f780128167540401140b193fa342411d91ce815f04ac2e740ad8d662192055c1430e39029e31884ff064a02f413740198c46172400c40a580520dba050c4af1e4d027626394ce813313fc15640978c2601ea04ac273030d024e2798f2a81231bbc2e5408f9e160d72045c4f307750026378800907c102261509448810f06d42f040839e16061a040c6ff025901fe16682e280ef04ac60f402f90121f3401740678bca068a030c257233500ce303803280bb17cc043405b85424be202cc70d0bd618dc32d867f1f51015e15082f280a70c8c946404587ca0112026d4cb009d012650381588077179c10f401180160042014c5f122dd004601d85f10052179461e80110106016412940298106004401d8029040a179461e84bf070500a6008804d00ce00a41ef8407035100a601d85f10016014c0268067009219d401482c704620372014c08300a600ec024867500ee013403383df001617c400891991fe247cc030805b22c60754896888f00524b72024c00b007617c4008804d0106019c31f87130cca14cc341822300920174044808100fe01848f9909500ae47aa044d163012a015c84a915e8103020484a912d21da07440148091111e4b72040c533010243a404a80568103024429980570e9a479a02ec049009a18fc02980670e9a3fc2024c04d0e26020c0088e5f00a61994299805d00923e547fa8061013210bc1f583e71eee0b2c7f3404980ce013401d85f100160b1c389863f0d06088c008804922ca0744897404980760134389863f0d06088c0338c3d0be2002c16380810a6601840244081a2d2074489840498be20b1c229804900ba19949b7820b0ec21d5c29186570792357202dc2292306016c9948f25225901de03b8f95012e3f2203bc0930122435a030c08302ea05ec0bf90a12532420a02bd32f07360182029c01101060814086811704e100ee31f8f60802314c403b80530e26004431f9243001600ec0338221044e015c1118a5b264e055201dc5f3068200ec02a40778c7e1c4c92185f300ee00f402a858b007712fc01d86ab148638a203bc7130c7e1a0c026806707be456c11890cf00ae490c2f9800b14b601ac03b854103d901de2f9863f00ca071c3dd838f01b9014e128863f0e260864116868280231c4c008863f1f010046029804d00220944326800b01163f3c04480c100ee1c4c31f867d0bca385403383df010619942998081090e123c0938e290b15020632680010b3643748da91f50c2e017404c807b207e0fac49e8185085d004632687130c7e19f42f28089070601dc00580111f9e38546858dc306c6389c28285411b3a12848db40778c9a014c005801101163f3c389863f0cfa179470a80890a260134041848b1a16153c03b80811b86023c2a08e26811f385468583630aaa14146ce821509423b2c40981311012097203bc0830e2601dc389863f0cfa0224047810b10d20d02047c225097e1794047814b01f2075c137408f810612fc14a804d1c52046c06a82691f2e) (q (ReplayFast.packedGroup 6 0x191c029822926da3e02029c5f100a6004c02c80110be6017c0f3810f05f5017e00990fd221a019452d40598be617c402b80c100be19ec02c405f802217c42f980c10372015c165938d0a223a9202cc2cb2181015e066856304ca19446344053800617cca1d4049a85a03b431b86f1285a122c011403f9b3a37dc4c8808b187500de427923e802b328c91e8c76801b00540064031858a1c149bb40198056377c14b8a31171200ac6ef801919d60a8485180f88057002c6e6802b00923242015c00b1b9a1b4c00c8ceb007e35cca6580b2803300ac6e68019070e000c648803f1ae600c4a808b88806300ac6e68a310032377c2f180310db621bc41c838704e61af404a8017004634d4a7792a91ae600dc574402b8032002c6ef401980321b141a3805309a600aa029c0190d8a014c150836480a70064306802b9bba10a46e4401b898a0c4c01585fa8033006402983870bf6015c00d8b8880af373414c8c9100b20d5c6b94053803237346ea8a3100621c3400d8b891c7a510c93f901d1b4235cc35f836300a63c8200dca311baa0704139809080333754518838700323774386863f0be24a2c1e693b31712368415e85ae803328c46ea84291b92134c71e829f171232440e080191bb6048c00d40318062377c25784b1095235cc6e48aa71b4100c624e829f192200c46e680591ae600ee15092c8806300c46b984ab094237241af8da0806328c424e829f192200c45c480571b4212946e4870f0022055c01d8ddd12d6375412182b9040e3052018c49d1c7a1b2414d80311b921b8c25584a50dfe1c1c6b980f11b410166518803f00b6016201fc06f00be377c0758d350c620c9407080a1181636846758dd5045e376ca17803e80b3017c4b582b900de1acc0738ddf052e01645c490ab1bb60d342ac86251baa1cf42e28267108a064469a859f19d61934939405980be0a5c5c480591baa0704048c2a1004901be228905100de03ac6ef406f88a202a4705901c80bf114402f8ddf00de02a4041905080df017c6ef806f01d634d2037cddd00be377c2e8862b064a03fc074405fa20a377451885d50c5611440378ddb00be25ac05482b92026064442c8ceb2426193c15090a31ba9017e6ee8a310baa01bc6ed8559048603ec31582cf00be1bec60a820f15d20a9c42087a926f20a5c143405f9bba28c42ea806f1bb6156407d80ff04f6017c574406f9bba03ec378863b012225ac38f8dc9085201bc67540ff85623052037c63b077e01bc3d040919bba28c4121862b0d66140460a8091171238f48048dc881f737745188243205218ac359829717124ebc60a40f98066375207bc29d0049027606e80f703a6036404e40f78256037497380d92a024b5c166809d0a5642fa023c2b5008d034e15982c0815b03dc00340898e1e134c04440578d8e015a051c6b31e2101f60fb806d84c209ba010c6450de2513c49440178ae21b4c05680210332108c2b880ad0da60564076806d002e008c0c38007003e3a2c0cc85d7004218c418b8c0b0c7a434c60f86d710de21e43df87a900fa32549d88b8c80fb1b4c0ac80ed00da005c011850d0146034a036c0210c6203240118017015a061c0368aab0642302c576807d05a101b601080c9015a108c55b40218192061c56480ad0ae21b4c0cc8023002e01b401186d3015a005c0ac81870ae2001c076801f1d1603e4258814f26fe18f45e581bb0c22187432681e50042047c63280fb17c649945ad40fb802e008c28680ed01a6056436980a2804331545ed926516a5007e2258449003e01b401040f982b2005c2eb81870ae21b4c00390d30dae21d43c58d2116ae03e4a368a0281f3056401180ed002e061c369850d01a634e4051c07d0e31005e0c380171a82061c00b8d7f015a1e6480e85710c62009c050c5d70141005e05680a3002e27d42ec85d713f9005e05681871992028c19185d7095a1b6c437801710f21ea480e8f270f7e18840c380c915920fcc5b040a3802e02b40c380c9014632e45a880f917b2220c4ff40f98962061c5a8920f10f21ea443687b510de1efc35e80ed0c06345407c8d1901e62f6207ccdf90ba62f62051c0f90bae028a07cc0ad0ae2009a051c017203a028c1494017815a061c0ac801702a2061c0ac8c650ae227d42eb8026802f02b40ac86d319be40740c38c59002e35fc62286310bae3c9a056c0ad01f203ec0c3815918ca05640708c7681f3061c07680f9004503ee0ac8043015a061c076802301922a5462a81dd18f6319c93b89f4815b008c056818701da03e60ee80db004503ce1589203268a32043c740ad8086061c05685d901e608fc5008ea710de20240c385d9203a1ac412280f905621cf42bc8e7713fd03e60c385d9138d03ce2e885d90b824074358863101e603846bf933110de03e4a11873c81f30ac44e440f3941e18c480e80ed0da61ac419280f313960ac437e88730f462ddc2568dc12406523c6d240f38dde3022070c6bb282e128c21d40ad8086028c80e81870d624f4436b886f101202b411f80e10dde4d2c5b08d1d1a5239dc21b83f881c3061c5f540ad8c6203a49ba83252845028e0c382b101f62e12021c0ed008602b407080f3014608bc07c8b9316e60bfc5d440f98ae2248c07c82b101f72ff44fa8c1e81f315c449186bd203a18c407c942326e903e680e8631064a) (ReplayFast.packedGroup 6 0x1a415d804300724fe40118015211a18f40fc85670b1e180c308925b0b6a16f436b88790f5221b43da886f0f7e00547038c27194603cc5cc40438ace08a433094d08073002c00a942d27f200342b386d31eae008e32680228027004c0064023802e00547038c271946248ca4982b10fa5007e57e83611c0d004e2b381f303f50036005942d016a0034009801500d209d4027400d817a01e400a8de91b1212b436d88770f3621bc3e68809019a25fc00c94a1017602ac72d8db30026010c261829d001a438409e9400802f00540058a46802b50b400a801701d600e4076801f0045005e00a857100c601248308022802b00e4a1680ed002e008c3788edb168e0114075942d02b2020c596801513b5020e022942d007203b431e80eb16c21af436b886f10f21efc2424045a85a008c00b8159008a023427f808305560ac407080950dad0236022942d004600e407680170de23b6c5a3942d02b231dc15886b101ca21c4a6c8018808b50b4011803901da005c3788edb0ae2023458c8bf9008a2722046d42d0046005c04680950dae1af4594409581a2065c284816710de02dc053408da85a020e011803901da005c3788edb168d01be1c0860b25c900be27884ad005d00e6031806f0192061c01c406f80de14cca16801680df039c57a80830073039c01c80639e16039a01cc57100921424268819701dd00562ec857104e61af404a804902b203b400b802300721424a2086d710de21e441c87a900de036c0f48583011a02641928399002a018c16c40999b260c1c16c8c76811b09cc9f783251a9501be2b885d90d7a0254139804902b2005c01180ed0dae21bc41c87bf10da1ed443c87a9007218f4037814104e60b348e68259011a4454893828104d2038c268819720ce046c89290cd013e0edc0b884572241023613993ef01d218c40be40398d7a176413981590046005c28480ed28821b5c43c87a910da1ed443788090f7e20e404a81b72996473413180390c7a02349f780e901e20262074cbeb27623192046c63d04e6473435582590d7a1b5c43687b5059a09fc0e7808d0cee4622046d1cd04c609a4074403984e6473412c82cd04ae4fdc13f81bf03a2073c0468fc504d200e4088828e808b262443782730046005c024809517d6202441c804500de2ff4053809904c603c605d80e9827e52fa037c4c724d5011647d85d105cd010ea168043008a066c01180b2808b010c037802300920204074804516b103a6973802a80df010c0118de90086012426180e900de0a7400680231b12008c2568019026e42dc4bf812b184d03a601182cf0165010e0cb81951e1603a40248043194503a60ca8f0b0092065c021801324da060c07b80fd0d7a03e407887d110e203a436b40f98562344c60f40f7832a3c2c02481970086130c009818326d221e43d480f1056e0ac457e93f90c7a0b7416689d1046a469c088949b067903c69fc82da81d316f40d281c4806709cc0198e1481630364036858880e702c4039850f196e0344785816b175604942e78c3a810b32dc4c88a5b0d660064a5984f701d2141ca208e1d0c56021498240e99322006465b804b187604ac2e7942d17550336a1680cc81cb084436b40cd80160122031c23704862b12024c6d3004e000c03480230bae005c03180490c02061c066834f01ca46cc0cb80d1051e43ac7848fef2256473414291d125c60b540ef8223232d03960d9802681c31af459d4063804e01a42eb80030032033463b84af00c61e4c43b883516750336034802301be01a400b80230a1253dca2f406980d2000c00986d3010e038406680b30a1a037c936854b27a2127436b886f0f7e2e64072818325f6309a072c8cb02cd033607080030da6004c04380cd173103860018ca280d3000c651800300261b4c0438b9900d203369fc86bd0dae21e43d48afd1e46291a034cb6500061b4c0098087016603445cc93f907960b340c187eb069e36243698027095e352418f91d100d2174c61340b380562e62043c5bd010d02c60c18ed68153109401340a38646009a040c0d9294d01be0118ca2805709cc0118ca304e6008c0158a471106309a015c2730046004c03785bd010225fc02789230ace37e432d8cbd1bd200ac0c48bcd1b6608a4965408184e6008c6fe406f8d7a09cc01186d710f21ea403780e527f20b62037c6bd04e6008c36b886f0f7e004c5238dfd0486381c6fc81e52406309a035c1c101ed01961ac85dc804f01ac01380650e1e0a8426986e30d8a33fa032d42d0006314404080270d8a0d1c037806519f61acc4fe8b4f1a12090c31593af17ad0196040806526ee009a050ce750f52028a037c06f203902060358cfe80ff1acc319833280d7163ca1689fd169e0704a168091004d01964fe8065004e1c043848eb71a12000c035824318a101ae0328647000650b45d68cfb0d661924310806b19922f5c9d684f5003101ae0018c5080cb01940018c51156e18dc68289fd00d633ec5eb802729d60d3467f406f8076009a032c00300c901ae00187090e02009c85a806584ae02c4a168003004e2eb403f402780d6342ca16802680af014c02b405f8dda13dc39e405994b606dc7044057a4220ba42c385630ca1014e8778057285a014a02bc05901024d241fb83f503da11e2029c5f31e120164040864700a619ec747805680a7))) (q (ReplayFast.packedGroup 6 0x5e14e80118022013401a80170056007c0274023825600b200fc2b9001a03243dc87cf285a02cc9bc8064802f3c2c022804f007200fc014901d056202cc00880d1297e04949aa87bf0f9e0b6401184ff002e041400f4029859a02cc008812d001a012401480d1001a012c35a8289002e4b34054404b85621bbc07e90a7103500fe16680b3002200340108073005302f412b825e804300a401a4011808a012c785804b00320044010828901de0394064800d01f21d1c3c98035005610e40958ab3025e110c01f809328ca0f1c0c1831701ce12748f4404b803200440108289001a02cc02580f901ca00e408f802a8097004401082890096013c80e800d011a02cc06482b110361cac999818301a2059c09293550071012e1668edb055e4f7c00440218c86015a008c04f00420334025850700221c4c144801300ca016411b8035019200343b88029014e487a025c01300ba026402780cd203a003401a80650d6a1cf419987cf271e0294025405da03a013c066800d002600d403286b5046e01746fc801903ca1bb490f915b00b101760328013203a013c01080cd01da017407780c901ad017601a86b500260034a27805d00561f3c02f801880bb513c02e806501ee4e3a014c4f3003100860108065002600ac02480350d6a013c11b800d01920114804804100220164109402180ca0124009803509fe0084077804f0192029403f40218c7e030401486530b390036010800d0c6a004a006c00d0091014e3188048804300340758049009a003e318862701de00540298f02801b042c0078033001a03bc312801500e60212007c00d01de18cc009400d82160044006928f000650b400c804f0056012c01c80af00890036123800d02420c74014814d1d0500360758067001a188401080cf02020c740078f1324b2427a006c621001a0054314810b00ae004a085c0eb0099019e008804c801b03ac026801100ba135c665800d041a01bca16800300ce02cc0918117059a03b48ae91d50382042c04a400d8c420032075c62d0092188431580ef0c46005409a800d81d6003209ac6650241003617d800d0ca103ae2b0826503ea04d206ed2d91b7102b601c808f853a002a035c6b50069018e7c9811121c5001e06e803b2a02000c05980c9007604c407780dd00061acc93693d7154e03e40728007015a03ac03586fd01e61ea40318f23011d04d610e83f50c39001e098803b01b6001c05a413181b2080a097c6b5005904b6046812f0c6204b4077412f8a1e0122046c4ef00321434022804f011a1bb401a806500261ad40528332811b0234052cf0b0165023604680190dda143427780a5006a02dc3fe40a589de0064376850d014a0a243848f0b088200e2096c6350c5a004c052804c811b0114158804e810718940428014805b13cc0164023810602341218022824f01640094121802618bc026411f825603f2003c033000d046e08780648233010428a804280f313c427a8078822f0d0c0324027874a009a089c391004d04461c98026821f176c013410d8852009a085c363004d04262528026820f12ac013410585623202080c343018103fe2e481e281fb1bbca3540fba85a02ca07cc02b09ee006207bc003009503ce211802680d7023403c865900d503c6020804f0cb200aa019c2550e2a190c34182550c8654ea005c00b006503be0058e0880e7002c03940858016021202cc00b00b100fe005803e813b002c04e40bf801602fa067c00b019d012e005804a81db002c70a40eb80164cfa074c00b0635039e005823c81cb002c26740e380160bba070c00b035d036e00582ec819b002c1b540c9801652ca05ec00b0a3502de0059488816b002c57d40b380164b5a053c00b264d0266005917c812b002c5bf408f80163262046c00b18c5020e0058d5880f3002c69f406b801624f2034c00b16e101960058a5a80c7002c579404f801632da026c00b1c3901260058d5c808b002c61d40438016370a020c00b1bed00e60058baa806b002c6ce402f801629ca015c00b1321008e0058a0a803f002c50d40178016366200ac00b1c35004e0058b10801b191419b93468017002c00b8015001a37f4a4f886d0f6a309c0098f0b17320704a348025053a4fe2009d42d0016003400b8015173237f4035802a801b007c027800b002a50b4034800d00461ab4284801303624a648f092f88047473401140138016004c00f8015285a01a400684d1011d008e00f804e801b002c009801f001a0054a168069004608bc0f483790082013c0fe94cb239a407487992a30b7a0d52011c01f00160054a168069009a002c00a801f285a1b4c032901d211a01a4006804f004637e432d85ed0675008e00f80410026002c00a81e903fa4a8c884401f8026002c00a942d00d2003400b86d30102008c017806526d221bc43a87cd0e6200d40de864d25ca007a01ad01d078e00641258474805f002ca16802f002a01a413a92d3016500be298802380160054a168069001a18ec36583790cc2490200fc923003d004e0058015285a01a41c3800d0de2005c0098023010204d401c8c27173237a46c4898910de1f3401a8019005e1f54095897e806b1f3440484ad07ca180c00a80190a2e00bc76794a112fe00d4095832a8073002c00a942d00d2004c006815f1c0d008e0208013802600340058015285a) (q (ReplayFast.packedGroup 6 0x17d400784d504ae4fb4303849f0002032c8e2400f80120b14382949c800f00140078c29117209ac1a58006801f0024002834325c6095c9fb80171f85001e004800506860072002c0090076002497193f9001e043c9f780a3000e4fb4008839f0212407473b880d0f0238ec9fb8809105e201c40e800d02a6007c8d991b10dba0014324922d002647b2002c00900362e7c002800f003b00441cf80f3021a356a009c109002200dc00c801d027a004a00fc00925c64fe4007810f27de028c00393ed00220e7c084901d1cee20343c08e3b27ee213c404882f100e207400d8b9f0d8a00340a98209069e2124164864921e6007c8f681f10032042400880138156004a00fc00901a248b436e8074800f002400793f900220e7c00393ef020e028c00f84c523620e144248111236d007e004800f000e4fbc008839f020e00342628fd880370024007858f003617ec38694150012003c9fc92e3002200ec9f686bf073e04242c780c70aae043c80e93ef014610dc22c880d0f021e1c3c5857f004e074418c401b80124b8c9fc800f021e00ec18993ef018e028c8dc92c12365003e00493f925c600441cf800f0bde17dc5cf801b27da001c80e80250382007c5948b3b17521bbc158853d0141007e00485ef173e181c260801f044e471c1ba8036803f00242f78b9f25c600940e084c10bee463459d82431751006e0048011073e00ec9f7849f09aa003c2f78b9f25c64be404891ed038205e40ce90e0801f002478393ed00220e7c007803b09aa4fbc24f91c4801f002400790a3173d005e11d94c8802302240044003801209c406a80030d8e1314a0a870504d61ab435582610a5a12440ff83390b160dec00d40038012016c13880c5027a02ec01d800d000650b4166852b002600448d480159452145451e401185ca088c00840138a56000ca1693ef23da4fb41cf8107112a145485c8809025620bc29f8bc280233f4488a81db2311003600683e8801f4fe42e292e2801b0a84004400b80ee4dea004c00b0262004402480ef0c6200240158033008203e400680e50d660324022800b000e010c395881d26ba0062004c00b299603bc08d800d0026002c003800900320464295801100f200a400780ef285a005c16680e123ae4794321860b061a17f401082a92206011400a831705624822009c00b000e002400c8119002201e4376800d001e03bc35980b5285a007c05f80e30e4e010c3e3843f0026120a010c0c90012005c00880ef0d66003402980f080130044010871300161414006942d059a0024752801f000e005c0078023089202e41be90bb01b201ec83a9043029200aa011d2f100150086008800b29f200b2008c00b000e004400c81190a560204007800d285a036419a8017059a0df48eb401382120102008c02100260044324800b0102142c0038023280a01c40584021801a0082011c00f002e178430091d88027002c00384c90a621532008c013001a038c07c800b010203bc06c92f104f20c5c01780150022142c011402f8016036419a8081000e021c1be802f0e2607842fe8bd2805f003c00680bd0c020182011c64106221002009c02f0046004c00c80170016001c08c852b001a037ca16807d059a029c8bf40138046004c00c40238472002a009c00b000e046429580130102005c007800d041a01bc8eb8021a85a0b32009c63b0de20034494400f8046004c005800f01be14340368147201e003c0059103001a005ca1682cd006608e49bf80e10042044c01a402180420634881803d01be01b40a392a502820d6c228867b02223f147e88f7f01361cb408a81030a4a018c7c28fe102e2027c19f875f018500d60059103007a04447f24033801e00bea7c800a8047002c00780df03f20ee400fc00b1d7a037c286926b022a025c0b6400f808a007c024802b001e002c00c813b0139003e00f8023005e003406480ef0d66003c0058017285a0b340048adf01e100be00f802d8052003407280db01f2002c0169501016500b600680c901de1acc05b922e805300340274023803e00ac0098049024e003402780ef0d664414109823700c9007e00f804480431a9c26c941100a9007e00b942d007200ac00680e501de1acc04180f901fa04ac00c4017801a03ea008c5e124110036973800b80ca002c00685c901da00442ea802301dd003600680350d6a019400b8013004200a4005400d80160044001800d003e3cd4024815b084e010200fc01f007201940478010801b007c01c8065002e004c00580ef001a03fc076400d802e049c07780350d6a019400580130476008400680c9008a0acc10780150ace0b0c00b812701de1934010800d0ff2039c92440298192034c02240238006126c40f401780ca0044503800b0022008c19380ef0baa005c01a804901ce13fc01a8011001a0a743f780c9008a011c0154023815a004200bc06b002e0034022802b006a032415a802900460062014c011008a005c01582b5019203e4001800d078e09d4020872b103a006401a8011008a000c006808b26ba02ec021829d006e0dd4136832f0629005e3f780108017013400b80650022000c0198a0704d6194c0778259019200a405f800b005a0472005c00d01da002c2e28069012a00bc0748240805b17b413b40298022000c2618619103e04741ba930901ea4a7200fca070021) (ReplayFast.packedGroup 3 0x482a10266006497c800f001a0004008852d2352000c0038005033a04ec86d800b2161003e0018024801700240008011001e13148d385370015000e00480112146000a007c01503820372002c009000a49a4008852d00020b348d492f90012131400091a7002249a40ce90db0a6e2e4a002c0110a5a000400291a9001b0b34003c1290011000600481290001001683e8b92800350b40048005006200240008007000a0d0c9718b9f001a095c1138037185202441818050801b4b8c00086071cd90006004803b27de00141a192e300220e7c00688b9290a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37764 : (runProg 6 (evenMask 217) (s37764,get4 s37764 0) p37764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h40 h63 h64 h76 h82 h84 h87 h90 h93 h94 h104 h109 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37764 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,Z6880,(R u1 Z5 1)⟩,⟨Z1080,(R Z5139 u84 84),Z1080,Z1080⟩,⟨(R Z1974 u104 104),(R Z5553 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2718 u84 84),Z5858,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z306 7),Z3874,Z7182,(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R Z5228 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z5622,Z2207,Z2207⟩,⟨(R Z2927 u104 104),Z6128,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4977 u93 93),(R Z7503 u82 82),(R u76 Z580 76)⟩,⟨Z1680,Z5304,Z1680,Z1680⟩,⟨(R u62 Z2367 62),Z5702,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3197 126),(R Z6456 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z725 7),Z5047,Z7665,(R u7 Z725 7)⟩,⟨(R Z1815 u67 67),(R (R Z5480 u63 63) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2585,Z5774,Z2585,Z2585⟩,⟨Z3472,Z6742,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3737,Z6940,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5160 u84 84),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u40 Z2038 40),(R Z5572 u93 93),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2772,Z5890,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u84 84),Z7300,(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5244,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2244,Z5640,Z2244,Z2244⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4993,(R Z7531 u82 82),(R u76 Z597 76)⟩,⟨Z1724,(R Z5426 u93 93),Z1724,Z1724⟩,⟨Z2423,Z5718,Z2423,Z2423⟩,⟨Z3321,Z6512,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R Z5067 u84 84),Z7722,(R u1 Z814 1)⟩,⟨(R u40 Z1836 40),Z5503,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2637,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2637,Z2637⟩,⟨Z3522,(R Z6799 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R Z6995 u28 28),(R u65 Z68 65)⟩,⟨Z1199,(R Z5179 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2100 57),Z5589,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z2812 126),Z5996,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4928,Z7368,(R Z462 u12 12)⟩,⟨Z1556,Z5263,Z1556,Z1556⟩,⟨Z2276,Z5657,Z2276,Z2276⟩,⟨(R u57 Z3033 57),Z6288,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z5012,(R Z7578 u28 28),Z652⟩,⟨Z1752,Z5445,Z1752,Z1752⟩,⟨Z2481,(R (R Z5737 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3357,Z6588,Z3357,Z3357⟩⟩,⟨⟨Z926,(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7757 u28 28),Z926⟩,⟨Z1868,(R Z5519 u93 93),Z1868,Z1868⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3593,Z6828,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z259,Z3835,Z7073,Z259⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z5605,Z2162,Z2162⟩,⟨(R u87 Z2864 87),Z6051,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u90 Z486 90),Z4960,(R Z7449 u28 28),(R u90 Z486 90)⟩,⟨Z1637,(R (R Z5284 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2306,(R (R Z5679 u63 63) u127 127),Z2306,Z2306⟩,⟨(R Z3119 u122 122),(R Z6368 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z683,(R Z5029 u109 109),Z7610,Z683⟩,⟨Z1771,(R (R Z5463 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u121 Z2538 121),Z5755,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3422,Z6668,Z3422,Z3422⟩⟩,⟨⟨Z989,(R (R Z5119 u84 84) u109 109),Z7786,Z989⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5536 u93 93),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2685,Z5838,Z2685,Z2685⟩,⟨Z3642,Z6850,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z6894,(R u1 Z13 1)⟩,⟨Z1088,(R Z5145 u84 84),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2729,(R (R Z5862 u63 63) u127 127),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z335 7),Z3878,(R Z7209 u82 82),(R u7 Z335 7)⟩,⟨Z1379,(R Z5232 u93 93),Z1379,Z1379⟩,⟨Z2222,(R Z5626 u109 109),Z2222,Z2222⟩,⟨(R u57 Z2938 57),Z6168,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4981,(R (R Z7512 u28 28) u82 82),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),(R (R Z5706 u63 63) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3207 126),Z6469,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z774,Z5051,(R Z7688 u28 28),Z774⟩,⟨(R u40 Z1819 40),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2610 u82 82) u122 122),(R (R Z5778 u63 63) u127 127),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3491,Z6758,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R Z6953 u82 82),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u40 Z2047 40),(R Z5577 u93 93),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u62 Z2781 62),Z5942,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4914 u84 84),(R Z7322 u28 28),(R u1 Z405 1)⟩,⟨Z1464,Z5248,Z1464,Z1464⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z605,Z4999,(R Z7540 u82 82),Z605⟩,⟨Z1734,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1734,Z1734⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R Z5724 u63 63) u127 127),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3326,(R Z6536 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z827 1),(R Z5071 u84 84),(R Z7738 u28 28),(R u1 Z827 1)⟩,⟨Z1847,(R (R Z5507 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2647,Z5799,Z2647,Z2647⟩,⟨Z3531,Z6807,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3801,Z7010,Z160⟩,⟨(R Z1205 u23 23),(R Z5183 u84 84),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2117 121),Z5593,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2818 126),Z6007,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4933,Z7386,(R u90 Z472 90)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5267 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u76 Z2281 76),(R (R Z5662 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3048 121),Z6308,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z5016,Z7586,Z657⟩,⟨Z1756,Z5450,Z1756,Z1756⟩,⟨Z2493,(R (R Z5742 u63 63) u127 127),Z2493,Z2493⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5105 u84 84) u93 93),(R Z7767 u28 28),(R (R Z942 u3 3) u23 23)⟩,⟨Z1879,(R (R Z5524 u93 93) u109 109),Z1879,Z1879⟩,⟨Z2673,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2673,Z2673⟩,⟨Z3610,Z6832,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z270,Z3841,(R Z7089 u82 82),Z270⟩,⟨(R u90 Z1317 90),(R Z5214 u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2177,(R Z5609 u109 109),Z2177,Z2177⟩,⟨(R u40 Z2888 40),Z6067,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4965 u63 63) u127 127),Z7461,(R (R Z517 u3 3) u12 12)⟩,⟨Z1652,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1652,Z1652⟩,⟨Z2316,(R Z5685 u109 109),Z2316,Z2316⟩,⟨Z3124,(R Z6400 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z702 u94 94),(R Z5034 u109 109),Z7617,(R Z702 u94 94)⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z5759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3428,Z6708,Z3428,Z3428⟩⟩,⟨⟨Z1041,(R Z5123 u84 84),Z7799,Z1041⟩,⟨(R u40 Z1926 40),(R Z5540 u93 93),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2695,(R (R Z5842 u63 63) u127 127),Z2695,Z2695⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z6920,(R u1 Z17 1)⟩,⟨Z1100,(R Z5150 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1992 7),(R (R Z5563 u93 93) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,Z5866,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z339 7),Z4195,Z7232,(R u7 Z339 7)⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2236,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2236,Z2236⟩,⟨(R u57 Z2942 57),Z6184,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4985,(R Z7518 u82 82),(R u76 Z589 76)⟩,⟨(R u65 Z1703 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2396 u109 109),Z5710,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 Z3303 126),Z6484,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z782,(R (R Z5056 u63 63) u127 127),Z7699,Z782⟩,⟨(R u40 Z1824 40),Z5492,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2619,(R (R Z5782 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3501,(R Z6783 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z6965,(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u40 Z2055 40),(R Z5581 u93 93),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u62 Z2789 62),Z5964,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4919 u84 84),(R Z7353 u28 28),(R u65 Z422 65)⟩,⟨(R u62 Z1504 62),Z5254,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2259,(R (R Z5649 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6260,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z621,Z5003,(R Z7551 u82 82),Z621⟩,⟨Z1740,Z5434,Z1740,Z1740⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z5729 u109 109),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3335,(R Z6556 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u84 84),(R Z7744 u28 28),(R u65 Z856 65)⟩,⟨Z1854,(R Z5511 u93 93),Z1854,Z1854⟩,⟨Z2660,Z5805,Z2660,Z2660⟩,⟨Z3547,Z6812,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3823,Z7026,(R (R Z166 u3 3) u12 12)⟩,⟨(R u87 Z1212 87),(R Z5187 u84 84),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2136,(R (R Z5597 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2828,Z6024,Z2828,Z2828⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4952 u93 93),(R Z7413 u28 28),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1608,Z5273,Z1608,Z1608⟩,⟨(R u76 Z2286 76),Z5666,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3069 u127 127),Z6328,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,(R (R Z5020 u63 63) u127 127),(R Z7591 u28 28),Z663⟩,⟨Z1760,Z5454,Z1760,Z1760⟩,⟨(R Z2504 u104 104),(R (R Z5746 u63 63) u127 127),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3384,Z6620,Z3384,Z3384⟩⟩,⟨⟨Z973,(R (R Z5109 u84 84) u93 93),Z7774,Z973⟩,⟨Z1894,(R Z5528 u93 93),Z1894,Z1894⟩,⟨Z2677,(R Z5829 u109 109),Z2677,Z2677⟩,⟨Z3616,(R Z6839 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z292,Z3860,(R Z7128 u28 28),Z292⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5219,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5613,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2905,Z6088,Z2905,Z2905⟩⟩,⟨⟨(R u76 Z529 76),(R Z4969 u93 93),Z7484,(R u76 Z529 76)⟩,⟨(R Z1656 u94 94),Z5295,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2351 62),(R (R Z5692 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6416,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5038,Z7628,(R u7 Z710 7)⟩,⟨(R Z1790 u3 3),Z5471,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2560,(R Z5766 u109 109),Z2560,Z2560⟩,⟨Z3445,Z6716,Z3445,Z3445⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5128 u84 84),Z7817,(R Z1049 u23 23)⟩,⟨(R u40 Z1937 40),(R Z5544 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2703,(R (R Z5849 u63 63) u127 127),Z2703,Z2703⟩,⟨Z3663,Z6863,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z6926,(R u65 Z23 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5154 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),(R Z5568 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2766,(R (R Z5870 u63 63) u127 127),Z2766,Z2766⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4707 u63 63) u127 127),Z7263,(R u40 (R u7 Z343 7) 40)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨Z2240,Z5636,Z2240,Z2240⟩,⟨(R u57 Z2948 57),Z6200,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4989,(R (R Z7524 u28 28) u82 82),(R u76 Z593 76)⟩,⟨Z1717,(R Z5421 u93 93),Z1717,Z1717⟩,⟨Z2405,Z5714,Z2405,Z2405⟩,⟨(R Z3315 u127 127),Z6497,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z800,(R Z5062 u84 84),Z7712,Z800⟩,⟨(R u40 Z1830 40),(R (R Z5498 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2631,Z5786,Z2631,Z2631⟩,⟨Z3515,(R Z6793 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,Z6986,(R u65 Z62 65)⟩,⟨Z1194,(R Z5175 u84 84),Z1194,Z1194⟩,⟨(R u57 Z2089 57),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2803 126),Z5980,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4924,(R Z7359 u28 28),(R u65 Z431 65)⟩,⟨(R u62 Z1516 62),Z5258,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2272 76),Z5653,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z3020 57),Z6271,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5008,(R Z7568 u28 28),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1746,Z5441,Z1746,Z1746⟩,⟨(R u40 Z2463 40),Z5733,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3351,Z6576,Z3351,Z3351⟩⟩,⟨⟨Z880,(R Z5097 u84 84),(R Z7752 u28 28),Z880⟩,⟨Z1864,(R Z5515 u93 93),Z1864,Z1864⟩,⟨Z2664,(R (R Z5810 u63 63) u127 127),Z2664,Z2664⟩,⟨Z3575,Z6821,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,Z7059,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨Z2157,Z5601,Z2157,Z2157⟩,⟨(R (R Z2850 u23 23) u63 63),Z6040,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4956,Z7438,(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5278,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2297,Z5673,Z2297,Z2297⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6352 u82 82),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z676,Z5024,(R Z7596 u28 28),Z676⟩,⟨Z1764,Z5458,Z1764,Z1764⟩,⟨(R u57 Z2512 57),Z5750,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3390,Z6644,Z3390,Z3390⟩⟩,⟨⟨Z980,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z7780,Z980⟩,⟨(R (R Z1918 u103 103) u109 109),(R Z5532 u93 93),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2681,(R Z5833 u109 109),Z2681,Z2681⟩,⟨Z3627,(R Z6844 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3864,Z7143,(R (R Z296 u69 69) u72 72)⟩,⟨Z1358,(R Z5224 u93 93),Z1358,Z1358⟩,⟨Z2193,(R Z5617 u109 109),Z2193,Z2193⟩,⟨Z2917,Z6108,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z575 76),(R Z4973 u93 93),(R Z7495 u82 82),(R u76 Z575 76)⟩,⟨(R u1 Z1666 1),Z5300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2360 62),Z5696,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 Z3192 62),Z6440,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z719 7),Z5042,(R Z7646 u28 28),(R u7 Z719 7)⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨Z2572,Z5770,Z2572,Z2572⟩,⟨Z3456,Z6725,Z3456,Z3456⟩⟩,⟨⟨Z1076,(R Z5135 u84 84),Z7839,Z1076⟩,⟨Z1969,(R Z5548 u93 93),Z1969,Z1969⟩,⟨(R Z2714 u84 84),Z5854,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3677,Z6871,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z6883,(R u1 Z6 1)⟩,⟨Z1082,(R Z5141 u84 84),Z1082,Z1082⟩,⟨Z1975,(R Z5555 u93 93),Z1975,Z1975⟩,⟨Z2719,(R (R Z5859 u63 63) u127 127),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),Z3875,Z7195,(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R Z5229 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,Z5623,Z2210,Z2210⟩,⟨(R Z2928 u104 104),Z6136,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7506 u82 82),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2368 62),Z5703,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z758,Z5048,Z7667,Z758⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5481 u109 109),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2586,Z5775,Z2586,Z2586⟩,⟨Z3473,(R Z6754 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R (R Z6949 u28 28) u82 82),Z35⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5161 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u40 Z2041 40),(R Z5573 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 Z2774 62),Z5918,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4910 u84 84),Z7301,(R u1 Z396 1)⟩,⟨Z1450,Z5245,Z1450,Z1450⟩,⟨Z2245,(R (R Z5642 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z2958 121),Z6232,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4994 u109 109),(R Z7533 u82 82),(R u76 Z598 76)⟩,⟨Z1726,(R Z5427 u93 93),Z1726,Z1726⟩,⟨(R Z2425 u63 63),Z5719,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3322,Z6524,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z817 1),(R Z5068 u84 84),Z7728,(R u1 Z817 1)⟩,⟨(R u40 Z1837 40),Z5504,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2642,Z5796,Z2642,Z2642⟩,⟨Z3524,(R Z6800 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z7002,(R u65 Z70 65)⟩,⟨Z1200,(R Z5180 u84 84),Z1200,Z1200⟩,⟨(R u57 Z2102 57),(R Z5590 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z2813 126),Z6000,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z463 u12 12) u26 26),Z4930,Z7375,(R (R Z463 u12 12) u26 26)⟩,⟨Z1559,Z5264,Z1559,Z1559⟩,⟨(R u76 Z2277 76),Z5659,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3034 57),Z6292,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R Z5013 u109 109),Z7581,Z653⟩,⟨Z1753,(R Z5446 u109 109),Z1753,Z1753⟩,⟨Z2486,Z5739,Z2486,Z2486⟩,⟨Z3359,Z6589,Z3359,Z3359⟩⟩,⟨⟨Z932,(R (R Z5102 u84 84) u93 93),(R Z7758 u28 28),Z932⟩,⟨(R Z1869 u104 104),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2669,(R (R Z5816 u63 63) u127 127),Z2669,Z2669⟩,⟨Z3595,(R Z6829 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3837,Z7075,Z267⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5211,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨(R (R Z2872 u103 103) u127 127),Z6052,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z493,Z4961,Z7454,Z493⟩,⟨Z1638,(R Z5288 u109 109),Z1638,Z1638⟩,⟨Z2308,(R Z5681 u109 109),Z2308,Z2308⟩,⟨(R Z3120 u122 122),(R Z6376 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z689,(R Z5030 u109 109),Z7612,Z689⟩,⟨Z1773,Z5464,Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z5756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3424,Z6672,Z3424,Z3424⟩⟩,⟨⟨(R Z992 u28 28),(R Z5120 u84 84),Z7792,(R Z992 u28 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z5537 u93 93),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨Z2686,Z5839,Z2686,Z2686⟩,⟨Z3644,Z6852,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z6895,(R u1 Z14 1)⟩,⟨Z1089,(R Z5146 u84 84),Z1089,Z1089⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5559 u93 93) u109 109),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2731,Z5863,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R Z7217 u28 28),(R u7 Z336 7)⟩,⟨Z1386,(R Z5233 u93 93),Z1386,Z1386⟩,⟨Z2224,(R Z5627 u109 109),Z2224,Z2224⟩,⟨(R u57 Z2939 57),Z6172,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4982,(R Z7513 u82 82),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),(R (R Z5309 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),(R (R Z5707 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6471,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z778,Z5052,(R Z7691 u28 28),Z778⟩,⟨Z1820,Z5488,Z1820,Z1820⟩,⟨(R (R Z2611 u82 82) u122 122),Z5779,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3495,Z6764,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z6955 u82 82),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5168 u84 84) u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u40 Z2052 40),(R Z5578 u93 93),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 Z2783 62),Z5955,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4916 u84 84),Z7326,(R u65 Z415 65)⟩,⟨Z1469,Z5251,Z1469,Z1469⟩,⟨Z2253,(R (R Z5646 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u121 Z2962 121),Z6248,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,Z5000,(R Z7544 u82 82),Z609⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5725 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3327,(R Z6545 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7739 u28 28),(R u65 Z851 65)⟩,⟨Z1848,(R (R Z5508 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2649,Z5800,Z2649,Z2649⟩,⟨Z3534,(R Z6808 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3803,Z7014,(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1206 u23 23),(R Z5184 u84 84),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u121 Z2119 121),Z5594,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2821,Z6008,Z2821,Z2821⟩⟩,⟨⟨Z473,Z4934,(R (R Z7401 u28 28) u82 82),Z473⟩,⟨(R (R Z1579 u23 23) u63 63),Z5268,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2282,Z5663,Z2282,Z2282⟩,⟨(R u121 Z3058 121),Z6316,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z659,Z5017,(R Z7588 u28 28),Z659⟩,⟨Z1757,Z5451,Z1757,Z1757⟩,⟨Z2499,Z5743,Z2499,Z2499⟩,⟨Z3376,Z6604,Z3376,Z3376⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5106 u84 84) u93 93),Z7769,(R (R Z943 u3 3) u23 23)⟩,⟨Z1885,(R Z5525 u93 93),Z1885,Z1885⟩,⟨Z2674,(R Z5824 u109 109),Z2674,Z2674⟩,⟨Z3613,Z6833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z271,Z3854,Z7101,Z271⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5215,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨(R u40 Z2894 40),Z6068,(R u40 Z2894 40),(R u40 Z2894 40)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4966 u93 93),Z7466,(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1653 u94 94),Z5292,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2318,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2318,Z2318⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6404,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5035 u63 63) u109 109) u127 127),Z7619,(R Z703 u94 94)⟩,⟨Z1782,Z5468,Z1782,Z1782⟩,⟨(R u121 Z2548 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3430,Z6712,Z3430,Z3430⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5125 u84 84),Z7800,(R Z1044 u23 23)⟩,⟨(R u40 Z1928 40),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2697,Z5844,Z2697,Z2697⟩,⟨Z3651,Z6859,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3718,(R Z6922 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z1102,(R Z5151 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1993 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2740,(R (R Z5867 u63 63) u127 127),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4251 u63 63) u127 127),Z7242,(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),Z5237,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2237,Z5632,Z2237,Z2237⟩,⟨(R u57 Z2943 57),Z6188,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4986,(R Z7520 u82 82),(R u76 Z590 76)⟩,⟨(R u65 Z1704 65),(R Z5418 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z5711,Z2401,Z2401⟩,⟨(R u126 Z3304 126),Z6488,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z5058 u84 84),Z7701,(R Z783 u12 12)⟩,⟨(R u40 Z1825 40),(R (R Z5493 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2620,Z5783,Z2620,Z2620⟩,⟨Z3503,Z6784,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z6976,(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5172 u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u40 Z2056 40),(R Z5582 u93 93),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u62 Z2790 62),Z5968,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7355 u28 28),(R u65 Z424 65)⟩,⟨(R u62 Z1509 62),Z5255,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2267 u12 12),Z5650,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6264,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z623,(R Z5004 u109 109),(R Z7553 u82 82),Z623⟩,⟨Z1741,Z5436,Z1741,Z1741⟩,⟨Z2454,(R Z5730 u109 109),Z2454,Z2454⟩,⟨Z3337,(R Z6560 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z859 u82 82),(R Z5093 u84 84),(R Z7746 u28 28),(R Z859 u82 82)⟩,⟨Z1858,(R Z5512 u93 93),Z1858,Z1858⟩,⟨Z2661,(R (R Z5806 u63 63) u127 127),Z2661,Z2661⟩,⟨Z3550,Z6814,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3824,Z7032,(R u76 Z182 76)⟩,⟨(R u87 Z1217 87),(R Z5188 u84 84),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2141,Z5598,Z2141,Z2141⟩,⟨Z2831,Z6028,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z479 76),Z4953,Z7417,(R u76 Z479 76)⟩,⟨Z1609,Z5274,Z1609,Z1609⟩,⟨(R u76 Z2287 76),Z5668,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3071,Z6336,Z3071,Z3071⟩⟩,⟨⟨Z664,(R Z5021 u109 109),(R Z7593 u28 28),Z664⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨(R Z2505 u104 104),Z5747,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3385,Z6628,Z3385,Z3385⟩⟩,⟨⟨Z974,(R (R Z5111 u84 84) u93 93),Z7776,Z974⟩,⟨Z1895,(R Z5529 u93 93),Z1895,Z1895⟩,⟨Z2678,(R Z5830 u109 109),Z2678,Z2678⟩,⟨Z3617,(R Z6840 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z293,Z3861,(R Z7131 u28 28),Z293⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z5614,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2909,Z6092,Z2909,Z2909⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4970 u93 93),(R Z7490 u82 82),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1658 u94 94),Z5296,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2354 62),Z5693,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3181 62),Z6420,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z713 7),Z5039,Z7634,(R u7 Z713 7)⟩,⟨(R Z1791 u3 3),(R (R Z5472 u63 63) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2561,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2561,Z2561⟩,⟨Z3446,(R Z6721 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u87 Z1053 87),(R Z5131 u84 84),Z7820,(R u87 Z1053 87)⟩,⟨Z1949,(R Z5545 u93 93),Z1949,Z1949⟩,⟨Z2704,Z5850,Z2704,Z2704⟩,⟨Z3665,Z6865,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3732,(R Z6936 u28 28),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),(R Z5155 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2032 40),(R Z5569 u93 93),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2767,(R (R Z5871 u63 63) u127 127),Z2767,Z2767⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4904 u84 84),Z7288,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u76 Z1430 76),Z5241,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2241,(R (R Z5637 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u121 Z2954 121),Z6208,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4990 u63 63) u127 127),(R (R Z7525 u28 28) u82 82),(R u76 Z594 76)⟩,⟨Z1718,(R (R Z5423 u93 93) u109 109),Z1718,Z1718⟩,⟨Z2406,Z5715,Z2406,Z2406⟩,⟨Z3317,Z6500,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z803 76),(R Z5063 u84 84),Z7716,(R u76 Z803 76)⟩,⟨(R u40 Z1831 40),Z5500,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2632,(R (R Z5787 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3517,(R Z6795 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,Z6988,(R u65 Z63 65)⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨(R u57 Z2091 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2806 126),Z5984,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,Z4925,Z7363,Z440⟩,⟨(R u62 Z1520 62),Z5259,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2273,Z5654,Z2273,Z2273⟩,⟨(R u57 Z3021 57),Z6272,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z5009,Z7569,(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1749,(R (R Z5442 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2467,Z5734,Z2467,Z2467⟩,⟨Z3352,Z6577,Z3352,Z3352⟩⟩,⟨⟨(R Z885 u26 26),(R Z5098 u84 84),(R Z7753 u28 28),(R Z885 u26 26)⟩,⟨(R Z1865 u104 104),(R Z5516 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2665,Z5811,Z2665,Z2665⟩,⟨Z3579,Z6823,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z7061,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z5602,Z2159,Z2159⟩,⟨Z2852,Z6044,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z483 90),Z4957,(R Z7444 u28 28),(R u90 Z483 90)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5279,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2299,Z5674,Z2299,Z2299⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6356 u82 82),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z678,Z5026,Z7599,Z678⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3412,Z6652,Z3412,Z3412⟩⟩,⟨⟨Z982,(R Z5116 u84 84),Z7783,Z982⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5533 u93 93),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2682,(R (R (R Z5834 u63 63) u109 109) u127 127),Z2682,Z2682⟩,⟨Z3632,(R Z6846 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3866,Z7149,(R (R Z297 u69 69) u72 72)⟩,⟨Z1359,(R Z5225 u93 93),Z1359,Z1359⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨Z2922,Z6112,Z2922,Z2922⟩⟩,⟨⟨(R u76 Z576 76),(R Z4974 u93 93),(R Z7497 u82 82),(R u76 Z576 76)⟩,⟨(R u1 Z1668 1),Z5301,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2362 62),(R (R Z5697 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3193 62),Z6444,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z720 7),Z5043,(R Z7649 u28 28),(R u7 Z720 7)⟩,⟨Z1805,Z5476,Z1805,Z1805⟩,⟨Z2581,Z5771,Z2581,Z2581⟩,⟨Z3469,Z6732,Z3469,Z3469⟩⟩,⟨⟨Z1077,(R Z5136 u84 84),Z1077,Z1077⟩,⟨(R Z1971 u104 104),(R Z5549 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2715 u84 84),Z5855,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3689,Z6872,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,(R Z6891 u28 28),(R u1 Z7 1)⟩,⟨Z1084,(R Z5142 u84 84),Z1084,Z1084⟩,⟨(R Z1976 u104 104),(R Z5556 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2723,Z5860,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z315 7),Z3876,Z7196,(R u7 Z315 7)⟩,⟨Z1368,(R Z5230 u93 93),Z1368,Z1368⟩,⟨Z2213,(R (R Z5624 u63 63) u127 127),Z2213,Z2213⟩,⟨(R Z2929 u104 104),Z6148,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u76 Z583 76),Z4979,(R Z7508 u82 82),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),(R (R Z5704 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3201 126),Z6464,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z761,Z5049,Z7674,Z761⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5482 u109 109),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2607 u122 122),Z5776,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3475,Z6755,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z6950 u82 82),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5162 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u40 Z2042 40),(R Z5574 u93 93),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u62 Z2777 62),Z5926,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4911 u84 84),(R (R Z7310 u28 28) u82 82),(R u1 Z398 1)⟩,⟨Z1459,(R (R Z5246 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2247,Z5643,Z2247,Z2247⟩,⟨(R u121 Z2959 121),Z6236,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,Z4995,(R Z7535 u82 82),Z599⟩,⟨Z1729,(R Z5428 u93 93),Z1729,Z1729⟩,⟨(R Z2426 u63 63),Z5722,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3323,Z6528,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),(R Z5069 u84 84),(R Z7735 u28 28),(R u1 Z823 1)⟩,⟨Z1842,(R (R Z5505 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2644,Z5797,Z2644,Z2644⟩,⟨Z3525,(R Z6802 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3786,Z7003,(R Z87 u82 82)⟩,⟨Z1201,(R Z5181 u84 84),Z1201,Z1201⟩,⟨Z2105,Z5591,Z2105,Z2105⟩,⟨(R u126 Z2815 126),Z6004,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4931,Z7377,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1565,Z5265,Z1565,Z1565⟩,⟨(R u76 Z2278 76),Z5660,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3046 121),Z6300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z5014,Z7582,Z654⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨Z2487,Z5740,Z2487,Z2487⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5103 u84 84) u93 93),(R Z7764 u28 28),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z1870 u104 104),(R Z5521 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2670,(R Z5819 u109 109),Z2670,Z2670⟩,⟨Z3596,Z6830,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z268,Z3839,Z7076,Z268⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R (R Z5607 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2878,Z6056,Z2878,Z2878⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4963,Z7455,(R (R Z514 u3 3) u12 12)⟩,⟨Z1640,(R Z5289 u109 109),Z1640,Z1640⟩,⟨Z2310,(R Z5683 u109 109),Z2310,Z2310⟩,⟨(R Z3121 u122 122),(R Z6380 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z696,(R Z5032 u109 109),Z7615,Z696⟩,⟨Z1776,(R Z5465 u109 109),Z1776,Z1776⟩,⟨(R u121 Z2542 121),Z5757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3425,Z6692,Z3425,Z3425⟩⟩,⟨⟨Z1023,(R Z5121 u84 84),Z7794,Z1023⟩,⟨Z1924,(R Z5538 u93 93),Z1924,Z1924⟩,⟨Z2693,Z5840,Z2693,Z2693⟩,⟨Z3645,Z6854,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z6907 u28 28),(R u1 Z15 1)⟩,⟨Z1092,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1092,Z1092⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5560 u93 93) u109 109),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2732,Z5864,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z337 7),Z3881,Z7221,(R u7 Z337 7)⟩,⟨Z1389,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1389,Z1389⟩,⟨Z2232,(R Z5628 u109 109),Z2232,Z2232⟩,⟨(R u57 Z2940 57),Z6176,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4983 u109 109),(R Z7515 u82 82),(R u76 Z587 76)⟩,⟨(R u65 Z1700 65),Z5310,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2393 126),Z5708,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3301 126),Z6472,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5053 u63 63) u127 127),(R Z7693 u28 28),(R Z779 u12 12)⟩,⟨Z1822,Z5489,Z1822,Z1822⟩,⟨(R (R Z2612 u82 82) u122 122),Z5780,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3498,(R Z6769 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R Z6961 u28 28),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5169 u84 84) u109 109),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u40 Z2053 40),(R Z5579 u93 93),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u62 Z2786 62),Z5956,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4917 u84 84),Z7337,(R u65 Z418 65)⟩,⟨Z1470,Z5252,Z1470,Z1470⟩,⟨Z2254,Z5647,Z2254,Z2254⟩,⟨(R u121 Z2963 121),Z6252,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R (R Z5001 u63 63) u127 127),(R Z7546 u82 82),Z615⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5726 u109 109),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3328,(R Z6547 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5088 u84 84) u93 93),(R Z7741 u28 28),(R u65 Z853 65)⟩,⟨Z1852,(R Z5509 u93 93),Z1852,Z1852⟩,⟨Z2651,(R (R Z5801 u63 63) u127 127),Z2651,Z2651⟩,⟨Z3545,Z6810,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3805,Z7016,(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1207 u23 23),(R Z5185 u84 84),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u121 Z2123 121),Z5595,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2825,Z6016,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z476 90),Z4935,(R Z7402 u82 82),(R u90 Z476 90)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5270,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u76 Z2283 76),(R Z5664 u109 109),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u121 Z3059 121),Z6325,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z660,Z5018,(R Z7589 u28 28),Z660⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨(R Z2501 u104 104),Z5744,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,Z6608,Z3378,Z3378⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5107 u84 84) u93 93) u109 109),Z7770,(R (R Z967 u67 67) u84 84)⟩,⟨Z1888,(R Z5526 u93 93),Z1888,Z1888⟩,⟨Z2675,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2675,Z2675⟩,⟨Z3614,Z6835,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z290,Z3858,Z7112,Z290⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5216,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5611,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u40 Z2897 40),Z6076,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4967 u93 93),Z7468,(R Z519 u3 3)⟩,⟨(R Z1654 u94 94),Z5293,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2320,Z5689,Z2320,Z2320⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6408,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z704 u94 94),Z5036,Z7620,(R Z704 u94 94)⟩,⟨(R Z1787 u3 3),Z5469,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2550 121),(R Z5761 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3441,Z6713,Z3441,Z3441⟩⟩,⟨⟨(R Z1046 u23 23),(R (R (R Z5126 u63 63) u84 84) u127 127),Z7806,(R Z1046 u23 23)⟩,⟨Z1931,(R Z5542 u93 93),Z1931,Z1931⟩,⟨Z2698,(R (R Z5846 u63 63) u127 127),Z2698,Z2698⟩,⟨Z3656,Z6860,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z6923,(R u65 Z21 65)⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2741,(R (R Z5868 u63 63) u127 127),Z2741,Z2741⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4603,(R Z7251 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5238,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2238,Z5633,Z2238,Z2238⟩,⟨(R u57 Z2945 57),Z6192,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4987,(R (R Z7522 u28 28) u82 82),(R u76 Z591 76)⟩,⟨Z1706,(R Z5419 u93 93),Z1706,Z1706⟩,⟨Z2402,Z5712,Z2402,Z2402⟩,⟨(R u126 Z3305 126),Z6492,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5059 u84 84) u93 93),Z7708,(R u76 Z796 76)⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨Z2623,Z5784,Z2623,Z2623⟩,⟨Z3505,Z6786,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z6978,(R u1 Z44 1)⟩,⟨Z1182,(R Z5173 u84 84),Z1182,Z1182⟩,⟨Z2083,(R (R (R Z5583 u63 63) u93 93) u127 127),Z2083,Z2083⟩,⟨(R u62 Z2792 62),Z5972,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4922,(R Z7356 u28 28),(R u65 Z427 65)⟩,⟨(R u62 Z1510 62),Z5256,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2269,(R (R Z5651 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6268,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,Z5005,(R Z7562 u82 82),Z625⟩,⟨Z1743,Z5437,Z1743,Z1743⟩,⟨(R u40 Z2459 40),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z868,(R Z5095 u84 84),(R Z7748 u28 28),Z868⟩,⟨Z1859,(R (R Z5513 u93 93) u109 109),Z1859,Z1859⟩,⟨Z2662,Z5808,Z2662,Z2662⟩,⟨Z3572,Z6816,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3825,Z7047,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1223,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1223,Z1223⟩,⟨Z2147,Z5599,Z2147,Z2147⟩,⟨(R Z2848 u23 23),Z6032,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4954,Z7428,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨(R u76 Z2288 76),Z5670,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3092 u64 64),Z6340,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z669,Z5022,(R Z7594 u28 28),Z669⟩,⟨Z1762,(R Z5456 u109 109),Z1762,Z1762⟩,⟨(R Z2506 u104 104),Z5748,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3386,Z6632,Z3386,Z3386⟩⟩,⟨⟨Z976,(R (R Z5112 u84 84) u93 93),Z7778,Z976⟩,⟨Z1897,(R Z5530 u93 93),Z1897,Z1897⟩,⟨Z2679,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2679,Z2679⟩,⟨Z3619,(R Z6841 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3862,Z7138,(R (R Z294 u69 69) u72 72)⟩,⟨Z1352,(R (R Z5221 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2188 u122 122),Z5615,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2911,Z6100,Z2911,Z2911⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4971 u93 93) u109 109),(R (R Z7491 u28 28) u82 82),(R u76 Z573 76)⟩,⟨Z1659,(R (R Z5297 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z5694,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3182 62),Z6424,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z714 7),Z5040,Z7637,(R u7 Z714 7)⟩,⟨Z1793,(R Z5473 u109 109),Z1793,Z1793⟩,⟨Z2563,Z5768,Z2563,Z2563⟩,⟨Z3447,Z6723,Z3447,Z3447⟩⟩,⟨⟨Z1056,(R Z5132 u84 84),Z7822,Z1056⟩,⟨Z1957,(R Z5546 u93 93),Z1957,Z1957⟩,⟨Z2706,(R (R Z5851 u63 63) u127 127),Z2706,Z2706⟩,⟨Z3670,Z6866,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,Z6937,(R u65 Z32 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u40 Z2035 40),(R Z5570 u93 93),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2769,(R (R Z5872 u63 63) u127 127),Z2769,Z2769⟩⟩,⟨⟨Z387,(R Z4906 u84 84),(R Z7297 u28 28),Z387⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5242,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4991,(R (R Z7529 u28 28) u82 82),(R u76 Z595 76)⟩,⟨Z1720,(R Z5424 u93 93),Z1720,Z1720⟩,⟨Z2408,(R (R Z5716 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3318,Z6504,Z3318,Z3318⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5064 u84 84),Z7719,(R (R Z808 u72 72) u79 79)⟩,⟨Z1833,Z5501,Z1833,Z1833⟩,⟨Z2634,(R (R Z5788 u63 63) u127 127),Z2634,Z2634⟩,⟨Z3519,(R (R Z6796 u28 28) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R Z6992 u28 28),(R u65 Z65 65)⟩,⟨Z1197,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1197,Z1197⟩,⟨(R u57 Z2093 57),Z5587,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2807 126),Z5988,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z458,Z4926,Z7364,Z458⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2274,(R Z5655 u109 109),Z2274,Z2274⟩,⟨(R u57 Z3022 57),Z6280,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5010,Z7572,(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1750,Z5443,Z1750,Z1750⟩,⟨(R u40 Z2472 40),Z5735,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3353,Z6579,Z3353,Z3353⟩⟩,⟨⟨Z887,(R Z5099 u84 84),(R Z7755 u28 28),Z887⟩,⟨(R Z1866 u104 104),(R Z5517 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,Z5812,Z2666,Z2666⟩,⟨Z3589,Z6825,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z7062,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5208 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2160,Z5603,Z2160,Z2160⟩,⟨(R u87 Z2855 87),(R Z6047 u82 82),(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨Z484,(R Z4958 u109 109),(R Z7446 u28 28),Z484⟩,⟨(R (R Z1631 u28 28) u64 64),Z5281,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2302,Z5676,Z2302,Z2302⟩,⟨Z3114,(R (R Z6364 u28 28) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z679,Z5027,Z7601,Z679⟩,⟨Z1766,Z5461,Z1766,Z1766⟩,⟨(R u57 Z2521 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3413,Z6660,Z3413,Z3413⟩⟩,⟨⟨Z983,(R Z5117 u84 84),Z7784,Z983⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5534 u93 93) u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2683,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2683,Z2683⟩,⟨Z3633,(R Z6847 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3868,Z7159,(R Z298 u69 69)⟩,⟨Z1361,(R Z5226 u93 93),Z1361,Z1361⟩,⟨Z2196,Z5619,Z2196,Z2196⟩,⟨(R Z2925 u104 104),Z6120,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4975 u93 93),(R Z7499 u82 82),(R u76 Z577 76)⟩,⟨(R u1 Z1672 1),(R (R Z5302 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2364 62),Z5700,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6448,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z5044,Z7654,(R u7 Z722 7)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5478,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2582,Z5772,Z2582,Z2582⟩,⟨Z3470,Z6733,Z3470,Z3470⟩⟩,⟨⟨Z1078,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1078,Z1078⟩,⟨(R Z1972 u104 104),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2716 u84 84),(R (R Z5856 u63 63) u127 127),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3690,Z6873,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z6892,(R u1 Z12 1)⟩,⟨Z1086,(R Z5144 u84 84),Z1086,Z1086⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5557 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2726,(R (R Z5861 u63 63) u127 127),Z2726,Z2726⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),Z3877,(R (R Z7205 u28 28) u82 82),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1373,(R Z5231 u93 93),Z1373,Z1373⟩,⟨Z2220,(R Z5625 u109 109),Z2220,Z2220⟩,⟨(R Z2930 u104 104),Z6160,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u76 Z584 76),Z4980,(R Z7511 u82 82),(R u76 Z584 76)⟩,⟨(R u65 Z1694 65),Z5307,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z5705,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3202 126),Z6468,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z772,(R (R Z5050 u63 63) u127 127),Z7677,Z772⟩,⟨Z1818,(R Z5486 u109 109),Z1818,Z1818⟩,⟨(R (R Z2608 u82 82) u122 122),Z5777,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3489,Z6756,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R Z6951 u82 82),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5163 u84 84),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u40 Z2044 40),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u62 Z2780 62),Z5930,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4912 u84 84),(R Z7314 u82 82),(R u1 Z402 1)⟩,⟨Z1461,Z5247,Z1461,Z1461⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨(R u121 Z2960 121),(R Z6240 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z602,Z4996,(R Z7537 u82 82),Z602⟩,⟨Z1732,(R Z5429 u93 93),Z1732,Z1732⟩,⟨(R Z2427 u63 63),Z5723,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3325,Z6532,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z825 1),(R Z5070 u84 84),(R Z7737 u28 28),(R u1 Z825 1)⟩,⟨Z1846,Z5506,Z1846,Z1846⟩,⟨Z2645,Z5798,Z2645,Z2645⟩,⟨Z3528,(R Z6804 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3789,Z7007,Z141⟩,⟨(R Z1203 u23 23),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 Z2112 121),Z5592,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),Z6005,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4932,Z7385,(R u76 Z470 76)⟩,⟨(R Z1574 u23 23),Z5266,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2279,Z5661,Z2279,Z2279⟩,⟨(R u121 Z3047 121),Z6304,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z656,Z5015,Z7584,Z656⟩,⟨Z1755,Z5448,Z1755,Z1755⟩,⟨Z2490,Z5741,Z2490,Z2490⟩,⟨Z3373,Z6596,Z3373,Z3373⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5104 u84 84) u93 93),(R Z7765 u28 28),(R (R Z940 u3 3) u23 23)⟩,⟨Z1871,(R Z5522 u93 93),Z1871,Z1871⟩,⟨Z2671,(R Z5821 u109 109),Z2671,Z2671⟩,⟨Z3608,Z6831,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z269,Z3840,(R Z7086 u82 82),Z269⟩,⟨(R u121 Z1277 121),Z5213,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,Z5608,Z2175,Z2175⟩,⟨Z2882,Z6060,Z2882,Z2882⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4964,Z7459,(R (R Z515 u3 3) u12 12)⟩,⟨Z1649,(R Z5290 u109 109),Z1649,Z1649⟩,⟨Z2313,(R Z5684 u109 109),Z2313,Z2313⟩,⟨(R Z3123 u122 122),(R Z6392 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z701 u94 94),(R Z5033 u109 109),Z7616,(R Z701 u94 94)⟩,⟨Z1777,Z5466,Z1777,Z1777⟩,⟨(R u121 Z2544 121),Z5758,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3427,Z6700,Z3427,Z3427⟩⟩,⟨⟨Z1032,(R Z5122 u84 84),Z7797,Z1032⟩,⟨(R u40 Z1925 40),(R Z5539 u93 93),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2694,Z5841,Z2694,Z2694⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z6911,(R u1 Z16 1)⟩,⟨Z1098,(R Z5148 u84 84),Z1098,Z1098⟩,⟨(R u7 Z1990 7),(R (R Z5562 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,(R (R Z5865 u63 63) u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4183 u84 84),(R Z7228 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1390,Z5235,Z1390,Z1390⟩,⟨Z2233,(R Z5630 u109 109),Z2233,Z2233⟩,⟨(R u57 Z2941 57),(R Z6180 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4984,(R Z7516 u82 82),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),(R Z5709 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3302 126),Z6480,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5055 u63 63) u127 127),(R Z7695 u28 28),(R Z780 u12 12)⟩,⟨(R u40 Z1823 40),Z5491,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2613,Z5781,Z2613,Z2613⟩,⟨Z3500,Z6773,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z6962,(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5170 u84 84) u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u40 Z2054 40),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u62 Z2787 62),Z5960,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4918 u84 84),Z7347,(R u65 Z421 65)⟩,⟨Z1472,Z5253,Z1472,Z1472⟩,⟨Z2256,Z5648,Z2256,Z2256⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6256 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z620,Z5002,(R Z7549 u82 82),Z620⟩,⟨Z1739,Z5433,Z1739,Z1739⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5728 u109 109),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3333,(R Z6548 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z854 65),(R Z5089 u84 84),(R Z7742 u28 28),(R u65 Z854 65)⟩,⟨Z1853,(R Z5510 u93 93),Z1853,Z1853⟩,⟨Z2656,Z5804,Z2656,Z2656⟩,⟨Z3546,Z6811,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3806,Z7023,(R Z164 u3 3)⟩,⟨(R u87 Z1210 87),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2131 u109 109),Z5596,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2826,Z6020,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4936 u63 63) u127 127),(R Z7405 u82 82),(R u76 Z477 76)⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u76 Z2284 76),Z5665,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3060 121),Z6327,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z661,Z5019,(R Z7590 u28 28),Z661⟩,⟨Z1759,(R (R Z5453 u63 63) u127 127),Z1759,Z1759⟩,⟨(R Z2502 u104 104),Z5745,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3382,Z6616,Z3382,Z3382⟩⟩,⟨⟨Z971,(R (R Z5108 u84 84) u93 93),Z7772,Z971⟩,⟨Z1893,(R Z5527 u93 93),Z1893,Z1893⟩,⟨Z2676,(R Z5828 u109 109),Z2676,Z2676⟩,⟨Z3615,Z6837,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z291,Z3859,Z7122,Z291⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5217,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R Z2185 u122 122),Z5612,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2900 u64 64),Z6080,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4968 u93 93),Z7478,(R u76 Z523 76)⟩,⟨(R Z1655 u94 94),Z5294,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2348,Z5691,Z2348,Z2348⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z5037,Z7622,(R u7 Z707 7)⟩,⟨(R Z1788 u3 3),Z5470,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2551 121),(R Z5764 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3443,Z6715,Z3443,Z3443⟩⟩,⟨⟨(R Z1047 u23 23),(R Z5127 u84 84),Z7813,(R Z1047 u23 23)⟩,⟨(R u40 Z1936 40),(R (R Z5543 u93 93) u109 109),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2700,Z5847,Z2700,Z2700⟩,⟨Z3661,Z6861,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,Z6925,(R u65 Z22 65)⟩,⟨Z1118,(R Z5153 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5566 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2744,Z5869,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z342 7),Z4683,Z7259,(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),(R Z5239 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,Z5635,Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z6196 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4988,(R (R Z7523 u28 28) u82 82),(R u76 Z592 76)⟩,⟨Z1712,(R Z5420 u93 93),Z1712,Z1712⟩,⟨Z2403,Z5713,Z2403,Z2403⟩,⟨(R u126 Z3306 126),(R Z6496 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5060 u84 84),Z7710,(R u76 Z797 76)⟩,⟨(R u40 Z1829 40),Z5496,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2626,(R (R Z5785 u63 63) u127 127),Z2626,Z2626⟩,⟨Z3506,Z6787,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z6983,(R u1 Z45 1)⟩,⟨Z1193,(R Z5174 u84 84),Z1193,Z1193⟩,⟨(R u57 Z2086 57),(R Z5584 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2800 126),(R Z5976 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R Z7358 u28 28),(R u65 Z430 65)⟩,⟨(R u62 Z1515 62),(R (R Z5257 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2270,(R (R Z5652 u63 63) u127 127),Z2270,Z2270⟩,⟨Z3018,Z6269,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5006,(R Z7563 u82 82),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1744,Z5438,Z1744,Z1744⟩,⟨Z2461,Z5732,Z2461,Z2461⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩,⟨⟨Z877,(R Z5096 u84 84),(R Z7750 u28 28),Z877⟩,⟨Z1860,(R Z5514 u93 93),Z1860,Z1860⟩,⟨Z2663,Z5809,Z2663,Z2663⟩,⟨Z3574,(R Z6819 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R Z7058 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5190 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2151,(R Z5600 u109 109),Z2151,Z2151⟩,⟨(R (R Z2849 u23 23) u63 63),Z6036,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4955,Z7437,(R u76 Z481 76)⟩,⟨Z1620,(R (R Z5276 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2289,(R (R Z5671 u63 63) u127 127),Z2289,Z2289⟩,⟨(R (R Z3093 u28 28) u64 64),Z6348,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z675,Z5023,(R Z7595 u28 28),Z675⟩,⟨Z1763,Z5457,Z1763,Z1763⟩,⟨(R u57 Z2509 57),(R (R Z5749 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3388,Z6640,Z3388,Z3388⟩⟩,⟨⟨Z977,(R (R Z5113 u84 84) u93 93),Z7779,Z977⟩,⟨Z1903,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1903,Z1903⟩,⟨Z2680,(R Z5832 u109 109),Z2680,Z2680⟩,⟨Z3620,(R Z6842 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3863,Z7139,(R (R Z295 u69 69) u72 72)⟩,⟨Z1355,(R Z5222 u93 93),Z1355,Z1355⟩,⟨Z2189,(R (R Z5616 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2913,Z6104,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z574 76),(R Z4972 u93 93),(R Z7494 u82 82),(R u76 Z574 76)⟩,⟨(R u1 Z1663 1),Z5299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2358 62),Z5695,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3191 62),Z6428,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5041 u63 63) u127 127),Z7639,(R u7 Z716 7)⟩,⟨Z1794,Z5474,Z1794,Z1794⟩,⟨Z2566,Z5769,Z2566,Z2566⟩,⟨Z3452,Z6724,Z3452,Z3452⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5133 u84 84),Z7838,(R (R Z1074 u69 69) u93 93)⟩,⟨Z1968,(R Z5547 u93 93),Z1968,Z1968⟩,⟨Z2709,(R (R Z5852 u63 63) u127 127),Z2709,Z2709⟩,⟨Z3672,Z6870,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,Z6939,(R u65 Z33 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5158 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u40 Z2036 40),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2770,Z5886,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4907 u84 84) u93 93),Z7298,(R u1 Z389 1)⟩,⟨(R u90 Z1433 90),Z5243,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2243,Z5639,Z2243,Z2243⟩,⟨(R u121 Z2956 121),Z6220,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4992,(R (R Z7530 u28 28) u82 82),(R u76 Z596 76)⟩,⟨Z1723,(R Z5425 u93 93),Z1723,Z1723⟩,⟨Z2412,(R Z5717 u109 109),Z2412,Z2412⟩,⟨Z3319,Z6508,Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z5066 u84 84),Z7721,Z811⟩,⟨(R u40 Z1835 40),(R (R Z5502 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2635,(R Z5794 u109 109),Z2635,Z2635⟩,⟨Z3521,(R Z6797 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R Z6994 u28 28),(R u65 Z66 65)⟩,⟨Z1198,(R Z5178 u84 84),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z5588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2809 126),(R Z5992 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4927,Z7367,(R (R Z461 u12 12) u26 26)⟩,⟨Z1554,Z5262,Z1554,Z1554⟩,⟨(R u76 Z2275 76),Z5656,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3032 57),Z6284,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R Z5011 u63 63) u127 127),Z7577,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1751,Z5444,Z1751,Z1751⟩,⟨(R Z2477 u64 64),Z5736,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3355,Z6580,Z3355,Z3355⟩⟩,⟨⟨Z917,(R Z5100 u84 84),(R Z7756 u28 28),Z917⟩,⟨(R Z1867 u104 104),(R Z5518 u93 93),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R Z5813 u63 63) u127 127),Z2667,Z2667⟩,⟨Z3591,Z6827,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3833,(R Z7072 u28 28),Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,Z5604,Z2161,Z2161⟩,⟨(R u87 Z2858 87),(R Z6048 u82 82),(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u90 Z485 90),Z4959,(R Z7447 u28 28),(R u90 Z485 90)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5282,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2304,Z5678,Z2304,Z2304⟩,⟨(R Z3118 u122 122),(R Z6367 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z680,(R (R Z5028 u63 63) u127 127),Z7605,Z680⟩,⟨Z1768,Z5462,Z1768,Z1768⟩,⟨(R u121 Z2535 121),Z5754,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3415,Z6664,Z3415,Z3415⟩⟩,⟨⟨Z986,(R Z5118 u84 84),Z7785,Z986⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5535 u93 93),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2684,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2684,Z2684⟩,⟨Z3635,Z6849,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3873,Z7162,(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R (R Z5227 u93 93) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨Z2926,Z6124,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z578 76),(R Z4976 u93 93),(R (R Z7502 u28 28) u82 82),(R u76 Z578 76)⟩,⟨(R u1 Z1674 1),Z5303,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2365 62),(R (R Z5701 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3195 126),Z6452,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5046 u63 63) u127 127),Z7657,(R u7 Z723 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5479,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2584,(R (R Z5773 u63 63) u127 127),Z2584,Z2584⟩,⟨Z3471,Z6739,Z3471,Z3471⟩⟩,⟨⟨Z1079,(R Z5138 u84 84),Z1079,Z1079⟩,⟨(R Z1973 u104 104),(R Z5552 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2717 u84 84),Z5857,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3691,Z6879,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37764 ok37764)
