import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s41448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 6051252716781923729434) (lf 57349)) (node (lf 10994736874783047434250) (lf 7896071240443822080028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 9150639028225121796196) (lf 1925227) (lf 1925227))) (node (node (lf 11611119757) (lf 1116994970222804999) (lf 7453250307880231714852) (lf 11611119757)) (node (lf 12349489300) (lf 125355869110312) (lf 12349489300) (lf 12349489300)) (node (lf 14430134467) (lf 8486484160886587736122) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107241) (lf 6125039683181291503624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214797335) (lf 1026920777309929496) (lf 127558248497246) (lf 2214797335)) (node (lf 12819325111) (lf 1035945568885194792) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066955) (lf 8633995070778330677320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 7674521151578461880332) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796184) (lf 1035947767908483096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 56630687883331) (lf 117659287601236) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789603) (lf 9150621000632472748108) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 6493992585651732906004) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7453232287984164061210) (lf 1597587)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 8855473083357955145782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411765419) (lf 792721503602212896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1712265) (lf 900805692213133336) (lf 7674638259462424887334) (lf 1712265)) (node (lf 105015642841239) (lf 102260219002920) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 7527172407557188288576) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007715) (lf 7674593206973476683784) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957988797898440714) (lf 1116994970222805016) (lf 1044957172494745668) (lf 85232590957988797898440714)) (node (lf 106115624272048) (lf 1117019159478976552) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510321693) (lf 8855401035659521736776) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 1080992560946429976) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 1035951071141085280) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681061) (lf 1035951066443415636) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506491) (lf 1044946174157078548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 828753601639006240) (lf 10000375941)) (node (lf 7449468967) (lf 1080949679992766492) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 900822185693216826) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 5682227753418909384712) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 112155286634520) (lf 1044949473899970598) (lf 12013756563)) (node (lf 34638576050203) (lf 1080969471201902632) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839167513) (lf 1008911876090396736) (lf 5839167513) (lf 5839167513)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 1008916274136809496) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 963872586382098490) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756520478) (lf 9150611991234194735176) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3326231) (lf 1044943974596919308) (lf 3326231) (lf 3326231))) (node (node (lf 15369281699) (lf 819749700650844188) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035269) (lf 8264979114614571089974) (lf 128107132035269) (lf 128107132035269)) (node (lf 13208400238163494748198) (lf 8855446079352376918102) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 8781370837496880168982) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 7305793446681575456800) (lf 9740205143286557491204)) (node (lf 3959840803) (lf 8855464061865049227292) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353741) (lf 981886979388637242) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 7453151213295266594824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 117659287601176) (lf 7305793455477668479024) (lf 47832447049751)) (node (lf 4094124061) (lf 1026932871938015272) (lf 4094124061) (lf 4094124061)) (node (lf 8120770585) (lf 8634085138372831739968) (lf 8120770585) (lf 8120770585)) (node (lf 893021) (lf 6124985642184786214924) (lf 893021) (lf 893021))) (node (node (lf 990879889489035404) (lf 119852807913496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907571876035) (lf 109962706190408) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212065) (lf 8855401037858544992332) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 828747003763834900) (lf 3195173) (lf 3195173))) (node (node (lf 15436406946) (lf 8264961085922410414108) (lf 15436406946) (lf 15436406946)) (node (lf 99740291233317385788735498) (lf 8486403093894271664182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 8855491117547673960538) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293521) (lf 909828289865531414) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3473761) (lf 7010483408616565243930) (lf 548869)) (node (lf 129204227498147) (lf 8486367050803601473564) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301387) (lf 8855401025763917086774) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133265261609034) (lf 9150666053121420951658) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918828892453707908) (lf 109956800512011) (lf 7674638258362913259556) (lf 918828892453707908)) (node (lf 34638307581975) (lf 918834384642424872) (lf 34638307581975) (lf 34638307581975)) (node (lf 981902380672499858) (lf 8412724206189379584058) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507191877809) (lf 7305631303900850290696) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677893641) (lf 1116992771199516696) (lf 1044942878440718398) (lf 1677893641)) (node (lf 35738356162593) (lf 1008926169741606952) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867210) (lf 981894675970031688) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3482023) (lf 828747003226963980) (lf 3482023) (lf 3482023))) (node (node (lf 12953329821) (lf 1026943867054456856) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 126455380754516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 981902372551442516) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 7453250299084138692628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3441003) (lf 909828290133966874) (lf 872488965)) (node (lf 1062946280693907620) (lf 8265060165114212745244) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 9150666024534118629430) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 792724802137096230) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 936845490254872712) (lf 981870486713761816) (lf 127555698212902) (lf 936845490254872712)) (node (lf 828762948696850582) (lf 1035930175722176552) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976631495) (lf 8265042170506912530496) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 963875879145439256) (lf 1044949476047454278) (lf 120409073885339)) (node (lf 1597507) (lf 900819992575541302) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 8486484168583169130568) (lf 15101305051) (lf 15101305051)) (node (lf 3211535) (lf 7453232280287582666764) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 819740897712603164) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1053967668673855588) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 1080989262411497556) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 5903651740395191353366) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 7674593220167616217120) (lf 13221666949)) (node (lf 62126769446953) (lf 8486466129995403804700) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 8412616119798322495546) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 6493884492663606050824) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944596496403) (lf 123151745089560) (lf 7453367404769078444074) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 963880277192015912) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120885321) (lf 1080969471202066496) (lf 8120885321) (lf 8120885321)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 1080973869248479256) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1080966176693944378) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 8855491107652069310536) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 8781559983183671934988) (lf 3277083) (lf 3277083))) (node (node (lf 15369281669) (lf 94568469659676) (lf 15369281669) (lf 15369281669)) (node (lf 936859236700815496) (lf 7379562420672666271798) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407277777095) (lf 9150611998930776129622) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13422895236) (lf 3441021) (lf 7453376406470775062560) (lf 13422895236)) (node (lf 1466531) (lf 8855491083462813499420) (lf 1466531) (lf 1466531)) (node (lf 15101206729) (lf 1053944574500307002) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 126455380754456) (lf 1044943977012838448) (lf 84023517546408279848181766)) (node (lf 35738356244527) (lf 1117004865827602472) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 8855464081656258527296) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 7010429357724455305228) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 128649974677528) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649893058) (lf 1026930677746794568) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709958095008) (lf 8855419052257054507084) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227943) (lf 7674539170375017906196) (lf 3227943) (lf 3227943))) (node (node (lf 26940786663461) (lf 7379535384781250838556) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 918834385179476022) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404873) (lf 8634103170363527299168) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 7453340372176197894166) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7674566195271317061658) (lf 286739)) (node (lf 128654404575394) (lf 900805693018800156) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323589) (lf 8412724203990356328502) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407546245347) (lf 909801899774525448) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647215) (lf 1026930672914726923) (lf 7305793448880598712356) (lf 647215)) (node (lf 11437512780695877238806) (lf 1008906378532012072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820693) (lf 9150593969139103825978) (lf 6241820693) (lf 6241820693)) (node (lf 1085498367919587504) (lf 7231862342004387381256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437539397651) (lf 102260219002904) (lf 1044946176975650878) (lf 32437539397651)) (node (lf 1441187619047702560) (lf 1035951066443415592) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999919527894007962) (lf 1053952271081701448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 7674539165976971395084) (lf 3211529) (lf 3211529))) (node (node (lf 123158188531868) (lf 1117015860944044056) (lf 123158188531868) (lf 123158188531868)) (node (lf 127008023060679) (lf 1008923975818674262) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426180) (lf 1053959967663112276) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408183) (lf 7453340371076686266388) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1044943975536443418) (lf 1409392645)) (node (lf 3288719403) (lf 8855355975473992138780) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 7896071256936496496698) (lf 5302214727) (lf 5302214727)) (node (lf 7584194667) (lf 127554489901094) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812127763) (lf 1053928081825431576) (lf 7674728331454972461094) (lf 1812127763)) (node (lf 136902151184567) (lf 900825483422728232) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060220809414) (lf 8855337980866691924032) (lf 122060220809414) (lf 122060220809414)) (node (lf 1859763) (lf 7674638242969750470664) (lf 1859763) (lf 1859763))) (node (node (lf 119859250954395) (lf 1035933474257109016) (lf 119859250954395) (lf 119859250954395)) (node (lf 5033746499) (lf 981884785868357686) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 8412724213885960978504) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 7453277316283856453644) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 918820090991149084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 1117019162968784998) (lf 4899512329) (lf 4899512329)) (node (lf 1044961022799544484) (lf 1117019159478976596) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375425) (lf 1044919786011836438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3252619) (lf 7305703374689027883040) (lf 188423)) (node (lf 11216124835161333678120) (lf 8412697168098940895260) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192777) (lf 9150485882748046737466) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1044912088490803208) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83418980732527781374738436) (lf 131948911853592) (lf 7674755355251759988778) (lf 83418980732527781374738436)) (node (lf 105015911211163) (lf 1035937872303685672) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967253) (lf 8634040102376557953088) (lf 8120967253) (lf 8120967253)) (node (lf 2039992) (lf 7674755336560062316552) (lf 2039992) (lf 2039992))) (node (node (lf 121506572230805) (lf 981896874993221656) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 105564659679296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 981896874993287244) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 6124994653782087483412) (lf 3391773) (lf 3391773))) (node (node (lf 56628540153895) (lf 1053936881274535964) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249731208) (lf 8855301946572114755638) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407143526567) (lf 9150639020528540401750) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375437) (lf 7453250300183650320406) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614411) (lf 3383707) (lf 8191264183819008819232) (lf 614411)) (node (lf 12282388627) (lf 102266124582952) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 1044917586049024008) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14362534034) (lf 837769590141796376) (lf 8781560002974881234992) (lf 14362534034)) (node (lf 34638576148527) (lf 125351037141032) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961290) (lf 9150639008433912496192) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1949886) (lf 7674512144379207122956) (lf 1949886) (lf 1949886))) (node (node (lf 4228112407) (lf 1008923970718318616) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 1117002670294368328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 8634085144969901506636) (lf 1859683) (lf 1859683)) (node (lf 3375401) (lf 828750302298767380) (lf 3375401) (lf 3375401))) (node (node (lf 1333091880732508196) (lf 8043618171436002656284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1053962173263995074) (lf 9150503894947532996662) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136904835899593) (lf 8855473106447699329120) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 1044942875756363798) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 6493992588950267789338) (lf 1204357)) (node (lf 97318390292645) (lf 8412616103305648078876) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900334251) (lf 738672810515529750) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1450125) (lf 94568469200920) (lf 828759099599880230) (lf 1450125)) (node (lf 105015777091751) (lf 1116992771199516712) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151127) (lf 9150620990736868098106) (lf 5839151127) (lf 5839151127)) (node (lf 1007735) (lf 6494001586253917896712) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 1026922976333217816) (lf 7674755369545411149892) (lf 50031738740763)) (node (lf 106115691389105) (lf 1035953265466703912) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 8265105225299742343240) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 828750301761896460) (lf 3326217) (lf 3326217))) (node (node (lf 3422871587) (lf 1117018059967332376) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575462789314) (lf 1008926174841929818) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13134604257418382180388) (lf 1026940568519524436) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359035) (lf 1044942875622146068) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 6125057710773940551712) (lf 4630814725)) (node (lf 3154468903) (lf 1008892084881096732) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8486367067296275890234) (lf 7449731143) (lf 7449731143)) (node (lf 7584194637) (lf 15570763893) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 100059182333976) (lf 7674755353052736733222) (lf 14161191059)) (node (lf 34638710399003) (lf 1008911876090232872) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 8412634137495366893632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 958565) (lf 7231979435594699227144) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 918844280247222296) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1116992774689718326) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 9150593976835685220424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7453340366678639755276) (lf 3162391) (lf 3162391))) (node (node (lf 1315073083908046852) (lf 1035913683047612444) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 110514274869385) (lf 7084387493895012302902) (lf 110514274869385) (lf 110514274869385)) (node (lf 65428391780423) (lf 8855419057754612645974) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 909828290536620064) (lf 22541666164741)) (node (lf 16174817457) (lf 8486511165991677591580) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078771784) (lf 8412634134196832010298) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856929839) (lf 6051198663690790535176) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 85771907383428) (lf 105564659515416) (lf 1044949474168406058) (lf 85771907383428)) (node (lf 104466155389082) (lf 112155823800360) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120868889) (lf 8855419045659984740416) (lf 8120868889) (lf 8120868889)) (node (lf 1007675) (lf 5534689831825006821388) (lf 1007675) (lf 1007675))) (node (node (lf 720662262378037388) (lf 1053954470104891416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412128261) (lf 1035933478955040832) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510321745) (lf 1053954470104957004) (lf 6510321745) (lf 6510321745)) (node (lf 3178785) (lf 5903651739295679725588) (lf 3178785) (lf 3178785))) (node (node (lf 88859811120685952419553286) (lf 7084369465202851627036) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 7896107283534492270646) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071984270166999206) (lf 9150593986731289870426) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457359) (lf 7453277321781414592534) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1207006482449645572) (lf 5637341191) (lf 1071984265401319456) (lf 1207006482449645572)) (node (lf 12416606357) (lf 11543412776) (lf 12416606357) (lf 12416606357)) (node (lf 6107586627) (lf 8855401027962940342330) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792662171728) (lf 6493947543058389352456) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18143619768341) (lf 100061195714584) (lf 909835988728627270) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 136347495596072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825607806998102042) (lf 8043699260418551283784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 6493929530858903093260) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 1080981565829988376) (lf 35736342732825) (lf 35736342732825)) (node (lf 56629748359235) (lf 1026932876770050124) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181459523) (lf 8634103159368411021388) (lf 7181459523) (lf 7181459523)) (node (lf 3522857) (lf 7674566191972782178324) (lf 3522857) (lf 3522857))) (node (node (lf 1400875) (lf 9150422815860589019164) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1035927976699134006) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461640) (lf 9150666047623862812768) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490139) (lf 1044946174291296278) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 6125039693076896153626) (lf 90117)) (node (lf 10994736881380318601226) (lf 8043645193033766928412) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 100344827939109294114947084) (lf 8412679167994082541622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564976683) (lf 9150666049822886068324) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 13758603405) (lf 918844280247222279) (lf 7231916400593078714404) (lf 13758603405)) (node (lf 11946721428) (lf 136350985551912) (lf 11946721428) (lf 11946721428)) (node (lf 14430134419) (lf 8634058113476532584506) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 6493974564656153624584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910025) (lf 1035927976698888216) (lf 130857454469230) (lf 1677910025)) (node (lf 105565935583414) (lf 1053959967663112232) (lf 105565935583414) (lf 105565935583414)) (node (lf 122610245066907) (lf 8855355999663247949896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 1044917586317459468) (lf 3326211) (lf 3326211))) (node (node (lf 10625756950164884652056) (lf 1053962166686400536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 98530627489893313900199942) (lf 119858310889556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 8855491109851092566092) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 6494001592850987663380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3539303) (lf 1044926383350136858) (lf 1597603)) (node (lf 130304007577765) (lf 918820091528314908) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 9150620988537844842550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 129207851638955) (lf 882793496149786656) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1450145) (lf 918820090991050776) (lf 1044931881713664038) (lf 1450145)) (node (lf 100617327796375) (lf 963872580610506792) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907527) (lf 900825484228100160) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007699) (lf 1044926382142177288) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 900825483422728216) (lf 1071984267817238596) (lf 85232590957989897410068490)) (node (lf 106115624272032) (lf 1117021358502264872) (lf 106115624272032) (lf 106115624272032)) (node (lf 6241820749) (lf 9150548940839411433544) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 1044923083875680268) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 1117021358502264856) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1053965469650600032) (lf 4899528773) (lf 4899528773)) (node (lf 125909316706469) (lf 1053965465221333076) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 8191291198819703324692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3539313) (lf 7231871362397781671968) (lf 11074117765)) (node (lf 7449600047) (lf 1116978477548601372) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 7896107285733515526202) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726061) (lf 5903588682303826657288) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 5637472280) (lf 7453277332776530870314) (lf 14161240211)) (node (lf 32439015923739) (lf 1116998268757737512) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272585) (lf 1026926274868314176) (lf 6510272585) (lf 6510272585)) (node (lf 7986798679) (lf 7453367386077380771848) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280084) (lf 1026930672914726936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 1008908582655885370) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 8634112164368642523208) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162395) (lf 7674755338759085572108) (lf 3162395) (lf 3162395))) (node (node (lf 11611185285) (lf 837764099160358940) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 8486340043499488362550) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407277777123) (lf 9150593984532266614870) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 7674728328156437577760) (lf 9740205152082650513412)) (node (lf 3959840787) (lf 9150611967044938924060) (lf 3959840787) (lf 3959840787)) (node (lf 15101206733) (lf 1008908577555513402) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666798638) (lf 1044916486537379848) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84022336846697872777953286) (lf 119858310889496) (lf 7453367408067613327408) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 1035940071326973992) (lf 4362575901) (lf 4362575901)) (node (lf 12691792315561036808216) (lf 8855446067257749012544) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 892989) (lf 6272559594774731063308) (lf 892989) (lf 892989))) (node (node (lf 2214846491) (lf 123151745450008) (lf 2214846491) (lf 2214846491)) (node (lf 125907840344261) (lf 963880282963492936) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 9150548943038434689100) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 7231817312605183361044) (lf 3227941) (lf 3227941))) (node (node (lf 126456052375714) (lf 8412535038512355262492) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410282221763) (lf 8633977046484216512566) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 9150639022727563657306) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 936849887629803542) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 7231844337501482516506) (lf 155659)) (node (lf 129205167038635) (lf 8855301932278463594524) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 9150548930943806783542) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261609002) (lf 675614719150833672) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253963) (lf 981894675969933319) (lf 1044931881579446308) (lf 253963)) (node (lf 11437260579116744491030) (lf 100061195714600) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5704933445) (lf 8486511182484352008250) (lf 5704933445) (lf 5704933445)) (node (lf 132507057856721) (lf 7453205256490795139080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797321) (lf 864793387331960856) (lf 7453376422963449479230) (lf 2214797321)) (node (lf 35738221944865) (lf 1080983764853276712) (lf 35738221944865) (lf 35738221944865)) (node (lf 999920078253867162) (lf 1008916274136907848) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 7231817308207136849932) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 1035951066443415576) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 128654404042836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 1008923970718318676) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 7453277320681902964756) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 1062946280693907596) (lf 8412634117704157593628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 7379562422871689527354) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 882796794684669990) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 1008892084880637976) (lf 7453340380972290916390) (lf 1204243)) (node (lf 855784546461073558) (lf 1053944574500093992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 8412616123096857378880) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 981890277923356696) (lf 1044949476315889738) (lf 120409073868947)) (node (lf 4765294659) (lf 918834391085056054) (lf 4765294659) (lf 4765294659)) (node (lf 14832853197) (lf 8634058121173113978952) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1044926382410612748) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 837755296490520604) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 1080989266438127716) (lf 4899528713) (lf 4899528713)) (node (lf 130307497435301) (lf 1117018059967332436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 6493947550754970746902) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 1044926383752790048) (lf 13221798021)) (node (lf 1369129474381430824) (lf 8855401011470265925660) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750395977) (lf 8486403096093294919738) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 7231754255613330292744) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190542357) (lf 125351036780568) (lf 1044942877098541098) (lf 46731190542357)) (node (lf 94905178115550791936065562) (lf 981894675969933352) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5839069209) (lf 1116998268757901376) (lf 5839069209) (lf 5839069209)) (node (lf 206716307161204) (lf 7453376393276635529224) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88521223397517) (lf 1117002666804314136) (lf 88521223397517) (lf 88521223397517)) (node (lf 42336097181763) (lf 1116994973712973882) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321431) (lf 9150639012831959007304) (lf 15101321431) (lf 15101321431)) (node (lf 3293467) (lf 1044949472155140108) (lf 3293467) (lf 3293467))) (node (node (lf 1026915284114751620) (lf 963864888726962204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560226109437932765320) (lf 864791189650931766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407277777063) (lf 8855473100950141190230) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342663) (lf 7231871356900223533078) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 3473789) (lf 7674737335355692335136) (lf 106507)) (node (lf 1466515) (lf 9150638988642703196188) (lf 1466515) (lf 1466515)) (node (lf 16174948553) (lf 1080966172667183162) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 6493929528659879837704) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546408279781031942) (lf 128654404042776) (lf 7674755358550294872112) (lf 84023517546408279781031942)) (node (lf 35738356244511) (lf 117653516222504) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909905947) (lf 9150611986836148224064) (lf 52232909905947) (lf 52232909905947)) (node (lf 1933532) (lf 7231790286609372577804) (lf 1933532) (lf 1933532))) (node (node (lf 2080595991) (lf 131948912214040) (lf 2080595991) (lf 2080595991)) (node (lf 918844288368394372) (lf 1035937877001551944) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714698912) (lf 9150566957436944203852) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 6051252713483388846100) (lf 3260711) (lf 3260711))) (node (node (lf 22542605918217) (lf 7527109337371195686940) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459299010) (lf 8265060179407863906358) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835915977) (lf 8855464099248444571744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 1044939577221431318) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 1044923084815204378) (lf 548883)) (node (lf 128655344107691) (lf 7896107269240841109532) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912724033677) (lf 8486511180285328752694) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407546245323) (lf 666609718516678668) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 9961593105864873558022) (lf 1080983764853276679) (lf 7674755351953225105444) (lf 9961593105864873558022)) (node (lf 11437512784544503480342) (lf 1026920777309929512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704818709) (lf 8855464078357723643962) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919390896) (lf 7305649318299359805448) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50029725442067) (lf 963872580610506776) (lf 1044949475510583358) (lf 50029725442067)) (node (lf 11806208975238779502624) (lf 1053965465221333032) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1810525) (lf 1080973869248577608) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 6051252709085342334988) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1035953265466703896) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1053959972092461142) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382426148) (lf 1080981565829988436) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424567) (lf 1044939577087213588) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7674755346455666966554) (lf 2483134469)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 8043645209526441345082) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 882802292242808880) (lf 7315742821) (lf 7315742821))) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 7453376409769309945894) (lf 10134659219)) (node (lf 16711688377) (lf 918839882200645672) (lf 16711688377) (lf 16711688377)) (node (lf 122060220809366) (lf 9150485886046581620800) (lf 122060220809366) (lf 122060220809366)) (node (lf 1728691) (lf 1044931879700398088) (lf 1728691) (lf 1728691))) (node (node (lf 119859250946194) (lf 1053947873035026456) (lf 119859250946194) (lf 119859250946194)) (node (lf 6644359235) (lf 1008906383632629814) (lf 6644359235) (lf 6644359235)) (node (lf 14832738461) (lf 8486511190180933402696) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 1044931879968833548) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 85767544438812) (lf 1351717) (lf 1351717)) (node (lf 5436416009) (lf 1080992564973011050) (lf 5436416009) (lf 5436416009)) (node (lf 1062975421309026468) (lf 1080992560946430036) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 8781343815899115896854) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3375481) (lf 7453277327278972731424) (lf 319495)) (node (lf 12953460909) (lf 8855419025868775440412) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292552) (lf 918836584202731578) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 136347495235608) (lf 8191264189316566958122) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1053952271081603112) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510256153) (lf 8855401031261475225664) (lf 6510256153) (lf 6510256153)) (node (lf 16712007864) (lf 8191264170624869285896) (lf 16712007864) (lf 16712007864))) (node (node (lf 121506572230797) (lf 1008918473160097816) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 963875884916981824) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338129) (lf 1008918473160163404) (lf 6510338129) (lf 6510338129)) (node (lf 3473693) (lf 6493929535256949604372) (lf 3473693) (lf 3473693))) (node (node (lf 56628540203047) (lf 1080958479038808092) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 9150666042126304673878) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 828759098526138390) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 2684551175) (lf 1044946174962384928) (lf 1155085)) (node (lf 12550824099) (lf 105564659515432) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8412679170193105797178) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 5903651732698609958920) (lf 1974385) (lf 1974385))) (node (node (lf 117659959222418) (lf 864791188308672536) (lf 909831590682116158) (lf 117659959222418)) (node (lf 96111964126363120197550110) (lf 126450682986536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825608357357961242) (lf 9150666030031676768320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1818814) (lf 8191020978444014092300) (lf 1818814) (lf 1818814))) (node (node (lf 6375596055) (lf 1026938369496236056) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878649892996) (lf 112161729445964) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6913040483) (lf 8855446073854818779212) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 7231844334202947633172) (lf 3408169) (lf 3408169))) (node (node (lf 1333088032240467976) (lf 8264979100320919928860) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128657491845314) (lf 963870381587464246) (lf 128657491845314) (lf 128657491845314)) (node (lf 136905372803273) (lf 9150621011627589025888) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391835) (lf 1044943975268007958) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 7231862351899992031258) (lf 1335429)) (node (lf 95119232770189) (lf 8486403079600620503068) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8486529194683838267446) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900137643) (lf 792716006044074006) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1712269) (lf 819740897712504856) (lf 7231916401692590342182) (lf 1712269)) (node (lf 105015777091735) (lf 864793387331960872) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054855) (lf 8855491099955487916090) (lf 6376054855) (lf 6376054855)) (node (lf 974947) (lf 7231871349203642138632) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 1035930175722176536) (lf 1044946177378304068) (lf 50031738707987)) (node (lf 106115691389089) (lf 1080989262411497512) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869853) (lf 8412679177889687191624) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 7231844329804901122060) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 1053968763756265496) (lf 6644097059) (lf 6644097059)) (node (lf 126458200129735) (lf 1080983768879988826) (lf 126458200129735) (lf 126458200129735)) (node (lf 130307766132963) (lf 1080983764853276756) (lf 130307766132963) (lf 130307766132963)) (node (lf 3391803) (lf 7453376399873705295892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 6493992592248802672672) (lf 10000343173)) (node (lf 4228243499) (lf 1026906483659014172) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 8855301948771138011194) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 936859781019861066) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 102258474024984) (lf 8191264187117543702566) (lf 10403111059)) (node (lf 33539064487963) (lf 1026926274868150312) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510272597) (lf 8855355995265201438784) (lf 6510272597) (lf 6510272597)) (node (lf 958549) (lf 7305766411889671651336) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 109956800512024) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 864793394579767354) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034767) (lf 8486529204579442917448) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927))) (node (node (lf 10773348921001831055364) (lf 1053928081825529884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 837769591886659638) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029808136231) (lf 9150566962934502342742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7010483406417541988374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 127555698163744) (lf 40133852209157)) (node (lf 131954281685164) (lf 8855446047466539712540) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 8855355991966666555450) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897103) (lf 6124985639985762959368) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1237015) (lf 109962706092056) (lf 909828291610361904) (lf 1237015)) (node (lf 102816283967642) (lf 963882476215304232) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120967241) (lf 9150566950839874437184) (lf 8120967241) (lf 8120967241)) (node (lf 1007725) (lf 5682263784414951669772) (lf 1007725) (lf 1007725))) (node (node (lf 990879889489084564) (lf 1080976068271767576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55530505150469) (lf 1080969475228827712) (lf 55530505150469) (lf 55530505150469)) (node (lf 6510223393) (lf 1080976068271833164) (lf 6510223393) (lf 6510223393)) (node (lf 3211553) (lf 6051225691885624573972) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120685952352403462) (lf 7379517370382741323804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8043681236124437119030) (lf 58829979623499) (lf 58829979623499)) (node (lf 1044962122311188646) (lf 9150612001129799385178) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178833) (lf 7674638250666331865110) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1207006483456303114) (lf 5637341195) (lf 7305658340891777351716) (lf 1207006483456303114)) (node (lf 12013838485) (lf 117659287601192) (lf 12013838485) (lf 12013838485)) (node (lf 6107586579) (lf 9150548933142830039098) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792662171696) (lf 7231817306008113594376) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13745439023113) (lf 963870381587218456) (lf 127556637884486) (lf 13745439023113)) (node (lf 106115691405495) (lf 981902372551442472) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350219) (lf 8265060189303468556360) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 828744804203675660) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 1117010363385823256) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 1053954474534322252) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 8855464088253328293964) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 8191075026037589147668) (lf 3162411) (lf 3162411))) (node (node (lf 58827831894059) (lf 7379562406379015110684) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1053942375477051446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020816129425608) (lf 8855473108646722584676) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162463) (lf 8781559988681230073878) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 6493974574551758274586) (lf 155653)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 8486466144289054965814) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076604459) (lf 9150639029324633423974) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 13758734477) (lf 918844280247222283) (lf 7305703376888051138596) (lf 13758734477)) (node (lf 12349374612) (lf 837769590141796392) (lf 12349374612) (lf 12349374612)) (node (lf 14698569923) (lf 8855419042361449857082) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 828750301493461000) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619751945) (lf 1053942375476805656) (lf 7305793463174249873470) (lf 18143619751945)) (node (lf 1581121) (lf 1080981565829988392) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 9150503904843137646664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 6051225687487578062860) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225564) (lf 1080983764853276696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217785703672605851654) (lf 123156845822036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 9150639015030982262860) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 7453232284685629177876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106663500726404) (lf 3359083) (lf 7453250302382673575962) (lf 106663500726404)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 8855491097756464660534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458690250) (lf 909815093511405600) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1712289) (lf 85767544340504) (lf 8781442903887011250214) (lf 1712289)) (node (lf 855785096552530086) (lf 981886979388424232) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641372183) (lf 7896107289032050409536) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007667) (lf 7231889363602151653384) (lf 1007667) (lf 1007667))) (node (node (lf 102814874558611) (lf 918839882200645656) (lf 7674755370644922777670) (lf 102814874558611)) (node (lf 106115624206496) (lf 1117024657037197352) (lf 106115624206496) (lf 106115624206496)) (node (lf 6241820701) (lf 8265123239698251857992) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 7453223273088327909388) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 1117024657037197336) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1080987067414872160) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132933) (lf 1080987063388209236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162431) (lf 1044949472692011028) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 7305658338692754096160) (lf 13221601413)) (node (lf 1450033) (lf 8043744272225569259548) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8043681238323460374586) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177957) (lf 6051162634893771505672) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 117653515862040) (lf 909828291207708714) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 918844280247222312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120967255) (lf 1035933474257272896) (lf 8120967255) (lf 8120967255)) (node (lf 7986798647) (lf 7674728314962298044424) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280076) (lf 1035937872303685656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 1035930180420157498) (lf 15235375299) (lf 15235375299)) (node (lf 12913148743045081579550) (lf 8855473093253559795784) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 8191264172823892541452) (lf 3195163) (lf 3195163))) (node (node (lf 15369347237) (lf 864785696924631068) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035209) (lf 8855274924974350483510) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 8486529212276024311894) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 6493992586751244533782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152083657170950) (lf 3391869) (lf 8191237162221244547104) (lf 9740205152083657170950)) (node (lf 1499315) (lf 8855473069064303984668) (lf 1499315) (lf 1499315)) (node (lf 16174948557) (lf 1026922976333430842) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143398363182) (lf 5903633718300100444168) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517438318590189256710) (lf 123156845821976) (lf 7674728336952530599984) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1053954470104891432) (lf 1564735) (lf 1564735)) (node (lf 12691900407449786056728) (lf 9150593972437638709312) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 761917) (lf 6493920523659648335884) (lf 761917) (lf 761917))) (node (node (lf 2214846487) (lf 125351037141016) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 981894681473007688) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890896033) (lf 8265123241897275113548) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 7305604288900155785236) (lf 3162407) (lf 3162407))) (node (node (lf 15436529831) (lf 8855256896282189807644) (lf 15436529831) (lf 15436529831)) (node (lf 129206375243971) (lf 8855337975369133785142) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108608659657) (lf 9150666044325327929434) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195219) (lf 127555698081814) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7305631313796454940698) (lf 286731)) (node (lf 129205167022243) (lf 9150449837458353291292) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 8855419040162426601526) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133265261412394) (lf 792708309060026376) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385055) (lf 981894675969933323) (lf 127555698196516) (lf 385055)) (node (lf 11437512784544503578662) (lf 963870381587218472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933397) (lf 8634085135074296856634) (lf 5704933397) (lf 5704933397)) (node (lf 132506789224625) (lf 7674566185375712411656) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 900822184887795736) (lf 1044943977952362558) (lf 1269787)) (node (lf 11806208975238779502624) (lf 1117012562409111592) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 999920078253801626) (lf 1026930672914825288) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454621) (lf 1053965465221333016) (lf 123708011454621) (lf 123708011454621)) (node (lf 118210990497987) (lf 131952938975316) (lf 118210990497987) (lf 118210990497987)) (node (lf 8634112179769926238370) (lf 1026938369496236116) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309873) (lf 7674638249566820237332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 1044942876024799258) (lf 2483101701)) (node (lf 1062944631225090188) (lf 8486421093999130017820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 7527136375461634375738) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 909818392046288934) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 1026906483658555416) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 12953526455) (lf 1080966172666970152) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 8486403099391829803072) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 7305703361494888349704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102265051635858) (lf 1008911876090232856) (lf 1071984268622544976) (lf 102265051635858)) (node (lf 5033730115) (lf 100067101540406) (lf 5033730115) (lf 5033730115)) (node (lf 14832853149) (lf 8855419050058031251528) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 7453250294686092181516) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 864776894657396764) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 1117018063457157220) (lf 5436416069) (lf 5436416069)) (node (lf 1062977070778040516) (lf 1053968763756265556) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309887) (lf 7010456384819777716246) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3506547) (lf 7453250305681208459296) (lf 7231862348606289805445)) (node (lf 1369155862660497448) (lf 9150548916650155622428) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 62127843418185) (lf 8633977048683239768122) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 7453115184498247565320) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 126450682626072) (lf 7453376411968333201450) (lf 46731190509573)) (node (lf 105015911276715) (lf 1008916274136809512) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120885273) (lf 8265105220901695832128) (lf 8120885273) (lf 8120885273)) (node (lf 2040040) (lf 7674737322161552801800) (lf 2040040) (lf 2040040))) (node (node (lf 121506840682651) (lf 112155823800344) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505150531) (lf 900825490133680192) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070935) (lf 9150666034429723279432) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 1071984264059142156) (lf 3326235) (lf 3326235))) (node (node (lf 1368103) (lf 1008900885000749084) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 8265006136212335362102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608413863) (lf 9150621006130030886998) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 7453232285785140805654) (lf 3195211) (lf 3195211)))) (node (node (node (lf 221195) (lf 3506557) (lf 1044943975939096608) (lf 221195)) (node (lf 12550856883) (lf 9150666010240467468316) (lf 12550856883) (lf 12550856883)) (node (lf 16175079633) (lf 1116994970223018042) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 828744803935240200) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 131952938975256) (lf 8191264192615101841456) (lf 118209782145171)) (node (lf 35738356211759) (lf 119852807913512) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 8855473088855513284672) (lf 52232909840411) (lf 52232909840411)) (node (lf 16040845503) (lf 7305577262904345001996) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112411) (lf 136347495596056) (lf 4228112411) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 1053952275511066696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709957996704) (lf 8412724216084984234060) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 6125039689778361270292) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 837755298235498524) (lf 26940786663433) (lf 26940786663433)) (node (lf 128656552321218) (lf 8412634131997808754742) (lf 128656552321218) (lf 128656552321218)) (node (lf 136905372803301) (lf 9150612004428334268512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490133) (lf 7453367393773962166294) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 8781370839695903424538) (lf 548899)) (node (lf 1053944578930204834) (lf 8043681221830785957916) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121510062301325) (lf 8634085132875273601078) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407546245291) (lf 666609718919331852) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1155209) (lf 1080983764853276683) (lf 7231889380094826070054) (lf 1155209)) (node (lf 101717107957927) (lf 1035927976698888232) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 9150611983537613340730) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367650955440) (lf 7453223270889304653832) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50031738724379) (lf 981886979388424216) (lf 7674737355146901635140) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 1080987063388209192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321755) (lf 1117002666804412488) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 6125039685380314759180) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 1053967664244621336) (lf 2885984291) (lf 2885984291)) (node (lf 117661167575234) (lf 1080981569856733270) (lf 117661167575234) (lf 117661167575234)) (node (lf 13134604253569890156580) (lf 1117010363385823316) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473719) (lf 7453367392674450538516) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 1044946174559731738) (lf 4630618117)) (node (lf 4228259887) (lf 963856087936303132) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8265006138411358617658) (lf 7449731147) (lf 7449731147)) (node (lf 7315742797) (lf 936845487368699952) (lf 7315742797) (lf 7315742797))) (node (node (lf 10403094675) (lf 1116978477548142616) (lf 7674737338654227218470) (lf 10403094675)) (node (lf 136352328261814) (lf 105558753935400) (lf 136352328261814) (lf 136352328261814)) (node (lf 118211594469526) (lf 918839882737614912) (lf 118211594469526) (lf 118211594469526)) (node (lf 15168323762) (lf 909828288926007304) (lf 15168323762) (lf 15168323762))) (node (node (lf 1286173) (lf 1080969471201902616) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1053942379906416694) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197264028) (lf 8634085142770878251080) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157))) (node (node (lf 55528088969251) (lf 1008892084880736284) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912455614661) (lf 1117021361992040554) (lf 114912455614661) (lf 114912455614661)) (node (lf 1062977070777794724) (lf 1117021358502264916) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3440961) (lf 6125039690877872898070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3408249) (lf 7674638256163890004000) (lf 581639)) (node (lf 132504104607917) (lf 9150566931048665137180) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716465226540220488) (lf 8043699252721969889338) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856929895) (lf 5682263782215928414216) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10537312403) (lf 100067101294616) (lf 1044946175633473578) (lf 10537312403)) (node (lf 104466155454634) (lf 1080973869248479272) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120868937) (lf 9150548936441364922432) (lf 8120868937) (lf 8120868937)) (node (lf 1007723) (lf 8781559980984648679432) (lf 1007723) (lf 1007723))) (node (node (lf 121506840682645) (lf 1026932871938015256) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 1008911881190768704) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 1026932871938080844) (lf 6510338081) (lf 6510338081)) (node (lf 3490077) (lf 828744804740546580) (lf 3490077) (lf 3490077))) (node (node (lf 88858040197222780681601030) (lf 1116987276057837596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081294923) (lf 7527172402059630149686) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143297191) (lf 8486511200076538052698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 7231916392896497319958) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1206980094170578948) (lf 102258473893895) (lf 8781559994178788212768) (lf 1206980094170578948)) (node (lf 12550824083) (lf 109962706092072) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 8486466146488078221370) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 6051225685288554807304) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14362787991) (lf 900819985864507416) (lf 909834889216999492) (lf 14362787991)) (node (lf 11732417495893935505438) (lf 128649974677544) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357895706) (lf 918844280784126024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 15973728446) (lf 1044916486805815308) (lf 15973728446) (lf 15973728446))) (node (node (lf 6375858207) (lf 1035945568885194776) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 963882481986748492) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 9150593979034708475980) (lf 7181475939) (lf 7181475939)) (node (lf 3424553) (lf 7305631310497920057364) (lf 3424553) (lf 3424553))) (node (node (lf 1333091880732508168) (lf 8412553052910864777244) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1679437) (lf 1008906378532257846) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 8855491120846208843872) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440987) (lf 7674755344256643710998) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 7453223280784909303834) (lf 1597573)) (node (lf 130303739125925) (lf 8633977032190565351452) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 8855464076158700388406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411962059) (lf 909809595953266710) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1319049) (lf 837755296490422296) (lf 7305703377987562766374) (lf 1319049)) (node (lf 101717107859607) (lf 900822184887795752) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054807) (lf 9150639005135377612858) (lf 6376054807) (lf 6376054807)) (node (lf 974931) (lf 7305658325498614562824) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 1053944574500093976) (lf 8191291225207982391364) (lf 85231410240267290920763402)) (node (lf 106115691323553) (lf 1117018059967332392) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 8486466154184659615816) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 6644129827) (lf 1080990361923141656) (lf 6644129827) (lf 6644129827)) (node (lf 126458200121538) (lf 1117012565899018330) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108474425541) (lf 1117012562409111636) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440955) (lf 1044943975133790228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 7453223284083444187168) (lf 11074084997)) (node (lf 7449468971) (lf 1035913683047972892) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929465414) (lf 9150449853951027707962) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 936859781422514250) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 105557411561496) (lf 1044946175365038118) (lf 12013723795)) (node (lf 33539064422427) (lf 1035933474257109032) (lf 33539064422427) (lf 33539064422427)) (node (lf 5839167561) (lf 9150503900445091135552) (lf 5839167561) (lf 5839167561)) (node (lf 8121147495) (lf 7453340364479616499720) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537051025421) (lf 963880277192015896) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 900822191598796858) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938767) (lf 8634103157169387765832) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 1044942875085275148) (lf 3277079) (lf 3277079))) (node (node (lf 11611185315) (lf 1080949679992406044) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 7896044233139708969014) (lf 114912455614601) (lf 114912455614601)) (node (lf 13208400242012121219142) (lf 8412724221582542372950) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 7453205264187376533526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 7453340377673756033056) (lf 40134926082057)) (node (lf 3959873587) (lf 9150593952646429409308) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 9150503897146556252218) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856897071) (lf 6493920521460625080328) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238650343447) (lf 112161729380376) (lf 127555698294832) (lf 30238650343447)) (node (lf 855786745484361882) (lf 981896874993221672) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510157849) (lf 8412724209487914467392) (lf 6510157849) (lf 6510157849)) (node (lf 1007709) (lf 5903624713299868942348) (lf 1007709) (lf 1007709))) (node (node (lf 990879889489084556) (lf 1117004865827602456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021381) (lf 1116998272247857216) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600452128) (lf 1117004865827668044) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 6125012668180596998164) (lf 3244321) (lf 3244321))) (node (node (lf 127005875298467) (lf 7527091322972686172188) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 8265042165009354391606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166769830) (lf 8855473103149164445786) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3211601) (lf 8191147084731138834454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11610988677) (lf 100059182333963) (lf 7453232293481722200100) (lf 11610988677)) (node (lf 12416491669) (lf 119858310889512) (lf 12416491669) (lf 12416491669)) (node (lf 102157552558725185994768402) (lf 8265123232001670463546) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510795824) (lf 7453178234893030866952) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 981884780365135896) (lf 936859785516154954) (lf 1677910037)) (node (lf 12953575611) (lf 1008923970718318632) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350171) (lf 8412634141893413404744) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7231799293808627335180) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293661) (lf 1008926169741606936) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 1080976072298594380) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772459235) (lf 9150611993433217990732) (lf 15772459235) (lf 15772459235)) (node (lf 3195179) (lf 1044923084412551188) (lf 3195179) (lf 3195179))) (node (node (lf 58827831861283) (lf 7527136358968959959068) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928551710733) (lf 1080963973643927606) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664621465800) (lf 9150621013826612281444) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211615) (lf 1044949472826228758) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 828750302701420570) (lf 286725)) (node (lf 102815948431523) (lf 8412580074508629049372) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114897932) (lf 8634040096878999814198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 58830516477995) (lf 9150666050922397696102) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 109956800512007) (lf 7453277329477995986980) (lf 112711552966797)) (node (lf 1499191) (lf 900819985864507432) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150566947541339553850) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 7231844327605877866504) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797333) (lf 1080963973643681816) (lf 7453367415764194721854) (lf 2214797333)) (node (lf 35738356260913) (lf 1117010363385823272) (lf 35738356260913) (lf 35738356260913)) (node (lf 120410684874907) (lf 963880277192114248) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 6125012663782550487052) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225560) (lf 1117012562409111576) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 98531217821732469624815622) (lf 125355869110356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 9150666036628746534988) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1044926382947483668) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3391851) (lf 7453277323980437848090) (lf 1089541)) (node (lf 792728653582860428) (lf 8043699236229295472668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 9150639002936354357302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458690218) (lf 909815093914058784) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1712305) (lf 963856087935844376) (lf 909828290939273254) (lf 1712305)) (node (lf 855785096552530070) (lf 1008908577555300392) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 65426780905495) (lf 8043681241621995257920) (lf 65426780905495) (lf 65426780905495)) (node (lf 811091) (lf 7453250292487068925960) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 105558753935384) (lf 1044946177512521798) (lf 120407060603027)) (node (lf 106115221553312) (lf 837769597792239670) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241755165) (lf 8412697192288196706376) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 6494001588452941152268) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 94568469299228) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1117015864433901664) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 1117015860944044116) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211583) (lf 1071984264596013076) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 7453232291282698944544) (lf 11074183301)) (node (lf 62126769446959) (lf 8265105201110486532124) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434569) (lf 8265042167208377647162) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 6124949611188743929864) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 119852807553048) (lf 7453340383171314171946) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 109956800512040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510272537) (lf 1053947873035190336) (lf 6510272537) (lf 6510272537)) (node (lf 7986667575) (lf 1044942874816839688) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 1053952271081603096) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8338874188302428700867) (lf 1053944578929672250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 9150620998433449492552) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 1044946173620207628) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565637) (lf 900814493943660572) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747652) (lf 9150422830154240180278) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608643239) (lf 8855464093750886432854) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 7453223278585886048278) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 1044942876427452448) (lf 13490004101)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1035930175722389562) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503516619794991923246) (lf 6051207670890045292552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 125355869110296) (lf 7453376415266868084784) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 1080976068271767592) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449651839000) (lf 8486529200181396406336) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 14020074998952721350716) (lf 828743704692031500) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4228128799) (lf 126450682986520) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1008916279237279816) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709958095056) (lf 8412697194487219961932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 7453178241490100633620) (lf 3211559) (lf 3211559))) (node (node (lf 126456052375714) (lf 9150404801462079504412) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 9150485880549023481910) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 8486529217773582450784) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 1071957876451164182) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 7453205266386399789082) (lf 548875)) (node (lf 102266125508770) (lf 7527172387765978988572) (lf 102266125508770) (lf 102266125508770)) (node (lf 112713566560397) (lf 9150566945342316298294) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 909801899371872264) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 1026930672914726919) (lf 7453340379872779288612) (lf 647199)) (node (lf 11437512784544503578646) (lf 981884780365135912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820741) (lf 8855446063959214129210) (lf 6241820741) (lf 6241820741)) (node (lf 1085498367919587536) (lf 1044923083607244808) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 32437673631771) (lf 918836583665713176) (lf 7674755366246876266558) (lf 32437673631771)) (node (lf 1441187619047702576) (lf 1026943867054456872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 990912328639266970) (lf 1035937872303784008) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761))) (node (node (lf 15101075617) (lf 1080987063388209176) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 136350985551956) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 1035945568885194836) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1044931880505704468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 1062946280693858444) (lf 8633995046589074866204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 864793388674187322) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 909818392448942118) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 1035913683047514136) (lf 7453367402570055188518) (lf 1812111379)) (node (lf 16711622839) (lf 1116994970222805032) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 8633977051981774651456) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 119857237680274) (lf 1026926274868150296) (lf 119857237680274) (lf 119857237680274)) (node (lf 5570601027) (lf 963870387358842934) (lf 5570601027) (lf 5570601027)) (node (lf 15101305037) (lf 9150566955237920948296) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 7010555458514021908492) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 900805692213231644) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1080990365949755494) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040484) (lf 1080990361923141716) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3350935) (lf 7453178242589612261398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3539315) (lf 7231916398394055458848) (lf 73735)) (node (lf 1369155863667154990) (lf 8265123215508996046876) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62128917192781) (lf 8855337977568157040698) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 7674476113383164837896) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182728842672787832836) (lf 128649974317080) (lf 1044943976610185258) (lf 10182728842672787832836)) (node (lf 105015911276699) (lf 1026930672914726952) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510256201) (lf 8412679173491640680512) (lf 6510256201) (lf 6510256201)) (node (lf 16712007864) (lf 1044943974328483848) (lf 16712007864) (lf 16712007864))) (node (node (lf 86322065875085) (lf 963882476215304216) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021443) (lf 918839888643194944) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269373654) (lf 963882476215369804) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375389) (lf 5903633724897170210836) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 1035922482765021212) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747592) (lf 8486367065097252634678) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407143526599) (lf 8855491115348650704982) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342667) (lf 7674593214670058078230) (lf 3342667) (lf 3342667)))) (node (node (node (lf 352267) (lf 3539325) (lf 7674755349754201849888) (lf 352267)) (node (lf 12282388643) (lf 100067101294632) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069898653896) (lf 8043744288718243676218) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943847) (lf 7453160220494521352200) (lf 16040943847) (lf 16040943847))) (node (node (lf 12215050386) (lf 136350985551896) (lf 1044946176036126768) (lf 12215050386)) (node (lf 35738356211743) (lf 123151745450024) (lf 35738356211743) (lf 35738356211743)) (node (lf 50033349713947) (lf 9150620994035402981440) (lf 50033349713947) (lf 50033349713947)) (node (lf 1949918) (lf 7453151215494289850380) (lf 1949918) (lf 1949918))) (node (node (lf 6375596059) (lf 981902372551442456) (lf 6375596059) (lf 6375596059)) (node (lf 1026930679425286276) (lf 1080973873275338824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823778976) (lf 8486511192379956658252) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326247) (lf 6493974571253223391252) (lf 3326247) (lf 3326247))) (node (node (lf 26940786647049) (lf 7896044218846057807900) (lf 26940786647049) (lf 26940786647049)) (node (lf 128657491853515) (lf 8855355989767643299894) (lf 128657491853515) (lf 128657491853515)) (node (lf 132506789388489) (lf 8634112177562782056544) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277145) (lf 7674728322658879438870) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 6125057707475405668378) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 8265042150715703230492) (lf 128655344099490) (lf 128655344099490)) (node (lf 130306155323533) (lf 8855446061760190873654) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900334283) (lf 675621316220600340) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1319053) (lf 85764591550488) (lf 7453250308979743342630) (lf 1319053)) (node (lf 101717107957911) (lf 1080963973643681832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 8855473085556978401338) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 1044925282630533128) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 32437673615379) (lf 1008908577555300376) (lf 1044943978355015748) (lf 32437673615379)) (node (lf 1441187618913386528) (lf 1117015860944044072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869909) (lf 8043744296414825070664) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 6493974566855176880140) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 1080989262411497496) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 1117010366875762774) (lf 126457260597442) (lf 126457260597442)) (node (lf 107598678076771388835266596) (lf 1008926169741606996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 7674728321559367811092) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1044949473094664218) (lf 4630683653)) (node (lf 7449485359) (lf 981870486714220572) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8412580091001303466042) (lf 6375989319) (lf 6375989319)) (node (lf 7584194661) (lf 936845487771353136) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 11543052312) (lf 1044943976341749798) (lf 12013707411)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 122060220711062) (lf 8265060184905422045248) (lf 122060220711062) (lf 122060220711062)) (node (lf 991349) (lf 127555697967112) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 1116998268757737496) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1080963977670688822) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8855446071655795523656) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 127555697999884) (lf 3227925) (lf 3227925))) (node (node (lf 55528088969221) (lf 1026906483658653724) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147973) (lf 1117024660526923888) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1117024657037197396) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 6493974572352735019030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1044931881311010848) (lf 1122313)) (node (lf 16174686381) (lf 8412724189696705167388) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078771788) (lf 8265060181606887161914) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856929871) (lf 5903624711100845686792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10537312389) (lf 102266124582936) (lf 8781559999676346351658) (lf 10537312389)) (node (lf 104466155454618) (lf 1117002666804314152) (lf 104466155454618) (lf 104466155454618)) (node (lf 5704851481) (lf 8265123235300205346880) (lf 5704851481) (lf 5704851481)) (node (lf 1007707) (lf 1044949471886704648) (lf 1007707) (lf 1007707))) (node (node (lf 121506572181645) (lf 1035940071326973976) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 1026926279700283456) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1035940071327039564) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 1044917586854330388) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 6863008536317934354460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 900819986669961270) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071984270166999238) (lf 8855446081551400173658) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3490125) (lf 7305703369191469744150) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9887797112474035109892) (lf 102258473893899) (lf 1044949473497317408) (lf 9887797112474035109892)) (node (lf 12416606373) (lf 112161729380392) (lf 12416606373) (lf 12416606373)) (node (lf 6107619411) (lf 8634040099078023069754) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 6125012661583527231496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 918834384642424856) (lf 127556503666756) (lf 117659959222418)) (node (lf 11732417495893667069982) (lf 131948912214056) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584816600607743361050) (lf 7896125307828606435400) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 15973728446) (lf 8781316788803793485836) (lf 15973728446) (lf 15973728446))) (node (node (lf 1318945) (lf 1053959967663112216) (lf 1318945) (lf 1318945)) (node (lf 43435608825923) (lf 1008918478260535372) (lf 43435608825923) (lf 43435608825923)) (node (lf 7181492323) (lf 8486529206778466173004) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 7453205263087864905748) (lf 3457321) (lf 3457321))) (node (node (lf 1333091880732491784) (lf 8855274910680699322396) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388921925) (lf 1026920777310175286) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 9150639026026098540640) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473755) (lf 8191264178321450680342) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 7231871359099246788634) (lf 1335443)) (node (lf 130303739125901) (lf 8855337961075482624028) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 9150611981338590085174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407411962027) (lf 747685507328426016) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1450121) (lf 864776894657298456) (lf 7453277330577507614758) (lf 1450121)) (node (lf 105015642841255) (lf 918836583665713192) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839052823) (lf 9150666026733141884986) (lf 5839052823) (lf 5839052823)) (node (lf 974899) (lf 7453232278088559411208) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 1080966172666970136) (lf 1044949475913236548) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1080990361923141672) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 8634040106774604464200) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 7453205258689818394636) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1117019159478976536) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1026943871886327904) (lf 1646665) (lf 1646665)) (node (lf 128108474425509) (lf 1026943867054456916) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473723) (lf 7674755343157132083220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 6494001599448057430048) (lf 13221568645)) (node (lf 4228243495) (lf 1053928081825890332) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 7527172404258653405242) (lf 1712209) (lf 1712209)) (node (lf 15906726117) (lf 5460866824533992112136) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 109955994943512) (lf 8781559997477323096102) (lf 14161207443)) (node (lf 34638576115739) (lf 1053947873035026472) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120885333) (lf 963875879145603136) (lf 8120885333) (lf 8120885333)) (node (lf 8121147479) (lf 1044939576281907208) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069837) (lf 981894675969933336) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161600707) (lf 102266124795962) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 8855464086054305038408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 7453376395475658784780) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1116978477548240924) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 8043618185729653817398) (lf 128106595147913) (lf 128106595147913)) (node (lf 13208400242012121219110) (lf 8634085150467459645526) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 1044923084546768918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098481635332) (lf 3187075) (lf 1044939577892519968) (lf 9740061028098481635332)) (node (lf 3691405331) (lf 8486529180390187106332) (lf 3691405331) (lf 3691405331)) (node (lf 14027432137) (lf 963872580610719802) (lf 14027432137) (lf 14027432137)) (node (lf 13503521126143666995246) (lf 828743704423596040) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 11543412760) (lf 7453340386469849055280) (lf 47832447000599)) (node (lf 4362575931) (lf 1008918473160097832) (lf 4362575931) (lf 4362575931)) (node (lf 8120967193) (lf 8486511185782886891584) (lf 8120967193) (lf 8120967193)) (node (lf 1007677) (lf 6051198665889813790732) (lf 1007677) (lf 1007677))) (node (node (lf 990878240020267148) (lf 117653516222488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 918844286689706056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 8412679180088710447180) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 6493947549655459119124) (lf 3277089) (lf 3277089))) (node (node (lf 12215181474) (lf 819740899725983772) (lf 12215181474) (lf 12215181474)) (node (lf 99740291179273090748661770) (lf 8412616117599299239990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 9150621008329054142554) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244369) (lf 1044931880639922198) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13758472325) (lf 1116992771199516679) (lf 1044926384021225508) (lf 13758472325)) (node (lf 12349489316) (lf 123156845821992) (lf 12349489316) (lf 12349489316)) (node (lf 14698602707) (lf 8412697184591615311930) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792527724592) (lf 6051252706886319079432) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 18143619768329) (lf 1008906378532012056) (lf 127557308973136) (lf 18143619768329)) (node (lf 12953575607) (lf 1026938369496236072) (lf 12953575607) (lf 12953575607)) (node (lf 121510733373595) (lf 8486421118188385828936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293657) (lf 1026940568519524376) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151012419) (lf 1117004869317623884) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369789635) (lf 8855473095452583051340) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 6125057704176870785044) (lf 3244331) (lf 3244331))) (node (node (lf 10994520702000933650442) (lf 864776895999770652) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 1116992771199762486) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621449416) (lf 8855491123045232099428) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277151) (lf 1071984264730230806) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p41448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427c84b8fcd046a4a6616080b10246492e1018749a4961d22931c16d00da014c11f82891fb239bc7e88eff03da0b040cb8029040a1dfc3be878310a2218440087130e521e24391805f00c6024c126824b00ea05e42238fbd014a3fd23d6c8010f591db68ed812324c61db28f9d0db03da3ad27f0d0a705123f823e7c7af0f9d1d0e42f87428e4f01c494c855b23e61c9a950c0ad01f2038a94fc02106e14a760cf81caa5370e4425a5237a46e0812396c72d01254a6621480928ecb1d9403c529787524a5633b8454a527026c0b044a387b62b2a250c4a30942453a948c7c10e1d1c1602780710e0a49f2947c8430f761ee418b528d877617341cd5209a412024a945c23923b51f3643087cca417013c049872710be1c3c031800723b91f16049920b01c91cae04987270e56217c428870f0f8a01840048382a5130ebc229523180ca48c40c35287851247b2942c20500220472941c02900f14a06917877ea4fb10a4027833124f949fe027927d87520e1293dc7db08a91cc63988092a4f3013c07f80e4a4ef48bc3ef524f81fe493a93ac727012547768ee81d6908f219c42386aca4e706841175271809e07ac016805ea4df0b04179526da45e1e2a909c0ff03da08cc8f6c04f242620043b681d50022001c8f65213809e1c5c39f9212a41348240ec47ab90621eaa935d20d0e8d49a6195842b23eb005c04991f50df9499e4008782a4cb02cc91d47cb8f5e1f2a931c8010e951d963b28092a4c31ca404951638126114c8b18726a4bf00ac027813700c21cd639a80cea4bb0d848ac525ba4620602900c19f24014966027807500c2495e917871ea4ab02c407141ff858207fa929c51508ee14e4279525180de07fa3cdc8670f35493e02781650302038c926d20d0eb9492e4188780a4931f8c3d78724a48f080403a92458f062004391524390ae1ed2380c7010fc5490636586e710aa219c4324777907e1dda3f9c8670fe51ec6124830e8f331e6443887b090af216442b472f8e5e024a91fc2ad06451fa643387e8a30f1dec8c3824aa447065c91191da8e1b0c3c3868798a47b007c00c81cb05051cd639a88610e2148ee14d80eea473080491bc09323ea1df291ac85f0ef548ce4288768a4631d74917c8510e25489e02981ed244d48b607f8180a4570144049920b01d548a64388798a41f1df4907824ca44f00ac02f471d90c21c728ebd1d70499453e35686e7229e21128f0c6ad23c2203a912c06f00a6065c90a9223840248863b3921f90c21df2904d2090ed148760c68326a437014c90a520582c604e404980770ecb1c9c42f871a8e0b1f2c380c0930e0a1cc237dc7650eda1bec380870f0f92481290cc72b012548169028062a42f21443e25215832e075a909c05f000a038a127c24f0125484603a824b0e3a483e4308788a40f481c049520d90a21cea905c73b2413214439552078e5a45fc071424f8e5e093c3c6c7010f19481600483848e73217c39c520380a200b407f91d580be024c8ea870ea4030a640ef51ff90621d228f4d1e90ec947f60b580e2a3f7217c3b251f990c21d128fbc1a1042d1f0642f87c0a3eb218439451f38df61d640c151f1816603ba8f7c73d10621daa8f6c0e300be47ae39c91e990be1c3a8f3c18123cb033c3ad91e390c21cd28f0c8711089477e380876c904f219c41351dd8eda024c380872ea3b7065c0ea51d9817604ca8ebc0930f0e475642f8726a3a7067c0ef51d1833e078241ec67b0e131c2441e47978cda1bc2385c70b0f2d06ae0d481ab0d69465e2999196a39f17ac36647b18f620c428e6c083084d472e08a81428e0f215c38387b5061d47261328280a3771b9c2ae91bb10c9471e15786d0a38b0ac436851c3a2e20092386c70d0f6147061248baaa37f068402181caa37b1ec43c7c8710f1d46ee4338804a37314ac37551b781be0a3a8dac1d10519212642486aca367119434951b181821ad28d7c7f9101a1e828d6c8710fe146ae3f8887110a546a62f386cca34f17cc36651a589e6468e35687f510b221228d0c2d705b209cc108519f8d6a467600f80210b19466e2998083031605728ccc1af0421465e0c4808302b91ef623a847b06be005c3de885f0df1465600c802106d5068e0d181a105b5464e16d9191834208428c7c2fd05ad463625784a90189462e19e83eaa3130cf41f9518790be1e1a8c2c4b50a9d1e9642f87a4a3070e9c767400180120014000842b074e127c1c180e523031f1c8bfc8310e7945f61cb917b8b8a1ad28bcc26704fd45de31b91758d7216648b9c6e71026216443451718346069435a516f817212228b6c52f084545ae35784b28ff7217c3fd5169816603628b3c52f084d459632786eaa2c7217c3ed45658aca1baa8b0c55f0dd50ed61da915f866a0e5a8aec48109061acc8ac827ea2b71b9c187886510ce1eca8acc1c9038200928abc64f22ab14cc37551538a321b5c1ed863522a313c437387f1229f21c4431514d8c2a084a8a5c1a7041d452636b863507b618328a3c6b70d96164c8a2c8551023219c40851438c9e450629786eaa27f1b5c28c83db09ed44f628a84f2a277030c09751398d5e077c2ed4dc1a272369425f8dc0a27313142688d92a26f44dc16f82e313ed44de50582e1187544d636c825d05ce0b7c1625133834e079a898c6390a3e1002897c1d103e1) (q (ReplayFast.packedGroup 6 0x3c921bcc2351d163f8472640c9819240947968ea723e23e24084813b212e3a9c01580af06f103268f8823500de0dfc7b390211cfa3c3c015819703da08043bf878310a220043898723244e01d406480ef004240ba1bfd1f1046a05b4160873501de08d403782c1032e08143be88610e521dfc42887690e261bfc029816d004202ac39d922103da024c90a85b71f3604ec015801700c60dfc1cf83971e7d3e6e2db8eef0052005c031837f073e0e5c7cd52219cc204ec726473580de3ca47c280af0276488217ac30705ea409c84f90c300da05b4160823f032e08143c188010e96025c829873523e23e2a39ac06d015e04dc08e42f584060c1c17a9025212e3a9c0b68097209a0c2439a91f11f1148c62ad83b32461492e2c480248f4f09f48404735820a04dc92d922686f31cd491342f584060c1c04b82f506f239f480787a723e23d9a911c27d20391e9e0cb806f046a1dee08292270e1e217c3bd820086f30de48f887a686f308d40378197058208143bf88510ed21c4c37f8053015e1cec09b8e8b03da00ac90a801700c616dc1948379073e0e5c83447a7846a01bc0cb82c1040a1df443087a702da488c7bb42f5846a4084823816d05820c2417a88610efa4aba817c19700a601bc3bf88510dfe1c4c3b4801700c648541bc839f0b6e0e5c8175221a4960472101c3070406409c84f90c300da05b4160823f032e08143c188010e960254798878981de01b405580b3023a04ec7c54203860e08d41018789204a01b404e904d06120254796813923b64816013803d210207a490851dba3e2443e796904d204a01b40298f89006201a486a80a1077e0f0c86890cd219210ac1ff92048fe3193c114478980a608d40378197013a02543f8900f02ce08043be88610e521e24049873d03d2407481a803d00d2442e05083bf206610ac8174fe182721d123f8c235032e03bc05580b30e761db63b68139026e3bba3b6cf1f02763dda3a2c06f058208143c188010e461cec00280748e7b08d4184824a8e7701bc0b682c125320472101c235212e4084037816d0582027482380951e5204e4101878310021c8c3a5873c869701bc3af875b106221843c0874525090c1e183834b2156437c81590c71fd2014c119806d02d6065c04e905d012a3ce409c82010efa1e0c43088010e521c8c0498075004e00d42b1d10700d202841dc910f0856442a1a5c34b204e427c8618fd900da05b4160823f032e0a24959434b812a158c39d90251fa23cb404e904d061204e4080816d069649340c0473b846a01bc0cb873b1f5e3bfc0b682c1040a1e0c40087230e9602747de81390e7b01d4002811c8e77065c037823502e20a2404e873b201e0c2410092210ef91cee1448171032e01bc0298235058202c4102877f0efa1e0c428886110021da43d3874b23b649bc08e81e9061240f478f9059027609f47bb4563846a425c8108fcd1e5201bc0b682c10162080c3c188010e96047409c809d208d0d2e0b6805305124952183c3072156437c81590c71d7a3fa48798103032e01b411982010efe2144389922724e23e4413e908e860f0d2c3b6909f212e3a7c8108fcd046a01bc160816d01621cf47f092ab024604741839047061204dc7c285630efa218417ac7a705e9158e0378235040a065429ec27d20f90c1e28d84e9009e01bc11a8e2f00e605dc957877f0efa214443087130e761e9c29e90bb0206039424b84770a9e13c42b187f121720bd443883b3060e1d3c030802b028d14f63be88610e521dfc428873b0a794abe037820286ef1dfc3be885110c21cec394837701c94aae160806f046a492a951c27d1f091cf6081816d009e0b04037823524aa1cf4418878104051db61a5823f0eda0a247d78fd91fa201b40b682c1032e08143be88610f4e025c7de922386120bd23b6c23f00a61db473e9027204a07b403792228edb08fc036816d256a1db2931c27d1f151db60b6823f2556430a1a5c34b0eda4a8c931909f212e3a7c8108fcd1e5208d403782c1009e05b4058802904061dfc3be878310a2218440087130e761ca43d3872300ea04d409c90470a7a42ec95783050322158c85c810307660182957c23505e914f60278235012614f408180e4a4c70a249318faea5470d2c951834b00da05b4957909f212e08d416092b104054abe0b6806d00a608fc9578eaf21863f6479882c1032e02c401482050efe1df442888610dfe1cec3b48729002e03ac0ed809325730ca41bf92b7892e16dc1ce90e6a55f08fc0b6806d255e4ad6160819725670814958c77d10c21e9c17c52af847e05b4955cfd11d4e07b495552ad832606e2952d20d0f510dde29e8092869742ac86f902b218e3af47f48f3900a608cc036819703da05ac0588029040248943bf877d0f0616dc428886110021bfc38987290f121c8c00b80630126093403c834b06ee111c883910b076a443a3b6d2a50eda4a8e8108e7d204e3c3c8128053047e07b403592228edb4a94036816d254605b4036823f0eda430c7ec82c1032e02c409192998e920812910c8610f4e0bda3b6c23f02da4a6491080b10eda3a9c955c10323d91db611f805302da01b4160876ca44308fc029806d1fa20b048ed922104054a6611f816d00da07b475392991cdd4aa6321822aa54f19ac37a52a5a54a40841448faea54b01b40b692632547) (ReplayFast.packedGroup 6 0x34685380d11f0a499429e8fcc882742e485985a908260cd41b6419d81621ce491a8851255e08043638499058606741468f918e161ab229ec23101fe14f439ac195005a19d6100928100bd034602781631c5e38b4118806f026e0414057802b00be1cd438787110e2a1c5c1858743101a478c3af878d023e03440c184750a2e14ec27890bb235a1bb43f290bf0cea09323bdc1b9208e025479481390ef6429a222c44503051dee82380930ef649947e6810110e3233c95488b690df00cc0ca886b80ea4914100477b82b226ec95489a6837308c404980970372027474f81ef20fa429c13e831b1e5200a47c2813b00ea1c7c38d920d246a4abc15b8303050e0a6c7e680fb060d06e679481b91f0a04ec01880750e3e48bc04e91831d3d06e68538f290a7a08c401981b88ed31b9c3dc831086770cec19c86b48ecf017c8f583068e5348ec05e82db06050de62a586ee83730654100877f0ec606e2049c093050e21bc1bc8fe0888307ac3b4437990e221bc2208379218e4314796904d0612409409c874521021d9c753872922611d9e796904d0612409409c8745210201b4119920504fa443a3a2c23303d200cc4354379888221bc1198093050e065c10087810f560de47c8902a86f321bc0498287032e08cc43882010efe48cc0ea81ed03d2499c39187810f5611041bc874520b21d9c879437986f23af23a2d02f0e8a41748479111027200f403a8069006a0f0c88347458ef61d14184876d227b09f481e502f9e3e3ce43b3c3090ef51106437902f088207b404e8ea68883024c437902f204a21c479690c7013a3a9c862802902da01b41198053230e1d9c8ef871d0e2e1cbc03191fd210244f403b84412407029486851fd80521d9c3b092aca3bb1f5c425518784660a1c0ea80110326420489e91310052460c38891e30212033a8c1c10900bd44f609d913184fa3e22817c86f032e08cc0498287205e02741008e7d0efe07b49198562a05f065c11982010efe1e0491987ab03aa07b4817809d1d7940be11982c102da0be2438c86f012621c481750df81fe0c1a817c2871fc3437c813816d21863e6e160823b032e3e6a438c09510de024c4389025218e3a9c0b68097209a0c243948f89050e431c0f68233218a3f840ea81930f4d3f86184876b0f560bda438c86f012a21c40494f91a01e0c240b382f690e3065c11982871f223af40f688709f230a1c0cb82331f2207b473e82c102da3e6e95882049f23065c11988718ac61d9c90f82008e7702bc39d486f81260a1c81090ab212e0b0411d816d25624aba1bbc17306ed21b602792308e9708c43a5474584761d12435c06b24211d96035876490d3014c8ee486780a648223dec4790f791c1621887048df7015437d486582ca480a39dc23b0e7507fe03781fe90c710ec2a24861815e497a42fc06b24b121660b292a090a3059493c484f82ca484a426c42b24fd21260359282908b08e4912483f8766460a031c04f00c5017e027805e80c3013c0304065809e0192306c6d50c19183e36a860e8c171b5430546098daa182227cc6d709f113d636b84f489e31b5c27845958d7216522cbc6b90b2d0476036811c83ab014c0ea407980d601e2100c06f0401047e036811e824701b4091438780aa0e1a1c2c055070901d6035807487bf01c41ef438380aa0e0a1c5c05507150e2602a838883b7014c0ed41d780a6075a0ecc05303b103ae02880ea81cb014407240e780a2039a074c05101d1038e02880e287bb01c41ee407780d601da03dc06b00f520d62279130892b1aec24a420580de08121f0c07107c11b2e35b86ca858b1b6416244f78dae13da279c6d709e520ce36b913c85971b6416542c98db20b22163c6d9058d048603681208b331ae42cc45918d7216422c9c6b90b2520c642c8848903f216440f479390b21e4a3bac8590ee9204e42c8812905f219c42247d390ce1f4a3a8c8670ea11bfe42886fe8ec721443b1473790a21cda406c85f24e91be642f86f88f77217c41747b98f761ee23d1c7bb0f451de63dd87788eaf1eec3ab480b901a202a3fcc80d0ff11fb640687ec8faf20343eb4755901a1d5221ec83f087920ae41f882a904320fc41047d5907e1f5240ac83f10291c0e4388702904b21c4412481b90e2206a3d7c7af1069200e3d788028fc71ebc3f14801900220ca3ffc8310ffd1fbe41887ee8ebf20c43af447d90c211f237ec8610df91efe43087be8ec321843b046e790de1b9a425c86d0dcd211643286e68fcb218c37347d990d61b9a3c4c8690dcd1ab642786ac8f072134356477d90961ab2381c8450d5911f63f2847c887b1f6421e40178e06005a37fc6ff002d1bf637e80168df31be400b4735809e1cd23bdc2c102da08ec1794729809e058c08281ed005604dc39a456380a64a2a183c0b100a247f2101c6d724a5032619e839481270c1c06490ab21be40ac8638053046601b40cb820320ba058c3bd8f39027208043be878310c220043948723012601d40138029006a158c75e477ba1be080c82e902b218e025475e82f523e23e423a5d18704010bd60cb806d04661dea101d0c7032e40ac03690df046647c47c880971e7200c409d924681930c1c10182f50192409c84f90c31e6201b40b6823f0582065c102878310021d2c3c4476984fa421a39ad25b00bd1c4e014837f84fa))) (q (ReplayFast.packedGroup 6 0x21b4002816300da19d4000813904021dfc3c08785243e499c90691ff0ebe1ebc9308723060e039408f8183030201ec0e8837708ee1464278824908861fdc32f849f0879000601381631e8e02847a18069077e000479f486d82c601b437e8e4d1e8e3c9401e80a11e8638f477f923b00d202ac4364e3d81423d0c01e816300da02c4034886d87860efc79d92691e7d1cde7268e6f006249947304675816201b472681390ce91bf609c886a888f0344119813d088e4094787900f032e08043bf9267245e1c8c04e8e7d03da00a403188490e6e11340529032888f034409e809303763cb4826809d1d4e111c0818fd124ca04247c44447813a3a9c01481ed0466017c38891e3088e3f4414d926501de3e2405586fc888f00a402f870f00da014c0b5880d088e480a37ec13b019d034681080d1212d04f60498095027a427c81390c31d5e025c829886d0dfa026c8754e2580da02c411c819700a6017c387873923f6203437c80e52572486a436c10501fe3e2c9328fd88dfb058c37e8fd924ca3e2c1d988608ec7156c0c146fd80da08e40cb805301621bf40f5908721de0ecc3b1802b24c51e9e1db83948ec701843878739101a1be4072842b085e0ca424b90e721e217241ce46fd816201b437e802d0056498c84346fd8472065c029805f0e1e1ce48fd880d0df2039490d842b06524ada1c0c68b0dd504f604a8093027a425c8128ea7046601b40f687631f1249947e8816b0162025c82687a701fe014c0c99271005a1c3c38886fd0e7247ec19480e503ae125c1c085b7073a43323b1c763013643423b1d02500da08cc0298097209a058c08292270e1e2034223c42f085a435c37690d2844b0894375413d813638f40cb8053012a024c04b813d03da39f47688e8b02c61d8a09ec0971c7a0254049813d1e92025c09e8e3d0126111c712484590da0ecc1828065241e1c3a223c163032e014c7699265088e3b4c9328844a24b0cd41b54ed3a306042c7694ecb901a1cc438787cb1d953b4e0b1819700a63b4a09ec13d201d21160b1819700a608c40378201108a3b4c3bf921f0b6e3fd4917920d24c202c4032885106f60e7c24b839b2249460e17a8f9ea27b45c40e54f499cfa3d247b392651f5e03fc39a92229e93065c11881052305111e07f8ff5088e09f47e34447846201bc01682010e6e1dfc90f922f24c2111c0314ed587660192769c23100de080439b877f243e48bc930844700c93b2e031800907053a5639c87329c7b03448104e3b894a03aa717c80d24f5389e3d186ac9c4b06ec0688093012a026c7688163032e014c3b1c23100de104c91c46758402058c3bf8781243e48348ff875f24c2047c0c184e90a76154476986ed0a9e3b5424b843901ca3b2c2578e6e837703440cb8231027a07a433a81bb207a416410092670e4609f43b141bb83da07a40cb81bb013a3a5413e91f28e970cd41ce4713806221aa0ddc2310402499c391809d037519d60f68e2e827f0c0c13382da827b03440cb823100de024c172813f227a19d47128e271e3e00a4100874b0e6e499c391884900ea18e4293813d0ed119d689e813f01a2024c0528197046219d438990fd1e6a00a410087370efe499c917872300c6113442447138e26065c118806f05ca0c6c932920f0e361c3c9028029109201d43a5873700c618e4293813d089a0c4471d8e3d21e53d16216842f1e923d12389c1970462484479a902f0e2548460cb82310636483c38981091ddd1c4e387871b0052212403a873700c604ec2268f9e8ceb065c11887130ce9482602f80291e691c4e39a82310636483c387805f0e264822907c19723f648d40ea8205050e0adc1815209a44e017c0148eee8ceb3cd40148674a40b040c77f4f498dda3d228fec4af073944f604b9059012e024c09f913d02123ddc93281031f79461e161914ea27b025c09f918720b21cd489e4749823a1d241025187812e04fc068819704623ddc8c1d22722231c3c817d23504013846837842f085a41d437690709c1f48bc03141b9837203ba39ac2310e6904fe0688197046201bc04982e51c5e40bc0cb823100de0b9404e8e4d1c1e3844100874b0e6e499c39181bb027e3ad4887c27d1d291ca614d8728a20f0cac1c2502f9c4a389c78f82010e961cdc9338723027e40f43b1827d20b11d8e78f876d205e3dda0ddce4d244240bc730413f84021dfc3b1886f006604f409f81bb0c6e1da2879c7b90dcd423e2338696a05f00c403a4e2f812e02547454e2d88ba1a5a39bc231241e0802390c335076e0dba209c42d085e104a24cc6410dd5104e76986ed1da906e605e8280833b192c8aa40d1812606e482380d10e423a7c853819d020a12620cec7211d3e429c7178e2d04620b942098f290e6e04e4014926500ea3f340ce871a88271c8474f90bd03de429c83e92a3082641f27f0c733019d3e168d684f08827010c430839f07620eac1d98413215d067639c819d21bd1c868538721020e3e1493281011f991c8611880951e5204e4437907d007a058c037873724ca01a47e680a100a242e438f8075000e00d410090af243e0ee4930842b21651c7e05881630e3e1c6c390920d0e861d7c071811d03020a1c3bdc2b7060a0c0a39bcf2902723e1405780310a7b01d438f8737019d03460dc904701261dec0688e9e89333e1407f92651f99) (q (ReplayFast.packedGroup 6 0x2e41ce87498b9e1ad239bc7370e9202cc07782871f36042c82e47499d6a1cdc085819704720b0410287810f561d247de4eb5a0ba03fc7f44e618212398273ed06f085a41c2730c10b1eed21be2c686b48e930a2417c47139fea10bc7fd413f9fea10b47fb41179d2a08e40cb807b000221ac3898e7d1d16045c73e8eb504720264726813910de443a08bce8b02c6398408b80f90e9204fa74fc54b0acd3a5603d87131d3e21ac0859046908b0a5c39dc341067e1ad238fc7cb07051be60818fcc888b01bc11d82c1246d10f6297841c86ef47a40eb436d8ffe150a1a5c33b06d50c1e41887f509e104fe75e873b1cc1045e73081371d1501ee1b6800100f6045c21e90c5069607ac8409131063204fc3948fd0827f0c6404c8f2d204a04ec0578377060e0a1c09f443d80f6431403d90c706da045c000834b03d6420413e80991e5a40940b68f890276028c053904d21a21d8c09d80af005247921bbc02906ed0d2e81280991e5a00a402f87110e3a01d409c80a320990bd60c9927123d20752100c26504fd045e000807b013e3a9a03dc36d0002065c11c834b040201ec04c8f0f0052029c38f407b85ea058c08b81eb013208e40cb80a31e3e211403d411785ea05bc0b18239032e01bc0298099087a110c78f90710052017c38791fb246a486c10285b7022e1be4376832920ea16ec8fe9068887b026421e8239063a111221ec2f502d608e418c920f0e1e017c014802b013210f477f42f58472065c029809905e938961db839685eb029c7698e2505ea3a52769c06f24713a5605380a31c2138967a28f42888b483c387920884030004222902b0402059c051900e84030d2c222800106da026405182008e3f1c7c1d990328403080481481eb203a09f48078f0f0472065c7b3814100f51c7e8888060840308e40cb8e250401111e2a586f2888b0d2c1b680010132028c05384451e72111c82e44458e6e08e40cb806f00a60b04102877f0f02487c712922f23fe1d7c93081eb108a1c7c00280af00c23a54769827d20b2111487e4ed3a07a11148494e959eee11147cf48458eda3a5413e88451e693a567928139207938f602080d89c4b08e403780530efe487c917923324c2017c032921b005e00a41cf837b0b6e3cec8af8f3e90e31904315486da37a0c3a209c64122a90d2e1b680010696104c04f8e7c882708e40cb809f0132028c0538e4d1d163b4409c816308261d267378eb524ca1d6c73082b7015e1d22209c1630472065c037805301621d2415b886d06060a1c183917f08261cb2436c3191d69217e2be85ac908b04e482c475b86320a6c18147358c7a19ac314444382c605ac7de434b86da08e40cb806f00a6000404f80990146029c73e8ebd1d16393439b8ed1058204e41a58749040a1cd40c18005243e1c6c930844300ed1cde0b6816320b90db60009021212e1c4c74f87371e5200a43ad836d047a42fc05390b910be0e7c1d783a9217a42bc85983350f0b17241cb436d8002408484b87131d3e1cdc794878510d6411c0b1875b0052013c036886f20fa029c85c836d00c21c3c3888715101a1c743af80770886060a1b6c029009e0e7c1d783a9217a42bc859804b0b520cd4422836d0e360fd403b486b81460002422c06d101a10bc21690bf0dda42ea3c2c7131d3e1cdc7948029212e408485587850e6a1c6c03a4785a0421cdc79480010eb704e405190468e8713a409147378132000239ac2c104761d0c91a871f00220812391c6470dd51c7e160816d02391c4e04f80008dfb191c8aa467581b202dc13f465f8ab6114a049c32b07050006000809321b5110638e875a8127000404990c486ff0cec1b741bb85421ad209ec4af073503462be862a8127000481480d1032e08cc049820124ce01bc02980010376058c09c86fd0e5e01ec01380351d6a43d405090fd085643e41dc80688127000481480011e6a06ec06880010126025475a810b02c607b4119809b108a43f2000c093027a000484f90c306fe1102223c239032e0bd2220cf31213e08e48139053027221bc843827d1e62409c82981391f1600c4083909f0472065c057902f1fc10dfe86190271e620274757802906fe3e2c9328fd902d611040818e2486ff08e40cb813b00f50dde74a80ce80f700a44354001827a024c06880530466111c00090251e1e01bc0cb82010efe487c917807b1ece49947d7816524c20ddc73e81ed005203fc02f437784664094787819700f63d9c01d8069221640d203dc1410e250006000807b1e5a0ddc08280ff1f1249947e84377805204e40f6805f0e221c7403a407b8466065c03d82f580521bf203dc1ed05ea3bbc9328eff01fe1cd41bf4001800201ec0808fd124ca041c7c4407b80023a9c0bb823300f63f4414d923b0032476a03dc0011e5a3a9c03d8027006a432403483c321a901ee0008f2d1d4e21c40f4908121aa00f405090d1027201a41e1871f21920ffc03b400180020ddc01381010e6e01ec018803500d2197c9328ff907863fb232fcfa107863e5221ed2651ddd0dde0cb82330dfa040403dceff24ca041c7774001832e058c036823300a621c40f4886d00021cdc1bb8139006208043c0921f24ce1d7c9308723030601ec221843d24ca02847fa443d81423e7a1bbc0271e8e3bfc93280691dde0f0c01b8f3a8003014c119819703d2) (ReplayFast.packedGroup 6 0x19bc6124c09856e13e42a58513181213e423f854b19a7334c8554dcf8c3a35861a283ec99a7152c92184b3031621aa604cc090a32145c28d8d5b25de2902604cd9b0a4a148c52992ef1ad113e635e86bf0d8230246e584f91b72152437986ef25960b9418086530cde334c63c8dcf05be35846c985250a464bc26b0c5290d7e1adc91f86351ac2118c2b3523f8d3e1a6434d86e70fca1e8c41282c70c1204341e9850c89f31af435f8dcb0d82302434f869d0d321adc91f8cd325c20b941808c7905be4b8c29b86ed09f2160c97292f30c5e1b9c3f287a3235a0b1427881f907a618b2979c5830d3e1a74753862707a607e427891af05894b9628985190932358227ccc791b9e13e48a992e51ac14b8e37786530cde4b8c28c851b25e3358452592ef88c64bb60c592cca5c7373c5ca92e71ac2193c97152e78d321a6c1ed863525bf1f64415860889f3373c8a98d6108c64b7c16387a10ff213cc27c851b07a6292c041916ca5c31afc34e86c10d7a48fc6698dcb18121adc37986f10a6e194c33792e718f209b46e784e905aa0b5c0fc810d25c2358489f914925d720ac3fb52e188c64bac10880850c9e4b82975c01f03ba4ba607882aaa5cf373c16f91531ac24b8c972c64f17294b8e23184e9172a0214970cf2f22d94b7e08681152336292a91fcc0905fe063c91f52dd90aa20442c851a58a361b5c12e811523494b6e2ba85771aed4b6637886810d994b5e33686eea58f18ec96352d5873a0f32969c03b00d14b461aa92cf8aea1642966c5310ad54b2e17f86f2a59311fc284908709714b1e1a98590884b0f9c21252b78af64ada8eec5730c76164420087d7102d41d62d785ad009641d241ac51f23ba20d2962c6550aee1822961c64f010e08aa960c36106ce009294fc019253d4afe0d98592a57b204c41d52bb83a242a21bbc37700c54ae629b855ca56f17942d652b58d8a15dc8a752b385ca1bc2958c5af0d6209fa957c44d0cf13fbe2b986b9229d3c0633886ee9dfb3fbc78083f71df93fbe1fc83fb1fdd4ab632986f4a557191437552a38a66108a950c2e525214a662c1866f0c593d867b88f6102723b9a948c6530de14a2e374822aa50b1b0436552839ed604e476f52818d8249fe35b9240a4b3045492c527b90ae1b2a93cc3db09e149d61728446a36f1b1c8db526f8dd20572935c5ed0d9949a62e186b4a4c71f643848678a4bf190c375479f90561e7a41ec83d0fb1496e3ec88150b2149660e89022a4af20ac305525590aa1b2a929c5750b2549363cd8790a48f1c2c42e5245813e0c9a921c54b0ad12126014806124ae2122788c141026e3c4291cc66b0d2548de23f854d0a2148c60d381e0a44f47ac071522595e22b641a98ac6835b06b40d786b4a4471ad40d782daa44301bc118872ea4370ce41b885e506d5389619a8e24a42b16ec1c4521381621f12908c3ed07e614ac855520f80e210cc406520983d64ab2902c10301d1480e2a98542a0cb154c2ad9064a3e70b4409651e58432476e0d0820ea307008406c51458c6e42e2898c59922234514365510f871a0092812c47f2049165e2ba8596a217012c1bf50f987f20fdc77550f58cf61c2442d4e619cc20e0a878c1031db10a4e05280971de10a2e145869f0525439e18d828704ce0c0a03bc3f900ed43862ea81e6a1b70ecc03050d781820b3c2a68132a1ab02b40588edaa1a71acc868c54b0965433606081328f8b01443e2411d82d6047493580e4a193012c01250c78b0a1ad2862c2530c9e021411550c385a20c0a85fc2d1041d42f6299808702c142ee4f682e3185d42e62b98592a167206c40750ab88fe142a84fc0b50259425e15782a6a12718f43755087867a0e5a840c81310510dce322869686d30da400e8372a0fb1f64384867ea0eb0cdc1b54f498bda3d22838c6b10b6541a63f6884a9e7718cc79d505d838a0a0a82cc5ef0b5941361338282a08f04a40af503d8fb220ac30750358d5e16bc2d6804b06720daa819c20b05b540be2be8624a05714ac1f38508a05314b4812c1290a153fee3df87dc9fef16042bf80249fd3194c3774fe18a521baa7e8c52f09313e860bb85689e63145c7984f9b831611b42b54f8ba4860c427c4c2e50de5102e375840b0acd3dde21f85668e9f48a43a74f678416189a7a4c57d0b5d3d161058f4384ce0b5279fc2550d253cee038806f1e693ce6171817d02893cd62ba860e9e6311d427b482180a61f2490b91df243200340eb44418a56143a0c0c5bf10421df203ac181088201d2797c3ef07e60cdc8b34f298e3a1f0a792c3852522018a78fc23704863cba769c4a90e26140c0c5854e8e3700c40288ed310b21ce438d4ed3828201d275ec23506120bca753c5830c493a5611a83090e5e1eb41794e7d8a620582730d29100c138461d583b121c121ae05d812c8e6f193c21247138a0644ea09fc47f0a52151c2844117806a0ffc03c40d18c7e034203dc12d0262030c2844001800201ec08b809f1d4e028c085904c822f01ec08b886b027e042c807413f90d6000403d8e95022e029c09f44438b16492a09fc7371cc21c4c7088239032e014c03784431cfa03fc09f92389cfb08e40cb805300de39f491c47138e6e39843898e11a4ca042c82c47138e6e08e40cb805300de110c91c8e1101fe1bb438947378e6e398275ac021016e)))) (q (q (ReplayFast.packedGroup 6 0x190c3df52d187564c82534c16f14d1485631992d0884b14ac2125209805a482208ec439242902c6058811c9c5b191c71641ff847607fa431c17510c521860828860a6f714b49c541a983524dea9abc04b26ad0cb6214832ca42714cc90945978c66165a962c631258940962969024a71b02ec0774f498c8a3d2242cc05110b140be31f902ea333187c8cc46fb8b761bea9c5c1290a194e2609493878a161acc16d5385848a0c92966c18d25994e0e17f86f0a70320443b940d38926034a395c72b0006003c730537f80324df6010836ea6f70a540f15379833e078a9bbc73b072d4dd631b8590a6e715f431f85aea6e3099c16b4f258c4219c237dcf250df513e60cb84f8a6df11fc2a684b0a17715348554dffa1760b7c17089fe9b070b7c1708a00944f145c5134d7b86ae165a6bccd7b1b0618e431b8d789b0735ec6ff863b1b0535ee31886350c6635ea513c5250a46289a9b6c8a51142135445a536b92c2146c4525369932e256c1ab896aa6cf029c051856ca6530ea499453658af6175a41fc2db0432464a0cdc19b107e3b5a0cdc3ab03354d8e1ab835515894d866d883571b014d7e95e867a981b030c606535d8766156c22c535b832608fc0ea5359973e0d5c5c25357843216a49aac1a103954d4e2178764a397146c8e553518d6a0cec9a7c58700494d3619a8394865b0cb41fb83dca64f069c108507ba0f607b4993534b817648ea9a4c6410b120f9431253478a624c627fdcffb198212fc6724ffb8976131466547bf841608a21afc3ad07fe00d4215832b1ff648fc3e192170f7e1f7c1af84d308a53fee1d683ff006a1304263835f1ff6114a9a2c4c1098e13346d3534380d200741ca53418c76164296ec6bd0ae64b74365533f8c76451a7d0c5bb1f414cf62998160a677192c8a053398a0a04ba99bc1650f894886928926724414cd614390c2a6671ebc3325331882a0e02997c4890d694cb62a584b6a6570c6c8268302a653445c1d79128a64f07ac84253259d0e3a341d08e888e030a24427436d86da1f1a22bc70108ad4c8e0f68233101a1f14387800500bd4c861d89116a63f065c43442f583d60bd298ececf07463b1a98dc3a31d594c6632486ea9da348cc0eb4e4f9da20fec72752e382524b8a830d0610752418a0cdc3b3225106660cd81990e054c5e3e3921722fe486400580e4a62b15d43198592a62715ec2d753118d5e12d2759ceb31d454c3e2ff85fd0af616ca986c5730b21403611f92869e3b1bb48844f0d9e1a403409d8f1c9e1b050409b8f0ca6171ce407152138c9e021c2134e7382d6484a721ce411cae38fc09c8e549c833904721813b1ce539060a081371c814c26323863d07d93c9600a80071e494c1e37682aa85630ac4367530585661b3a981c64d0dd5074e938870f03a6203284ec249062d3f0e24f8fc2a0f741ec0f7909ca603396407e8e66a5ff07b40848f80a5fb39ac07e8e5c9f730acc3684e6d81f239b27aacfb901fe04147aa4fb99ee203ec7dc51ef83b647bc0754eb383d23aca97dc0ff020a3d5a669ccd31d1d4be629686eaa0e319340e2907104fd4bde2bd85daa5eb1c543e383a90706002403052f38c42188c2eb4ebd82ce3af237dc6fb03ad4b9e8de8310a5cb085c971c26d05ad4b862968160a47f0cac1d183829f4309040eb4725886613b419683fb07ba1f3c39280789c1f383c3ef4de18b9a4742669d05703da412a207c40f184b0cdc1f54c0d8a0604ca604c1ab03bd29a6276812294a7120444ac3450d69224e19b804900491e86282918a89f308e40ed43fd817e12b407b414582e203aa066c6bd0d821adc27c844706f2152c066814507fa224c63587a109aa313a449c4f90d6e1b0435e844706f203342a5814507fa0c045fe87a109aa2f921fec6530a2614bc298852907fa0c0461289e517a22fbc60682e325cd0ff63298c9718b6321489b866f25ce326a0a2d2cb05fa2f12066c4f9088e1b0415b80cd05c2051429889e505fe44da0a2c6c109f2111c06682df028a152c3d084d507f91e86234856687fb2f9417f8cb0828b2ff417f8cc8819b0adc27c854b0d7a334c066814507b229920a2c4f9088e1af40668cd31bba3024172854b0d3e1a7434c86b7022a0b1c3d087a30eaa1fe437384f70c5e0f4c0a2889514a635fa0a2c6bd0a5e36bc6bf83fd028a05dc26a856d08d23512066c4f9088e0de40668cd318120adc172854b0d3e1a7434c86b70cde37844498a69022a0b1c3d087a30eaa1fe437384f71f4214bc6d98d8307fa05140bb84d50ada11a46a44fa187a618bc2a588951b06294e231856b012e45b244ac3fd1f420512449c54b07b314c40c592e50ad50f5e0c784630ad503366698c0909f2111c1bc865305ca152c34f869d0d321a6c35b92f30a5e14c49708a53247e224c44a8d690c6a1b9c3f2884b0f4620943f682c5058e18240fe81fb021e04441ec83d724321bfc1ac80cd092948fe297853114a61a7c34c92e30dd2180415b92e7022a0b1c3d087a30eaa1b9c3198d7b247e15b404d80a7045608bc0df8216a47f14bc2988a5325c205dc0a180cb247d4bce27c854b0ace13e4978c54b25df02942b452e58316026c92152e397364b9c5be52e19b364b9c6ad524382ba39f405a8132a47f2614973895a94a7294c9738a3099a70adc27c854b0a5211fc6694c259842) (q (ReplayFast.packedGroup 6 0x414ea7594ef16a22dcc1f783db11be096c53c817f0492414c05294eca9df134c47784cf2916236aa76c3db089e43aaa75cb8d176e522c26984cf129153a62f186cca87b17bc92ec26729b6527c322943d20b216bc092925ca9cf120435a54e584ce0acc13f82812326169c0a886eaa9c70abc8e454e1a35a13caa6fc4bd09ae25c2261c4c309ba257aa6ed1ad2981536e06b81c905055366955864502a240d414186b50afe4562225c44f0896344a7c4c5371f11535e1ed913f09ea1a9ca6ac5372865534e96085aca97b1b1423a8180a8db0d9c2d852e984da0c04a36947f281a1bc497491992979534640d8836a99f148c6b954cd96aa092453f54cb833e176a9d6d3ad05b541663229058a87b17bc32294af287a09cc13a92c0a347468c89f477f832a1bfc3bf9250a99315ec2d854c78722175aa0ac645282952ee32285b49acb3594a5d54c588ea20caa61cd752952376489f8df6a98311d489f53ada75a0844a5fc01b00460daaa5ec4ab0d6952eea5d851f0a2a3542a5dcd530a32365aa57d4af232616baa5cc57b0d6952de67a851f1a15527e2c0857f293d40962a69024a96752cc9dd54b589a2135426c8940a967134c26b8d38a96330642678be6a95f1ac42c0946aa957147428b8dd8a94f529c66054a99bb211d46d354a789b6328aa52cbf509aa2f729ddc9911296133c4b6538fa94e4e3c9dd94a4a91b007c244948ca94f52aca5494a6a95b14546ce54ab9b16369c2648d0aa95312fc26a8d18a39b02948e654a79a7212f46e154a59b2a130c68a54a3a9360b5aa50c4df098a136c49e549fa9360094092946aa93b527426684e11a3152764a084c912e1526e13982750049526617e8322a92f056c04b815ea92b1b5c36a8de2a92709245e951a185fa4682a36c26d060251b4155549185aa466435a548f8fca46b489f548d84e6160435a548b8be21b325bdcb7b0c6a18c45be5489889e112c6965487976a18c45db5485976a18d45bf548383120c92a1ec5ad287a16d29e7c64b279d4ba613682d505ae4c9c09292e8a90309b418082d6a8ff09b418082d4a8fb20bca3dc7b3062d51e6329867a96f72ecc31c8b7a97532ecc31b8ba8a8ef11dc2785475a8ea146428a8d74a8eb376428f8d6aa8e7161c35a5471a8e2376428d8a5ca8e314542908a54a8df215ca18546da64e0b52a34c6af28d151ae10882da9407280c28a8a04a8d307742ef546799ca148450654658c8a15ec2f085aca8c7518c519851f14b9518e29385211ae95186a308cb70a4e2812a30c51f0a4227f2a2fc5271369517631a86331aa9516e13686b4a75b4eb41085459970614545c24f3f8c923cfaa2bd4570a2a146c51c54579b2e148451b47078e0e1b2a888c63322224b3aa2ac1b3228d514e23a8dbb88e636ea527c525149d473629991cca8a320043e4544f83be177a9d6c5812759293e28b851d149d5136025836ea89713446924d658a2e148c28e8d64a86f14bca1b544988ce1a52a23c829102642e2a22c5dd0b0e077aa21c5230fb1510640d8852a87f15cc35e9146a87b1ac48c9543b8a0e1ad2a1cc5e70d9d50de2308566a86b0e4425852df8ca64b7a920c6c50d724902a19c6ef0ca61822a18c6bd0d9550be0218088a71314b49c4489586862252a16c6cf0bce17cc69d542b897e13446de54278c66509aa14cba90c762deaa13c63516f150962d985af0bde0daaa11d423284a288c28f8a38a84b14842938d52a847148c28e85251451508652185271ab9507e0be8768a83b0914114541b83d20c3aa0cc6350c6635f2a0bc3450b1950562bd85e10b5d477622591dca8270d5c96e541186ae503e31d92dca81b0c04379540b8bce175a81ec6352079502613690c6a80f0cf41f65405878e00fc1e74a47897e291aa01c47527c1500636a85750c664ffe8b98592a7fb1b542ba863325bd4fee0be817913114e6e9cd8a06a7f318dc96e53f7825e00841f953f590524fce40992cea7e3007c099527ba4f620a29f7c48100493cd63198f34a7db209441b53eb868a0fca9f4c3010ded4f9e052815ca7cb095c34953e3887e19e29f0c6d50aee1af44239254a7bf15ec2ef53dd892a1fb440b53db868a0cdc2d653d9a35a045479853d7842e008c1f953d589a2135469a53d389a2135469b53d18d5e12c29e7c363256d4f3615393cb817604ba9e4c30103bd4f1e17e86f2a78b294c1f953c38fda12529e0c5730c6e496a834d06909294efe41388390cf140f62bb903ca77b01543b2538b89a64e2a9ddc4c509b6341a9dcd16f0d694ede0128275276b120c35a53b3890603b425c51aba3561b2a9d8c39126dd4ebe129822ea75b06842d953ab8bbe17642f58394a753116c2b353a786c616ca9d2c4cf0976347a1b2c45f06ca109a81ec6d520794e8e3cd9134a74318c4701539f899e13446a0539d849241f2898c35522614e6e0bd892ea7331ae48325397899e12ec6525395834e085a9c9c217003e04b29c8c17d19e54e3e26784d10976348a9c5c4cf097624f2994c4c512bd447641592c4a0cb1b54319857520793e8e70486371c013dee7d185530ab641942498f7a9f473e8c88e855520c53e8e2498fa30aaa3de2921c53124851c960168724888b05b422240d3806e034a8eec35323b9480e2169202a52f10bc94b4d7b8c6635ea990c43f2651472e17091ca8f7f) (ReplayFast.packedGroup 6 0x3fec66a54f5897625eaa79c2b522f135ee26989088b2f35ec2cb54e584b2520a9afc35706aa340a7c2c3571f09403e3bc81f69f0b0d5467d4b9f90321de4897460d9f0a203a058d00f016218345cf535980ba07da807d00f01622e8a911c3531a15429639687ff0a7d403e85292230c1a18cc0588b8517322ddc9ac88e507b6135c3668b670bd6469c9678ba1201e2e92974c3910bb9429605885330e463ee49748b8511ca2ccc5aa8ba509ae2d9c36685eb04b629fc0f28ba1049219540e886712149494e319824926be494aa46c81910221ee441c830f254219ea911c12924465232a6fc813228952360588b8511ca02c42608b90a87315cc42353eda7da4fcaa14c2af2871509e023929c97532ea4318863317554fce2ba860aa44711fc133922328d543ae36a9173259d02c687580b0a51f4a3c33f5381a70207da92ed25d061d408695e867e816302c481080b116c2495e26e88dea30b1e1425b50538fb215d492b44c3a716130a058c0b120a5238e2bb86c50caa20de0e885be82ab153c78040b182aa02c409485158a2a14745c140b182aa145428e86e504ce02c4306946b05b606b45c1826726e20b6c8aa902511c6117c172862f0a6650a4a138349083605740bb8b5106221ecc40892ce82ab18340aa8837170d238e4b284c71b1920de9748837024a03bc094810d02aa099c05891550c8e18bc47186cd0bd64f145c186710dde14dc22f948d06920edc9679185101e11c4a7048e3906e04a4086815504ce02c48aa862f11c60d245c18b8104064fcc3fa51dd8a9e1bba471d4d908be523241bc15504ce02c48aa860d26e251ac16d8023264e06b40d791dd106e2e1c22f81f905ca191c3178533285214dc376942727560d2420d815d02ee238aa14c6470a6650a2a13c5330a02509a8eed1550c8e099c16d81f928d6008c9b882e50c5e14cc36690250bd64774338808306921bbc0ae853702ee2e1c471c575259e203c40b8819104a202c3dc860b0aba2e3433b8655062a33120aac60d11c60552a6cc89507e5527e9758608a91b14cca13c083083d5006011848891c702c48aa862f0c8e099ca00810d0252238c26984bb11c1238e36685eb1e0214cc29b93c50106117c20f8349259e203c8d694c511c5500613380b122aa191c31785330c1a51ac16d9497035a031ca009025284e12ec2698972a84f14cca1394298dde14348e78f24a84f11c429985010106117c20f83491d155006133946b05b606b423880b10c1a055413391550c5e14cca3594970046031c745834923bb14cc1f9808308be107a745ce8b092902c605890eb85fa099c1598f43291a068413f502792d234442658d908163409c05890eb1706409446f8b6109962e028d0c129292d43ae0589020a0df134c49150278162409c5c584cf20cb134c4a3502789d20fbc058860d204214545b983db204e259426e8d0ca04f409c8d48b6123ba2e22813c36908de096c225911921d60d4c9128d130492328a810c4cf203b134c46d500f901e20949624fcda84e50a2058c60d234e02c2745c7eb102a4b3a41bd46b05b6007c41b4d7ba35a203a475c73b073920de0118489035902c63288d790dd6144c29680b1021a23ac5b98b83171635ec41b86cd0bd63a2c5c64fc78d725002745c44f0cf219545c44d7ba35a2094a6b48eb91d61944375852d11c611d413386510dd602c40a8828303660434807913f0fea204c6bd815589a6239a058c6510dd614b41f7851304ce4ba409a82b7234251ac8c982db003e008c0d6828303f24c9c077916f02aa055c24b86cd04b617ac7e68b7317062e2c1ed8fc71d1602c27e3d399170d3a2e5c68fc7089e0404081906f01423a2a7e6c3ef11c623ac12d8fcd201f134c46e4fcd8d760f6c26980b1207a41944c940b19f8e02c4810900f204e4074a4f8f0e9f8f3f347e38fbd1dfe3f64a4fc30b0e891836a4f8b8504ce1834094919322f2527c2969481234242eca6c84c38986341c263893aa93f099c3068129232645e4a4f852d2902468485d94af29b3522c15a54afa9be34642608940a93f134430681290a5a42ec9c584d30976522c4bd460d833a1832a1ec4dd1a29497638487b68c1b49745c2860d24ba49ac5d384d5287a2d9aa46c2fd04223d0a92ec60d291a49745c784db287a2d829d6c4d11a5d49762f68267275a049492e94d8a91b1834935943d099e13445b853ad8c8a4eb42f794aea4f7194c8a4c5370ddd18365bd8d6504ce18348a4927b23420bf40868f4303f24c9c1088023035e1bc43298671278e1ad4a468537095211c42ed85e5293e13cca7293d51b45527e6cb84d912f949ee8a48ba322922e148a48b9922922ddc1ed860d229253bc13394db04b62d5453f949f049213545b394f317421af493d92c4a9e7179435a90ef06860fc2a78c48122b153be26c898ea9cb1fd43fb885710561b2c34d860aa29318348a494c389be237a948c4df12d54526268860d8c1a53bc8d082fd29ca04347a18df71bb235d4a6181f90fee20ac9489148a9df18345d38ba317320fbc5bb83db174a096c5aa8a7f0492522c2378b67089a43aa306c60d1706238e26988e28c1b183482954ed89a636d2829cb8b11d7134c475460d96f6414ca72860d29d73574269895c8c1b539417e8f4303f246840868b8f07b653043fb882b25221832a72d4e52609))) (q (ReplayFast.packedGroup 6 0x576c2c953bfa77e1822b08c04b2b4555962a69564a35f46bc27950538d72414a572c63915c9583e318863515cd5836700960b8c763612b04c6470c9e096ab03c4a9035958160d581e2ac0717347125601ab4a083aacdc173093a566aaffc437247d57f6215849f247d57ee2188331070557e6109820f035e1892afbc0bb267138ee0b98e3aabeb041407f8f52abe715f431346918cd61a42af8c66b0c4d57be38a8060abdb160c7b348358c7220d2179c23f05e5468629691a08407045410155eba63202c2af4c25d0519579e1d2911eabcb45cc9a055e381f603e474755e1894a3982aefc25d05ce0a32aeec6331022209c85c95dba7e606cc0fc8228ab73192412a86909ecf190c7b355b38baa07829d4c52f275154b631e95b28e6f021c39b55238c66548aa2bc52d2a594fce31993f2949f293ca2b52cf8c664b3a212c641084939b62948e6ca62f1934adc41d380a6074a95ac6d52569481e02892069d2b059c74a52ff80a24c5a210c1eb25fd107e21086e9083d57661d7802f00c14bd63b5871500be001c0eb4e6181fe4bd41d4917f10a2004c0028e60abaf01b473955d58a321e22ae4c5292b914656024919501b1574e124915aaba306cc0fc8226ab9f19b42f080a70d215736024836a9f173e2c3654c0797f6241460384d909ae309c5f186cd0bd6469c3384c0786f21304603432181460c82ae5c18f064957262a4856aab8f4f5468884db1b455716ae28e090c723612ae2c6310c6a361a9d7c081275d00fe01f8068ab87189cae0d14b0bbd56fe0769310ab7b09bc9da55bb820a03e473554b7a3f21c42a58d4b70a3a148c67d54a5a94a52c2adcc581037e16baadbc2710265528e0128125294556d610b822cab0b0724ac2554384ca431a7aac4df1aa53a16aa184bf09aa3292736c5472155397e7aa8e851cda397aad9c6690c4d56c6ad88da70a3e3572ad8c51d0a4635d29f8d3f1041d56be09280d502bd56b65a8851d16a956ae28e851f196956a623f86b4aacf09acab355a783420852ad2c2670501568e19b8024aaff55fc62384d518c555fe268957eab430fc42bf83370b65567e57781d11b415676072800b1019566e05680e4ab330954117559789a22442acac34307d5564e05f93ef01ed564607882a8ab171abc2d954a5a94a136cac5558faa1653c69da94f0ab1b1294739550b84ca1ad2093c52d090e049c1f6850e9b77542c6dd8d9cab172f5c5ee84d117cd56168ac95712b09562613786b4ab0f55c435a558581aa0a02ac1c02b00c1560619a9570a9431914abc8214a93b5284a4e557f89b63102abec2a92af702fc35a540384ba1adca015579841e18aaabbc5af0d6215fc2c082832aeb0354012557184d209ac012426f84de55c2ab9cb71174e133c5c753e18d6e4f82ab2c47f2ac955c61388024a96752cc49d84df1a1552ce26c84d112814c8e0299322a87b0a14141826505694eeea5993bb287a369aa9cc8bb09be2a9a6c4cd892a7155be75b90dd03da42a2ab6c48304e21ad2ab5c1c5045d55a604392a2854b1acc15254b1a9622ffaa53d4a71966332c2678ce4a94f529c26a84d119511cae02a872a816f02dc05c86b48e6f14cc39b556782660562ab2c52d0a11558e64592bb154d558637e86eb0a5a0faaaafc0bd096911160cb84449c6b38d483e555d81020572aacc18b2487020492153878afa190c10586272ab204a429693870dda0b62aacc19d2ab1556e228948919f155662be8643041618ac1f58337038a16caaabc47709ed5546040822a997f32fcaab84d7097a24a265fccbf1946132c4935539aaa2332a6c4d539097e54e426c892892df362425f84d912dd555e49184c119494dee814937b2aab12141f65549aa9212fc26c8976aa7713344b55539997e13344934d8992c213346c45027aa76409aa9bd5392a6e135c2608d22aaa736dc4d284c11ba5554666a84c1126d553eaa784d509b2236aaa7cb6109c2237aaa6d54d09aa13644a3554d9a2213844b4554589aa5512aa5d54b097e1364470554b9702133446f55499b2213344b45547aa8e135425f8d1eaa8f34442648d90aa8b13844af55439946132465f5541aa82135425f8d16aa8336242648d08aa7f0d54875553d88ea145ca70553baa7625dc25e8946aa77135c2608d1eaa7336544b684cb1a2954de4a584bd12f554d6a9380b0aa6736d46e884c113452e5e5c78b97098223baa98c0ef096954be6528bc901be248aa95c1f92a5554b6094850e8b2f165c89f552b87a6183aa94c5670d061bbaa93c53108c654960c5856eaa4715d4304552185fa0b526dcc47508e636e2a8fc47315f5543e1ab950eaa3b152c96b55198a965462a8dc2fd088d5466298818b0ad15386a7087e4aa2f544c0585515856a09faa89c5310dd55446a8885170a323572a88cd9d0a4635aaa87c3551a0954361ab835519f13e6e2988f9aaa1711d423b8d94a5d74bac89f43df8f9e0f7aa84c60925d613d2a47c6d50a32523aa83c6b5269f16149a75505a8e60092a81c12905ad4ba62f492e8a9fb120486354c3898a3632058d4fd0162530c26c88e4a9fb530c5c240b1a98602c45d354c3a9fa530aa80c66d29ff1a44053868ea9fb134405894fb89a623baa6ed4dd101d4fd69fa93f2a987530ca7d522184624882a7dc0b1171d53e62358694a9ef136425f89709ff7) (q (ReplayFast.packedGroup 6 0x4d2c25c47bb89c659a44c486b92ce20a843bb88e51ac206cc15782ad287a24b432c898d242a25041c892cf06ae254c1a487bb0b0a161c92995bf0049494e02080d7045a08bc10b80a706024dc49fb841e8f77177c3b5c2990de1196613285830c4e082c75395a9276a539c104891707a625f401286d905be145c06b87e527b222aa271c8c92ce6263c6b0966913120ab44968249055e264413288e5054259c435c88151022204c42d88390d9619ec34c86bf0ca625c4271898d0b06189c10595a9122e25f44b182df0a2e1e22271cd612cd226244648777055e2644b3982ad102a216c36586bf12e259c44c7892d0492204441c867f087e1a7433d88190ef206cca1e80c70cb21dac0fa805707662504b28839127621c541e4897d0fde0d2427185171d151daeb398d612cd226244648777055a0abcb38898f125a092440888390cfe10fc33d86531322205442d86cb0d7e1a7440b87ed036650f40da82870b6e07340ed876b0fde573c4b880c7073e0e449d884e30bbe25f428b84950b0a161cadf8349004a00ec1e44777ace6263cb34898911923584b3882af055a09944c8892d04921ddc2ba931524a6451c40c88110ca61afc3bc883912e207dc0f8867f00ae073421f83b312820e442ef83c90d5e56fc9a8804b009250f23bbd673131e0924b3489892ce216dc4c685830cde1ddc40c88150ef2216c0f886cb039a57a435f85df12820e444b847778b32164c34d86cb10b61ddc38481f703e219ec33f95d9048210bc38787bb0ccd35866b086d1132159f61a1850107e535861508d61131a160c33786271d4e59f447f82650d6a0d0c10091c9008e0684b3fc0b7004959f61508d61131a19bc75383d30dde1bac29b84fb12fa515442a9284a8ab144c3f984f108ea258a6b0d4552cd226242ba96712cfa23fc13282010366232498a8815228e216c35f8d6112e159f64729669131215d430082a12ce259f440a8593036609fc14282690dd656d40ab80410ce959f6360885b0d955156b3489890aea59c4a2a86c10d7e23fc4b8826d119259fc408967d0b2559fe42a8d60a8ab59a44c485752ce251548bc567d836645e2b33d09f08810a86150864f11c944662928962854359cc4c796691312254c4b18357223225042378369089a447cb3f9681131a5a0c15085c90ddd4f262a690a2a233258cb3e911907220a844c685830cde599c37842a1a23259a44c4895312c60d5c37492cf101e2094b4186ef0de612e49e480210b0a539c15080eead0714dc2a696758c1a25f2b33c3912c431ad42ef9433835659d29e4c60112a659a44c486532a460fb41ed897d0a9a142288cd6691312254c4b183572ce21abcb3f848108fe25f488c9667279226342ba83db259e18344078537104a50ca9e4c3910cde190c37896210bbe18b40d393c922954466b3489892ce6263cb3f847f12fa12044a9896306ae473c4a0846f06d2113488c898d2d03190c47251198c020f6c1f89118acff258cb3ed4af29ee473c4c8567b840e0b6ab3cc66f0bad59de3299382aceb0a7c0ef567391ca1924a8085e90bce599ab38d669131218bc31d86330c6e23944a9898d131e19bcb37c257236559b6134827eacd359a4472966b8c9a071498956698bca178cb33d5cf13215996226867eab9f57a44a055bdab7a00922f0c66d0bc21914ae7868e9ac3080414080472cca24b46b085850b0e009407682a928d3174cadf4d619ac2011c35a80b729ce00944b19469072252d26b0c1b30ca619bc336898d131e1b2c92986bf131235844b8566585fe0c8e1908322abd313544b150a38cde1bba845d0210b3141fe33785d89d670744af44e97a0fe3acc74b507fa0fe07b40f5908aa0ff41fc0f790a2acc729e41248b8cacc309e416d5659ac8207bc12556538a5214c4097460d8a2e11d42ba835726820f6c306527988ee49e2a1dd43b05b50b66321820b05b20b5435880c1267218aaa96c5832a593c26b2c96531e11597e32585b4acbb02d405c850aacb747c48b481c32c2510f6230843c8cd319a4753565982823c22783c141026e3c1ab2bcdcd133e13046d846fb88721beab2ac6c503a2577a386d13505ce1c32977d0dd03d242a2805d2ef0acd3dd635d8525105d3c2e785813b026e3c6a785cf0b0282402a7b2cf651dd93c6678c8ee09ee704e47af4f639ec604e47b94f659eea04e47b24f199eba04e47b64f099e3204dc78456538276401a795c1ed1e5559060169640aca300b4030564f82160404735564d82160404733564b83da4bd2b24c1ab03c10dee02a837b1019591e73583ab1fad59160d385cb03c1590e29f80ab09d204ba936c1ad041d092e936824a9f5b059c7d6564183de017ab1fc33108620e12afac25d058d56eeafa95bb1cb958f64ae8d6301be2fc2b1dc6432a2558e652c88af02fe2822b1bc57b0bc616bab1ac1a703bd58ce05d80f0ac630cf41ce562f84ca0ab40238280ac5b20841c28869801e0054434562bac5605fc0be88a6ac5724a40bd8a008cbf0e9c32f55f38c7e57cab14c6490451589e29485490a15589605980f2ac4710a422a4d618af6563a287c6af1ac2143ab10c6ef0a9a0faab0fc6b309655876b0d88e509a2237aa7dcb8f29f62e9ab0dc4df09b22e125cbd54b172d586624184b4ac2f0ab48e4561585c220bab09c2ad0401576e2ba88151056) (ReplayFast.packedGroup 6 0x1bc07f8165047207ac432900d085a10bc77496d51de55c1607f925181de3b623bdc2312cb21dec9285703adb644ccb80c5cb1de95bfe2578ef2adfb5bb477856fb8ba61ad29c9cee724023b7a8d8c3bf1de9061e1688c0d030e3bbc28293d70266188c8d84187adf60b446068051085201c4396875f05a204042ad8727030e04d418291f32726430c00c80210b065622b7dc051210e0e5c777802123e6040409a8726adf300440eb559d8fbe1f6c906959cadef0efc2e68396adeb0adc09a812cade73b6c15b812c847701bc11d9218ade308ccb77c0a71dc95bb61dd8ef4add707ac773829d1dc1432619d90c8adcf0e9c02a842900e2027c77296452dce1f7c90c816702d23ba477996b72dd319dcb6a56e7a42e57ec24b96e702ca058c76c96331db55b9eb22805500e210a440687db0852197c87c96e5878600fab22c231046608dc7718ee12c8a3bdab71c09d052638fc1d381ef005a018ab70c42f1ded5b7e14e8ee6adbb474c76f56db85323b9a98fc06f263d5b6614387e19dc619868618eda865307b471f824fa67209042dd84390cee5b5c71f809d1dba5adc1d387df0fc2485c4008385071219841948331049e126c3008eef1de6198c1f656d7848207b41d486faabef10ac99cc0a11de14a1e2829188a3af08cc02991d6a44320043f04e2fa6963b9a1bbc003001a0dda1fec0f707fa02f43a447d59db243c494347d1a2aa4ce2331c17702ca058c76c8edb267a57da127c00f046e19dc21580550e6238bc3f187af08b2093c3314405a4623b8a199c1ef1dbd093e28f833106560ccc00a800f085601547098e150c6a10143e887d5104a1f64307824f05be4882b69c3a707563bc494bc0a11c7d1f261d58e3e82435b5c76e80ef004202ac05e80bb2da603d476d8ee5092e05bc0b68ef31dd2463418d8eed0dda027414983a71dee0c0c71f86770a96153415b8191026a525c29983eb1dde57ec3e187c9242e47e440087df0242198c1ed9296adaf058c9c68edaadab1bb477b56d3a71a3b6c0b196d181463b72b67c5bb065610e41c5530f8bca193498754b5876e1e12a59c08102c1320e36a8c82a7774eec26dd4b3296a138426d8962a11340ec2ad9088ad9b229445584d111695b2e13f91c92d93011c06c56c789b2137c6cf56c598da134c64856c399ba134466156c189a22cb27b0d431288253ea784cf091ec106ae25481aaa9f715cc2e04f4f820604240858f4e9f3f5874a7d4c838dae1b646414f97a1f23e5a1fdd6c11f3e0fec77856c187fe0fdc77754ed93464236a768df69c1f383c84656bf81fe03a2b5ed5b30baa008c1ce5381a7024c52b5dc165093e03a2b5bc42b0ab60e9c22c500580de4012b11c04b06e142361fb96229e671f1497f801307053cae84690a903d63ada728cf331e563942b5ad6b72d690b3635a82cd0c555ae6358827904ee09a41358347009a0092b5bd6b702fe05ec4d656b7957205e44da56b5919222f40be8896ad673e3c73181ed1f0d5ac6060812cad5f5aacb56d6ad146a135c50956ad8996130450856ab91425aa645284bd114d39060848e40ad4f0b8c16f89e8ad4b18ec5af56a385663282b50c2e3138d5a7e1598ca2ad3b0ea41d08ec6ad3714942938d56a91f18d4a47549f82fa472a9fec84b0eaa050a941c3db0c6a527c27850058476481a800c6b927f93dae7b78f17027640127add2831eb53c4e789900102763daab4cc52105c21b640be947cad2f043c08891f49ecb04ec78a4f0d9e1a3d92b4ac2af0d9d060e09c8182acf3160cb3c569388fe1442b48c6d50c6a149c417444180421214096844099af290c28e8a5c9407280c290851b19ad5a3e10587bf013208b2b46c5370de60b942aa8314ad1715343775689a2f2569402393daad0f0d5c96756858c6e19eab41c70b10455a061299482aceb0a844c551e1a3c21642978d2f11d3d59ce2b9925aace318cc8754f8b8d823e2ab34cda109be259aaf4c4d109b2262aa77c4d129dd573e26c8972aa1311ac34b54f7813602541e754998c6a0f6c28c9508a8ab17642ef83910bfd4f6e105820d039520de3628836a7b34f6c1f6432185660bf419042d385a61c4ca4843218642526289ac66f0c4d358616f82e7226a0c3c0fc941c8cb30204117448f85ce494a150d66913121964337898d0aea1b54329848f12c659cc4c788c91ac20a84b3886b90dd6144c159892d049219ec41c8811105e16441718357115645544a9465991ca1bbc29b86f105ca258cb39898f2cd2262446482a12ce21ae432c892d04921bac2899253122e57b44c686d522b60b8c45591550a5a59d44a952538db20b7c8ad46598cb2123e4b1848f11fe59a44c48d61054259c435c8991056a4a14375885510b6239428992530de21bbc17e8537122e1b6441782e111564554296895312fa1834a2a898d07a63a9a929c7092ce6263c15096712cd22624329866f0cf626343ddc2452bb51ddeaaf95308cb30acc6b0448f9ac20abc4c8848f09c753dc4b1448f89c62324b39898f1ac259a44c482ad125a0924157899111ca0994b3886b912c61964329866f0cf62634a5a88390daa4b3c9d8834906ae123ca6c8953105e1cdc17188aa8cb3138c6b0966913121ddc156892d055e06cc472943d054259c435c8659131a4b3c90a83571282254c1c887bb08fe153429590bb0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac010811f1dee16ec19484391dca027c05180a71c7e3b7477881631dce1cb439787050eb647fc4008eef056e048c27486670c020fca08fcef5023e3b8c05e80bf24d2008400f96bf0d6a0844338858d04ae19242cf822e823f008405d80bd017e52dc7708ef524d21e0408e8ee900a63b6c036853f01561ad43768ef302de1cb439891ff0ffe1f3c08f8eef07bb187428541ff85363b9a08fc16f1c26385419884ed14d20f841ee811f057a0b0c30386030a4e12842a241218536048208ec11d017e02f43a38021023a02ec76d806d0a7e05b4a5b8ee100a602f405f87810e5e499c172801f088a5bc4771819703fd111602986010d6a187c222450b87e60fb4295850a888b111477147818f023bcc21b84331dda3bbc1ce8e2f0d691e068fe8eed08563bc43c084311ddd1e063c084650cd60fb23c0c67109f3187435a411d9dee02ec76d816d296e3b84029806d0a7e1e04b8e872d24321ffc90b84f9092e218c77696cf023a3bac1cf803f0f91218e24b80bb1db605b401084af1de6218c90184e909da3bc4777839708be462a27cd71d00420e7477680f5296e3b842dd805301763b6c036853f02da1cbc8ef82e5017e02f400c801f050e13e40ed88670d6a3b8c0c9832925ca3b7c772857d27b64792b8ec0bd017610ec21c84351de63bb4777918d2c611e0677b80bb1db605b417294b71dc2014c03680bf017a14fc0558021003e1ad42c196f11dc6065c1608781040a181477797010e5a47fc09184e907e55c0605e80bb004210ec217843907da3bcc7788eed08be46341ca478180da14fc0558781243e47fc9308123087210d42748eed23123bbab78c2d7042d52deb6f94b6abff171c77a55e18042007c87085d50c3a09c49da839ca96f007c0ef453f8a7e007c0ef853f296e3bdc121972481d703ac8c095faa96f14fc00f95fe8e9b174435a453f8156008400c801f1dc2090411f823304723bdc7748ee51dc6028c04f8edd1c7e578415b949b05a23b6c29f8211107e095c76f86ed0ce23bcc3a380bf090e3b641f980ff1dde49c4a5b8a688e8f49a477a453f9dc208fc77482411dee47a477082391dc6090477b86211dde180411f8ee92bc20b4476d82b704663b9404f8e3f01463b74b788ef10122023405580210aae13b453487470e9a48bc3e7880307c214fc0048331092e3bb41ca839f0f99578677082331dca027c71f823f1dd2028c76e96f11de208e477182411dee0244010801f042e083c30f8253060609c49da86ed2d7e19bc77980bf073a3b64af08eecad7f187c35a52118ffe1512717c61d242105d61cf8553085a1f8c401845307ea462c274853f02e605bc0ba8ed91db638bc77450a5809e154c2169219101a48bc3ed95d925124bfc87883f5067a462c27490a5092e0e74b5f80f50b8a00642439588ad7f013c2a990a5093a03c476c56bd87760e52afec42f0f53029c77842f79dba05941438ee500ae03fc0548ee705323ba4b77830905ee3bd43d485cb245e4744b8e440582e248bc028823b1dc61c3c005880d047e3b84b809230802705c402880ff2c86436c387922f0f821ce4b5f80e3092e002c00995fd1dee5af4776842b109a08ec2db8404ac8705c402880030012001401680e31dbe1d0490691d10f9616dc4268eed0baa3bdcafec42f04864862a04cee902ce5b4291fc1ed00c5197e3e58eeb28123bb421596b72bfa48fc32f86771db2125c1fa8ef71b9e55ee07880f504e255eaa04cef502ee10fc12283bf01514bfe21f8eef07f610a422950d7813a3b743938e73813e3b92393c49d0202014c0388169085a156c11987270e6239cc3e281351006590c76d47dd892e13a429f47cd82160182196d2ff070504f686b8ef5014203de04f8ee52c8a027476e833d1dde01c419a8eeb067e0084778841f07f610a42ad83ad08a6220c3ee87db0f9a2034196816502c613a476c8edb027a12bc07b94090265435e1cb90d72baf5c5c77050d7872a12bc76c84a9092e0e5c2db97331dea17248be8ef70482575cb848edb21ae3ba2b99c0a11de210bcb9957358dda3ba2b99cef70f0a3bd2b98c09d2e5f040476e572dabb23baab95c5570a85024e1d08092ae5310dc776843b08663bdc777833d0f091c3616f870c835b06b410b57278b0618842ec4743842e0fcc15b8742ae4b5b6c77457238b9a0782b90c4391ded57feb8081e086db126c1b695feae3f003c771838b0b6e48c2b8ed6411dbd5c6eb1a806f1dc55c6614381deae2f173477a5715893e3b62b28c23d1dee08c477297012ca15bbe11a96eeae2758d4771571185461ad419d80bf09115c3e1988384ae1b028c772570982e2014414491ef243248ac919801103b547be005800d23dd5c1e8be8ef4add712948f4c6ed1de50ff604f8e3f005a029c7788091085210ac216842f1dde3bb47798ef7067a12bc1ca9631073e0ff42ea82872dd63b840ea91e900c5594604f8e3f01463b740538ef12e0e3b84b28970903c15c2e8f596beaca3027c71f80a71de2028c76e97071dc25944776970b03c159460518edd013e38fc07f816500de013c0538ef10752398425296511de61c3c917880d047608f4b6a8ee8ae17027c71f80a71de2028c76e97071dc2008c07f8165072e0e741cf849703565944779855b0e1e1fec2a15709885210ac2168eef1dda3bcc0d59630ae0f) (q (ReplayFast.packedGroup 6 0x49f477740bd817602f4776413d81763bb421c811f1dc216ec029810d1db205ac03680510a7e02ac7098e15050e09c406284710e5e1cc4903922b10ce477c3e584a70652076c00a819303320e143b89358823f04f40ec801f023e04720ecc0bb1dda014c76c801f087210ac77b8ef1014a029c0f380a105ee38fa09ecef50b9605bc05d8eed1dee02f621c80bc823b02ec77680bd80a63b64036816b015614fc24f922a817704f471f811d0b6e076414380531db214fc01084551dc20a247748ee7017605940b580dd1dba3b6c18d80c10186430c0518ee31dca065c0f681d723f61c3c05e80648177014c76c81d908aa3b8477382891dd204f471f83dd023a16dc14380510a7e008400c80bb1dca0c64181949b04a207ac77a8edf0b8a172435a8ef701863b6c036872f1002199c300883e84a3008400c80531db207641448ee90a7e04742db83dd027a38fc1438ee701763b9418c830329364c7c77190c31db60314036848324160e7c1ca40bb80a63b640ec8ee705123ba409e8e3f07ba04742db853f015600840f680bb06363b7407f92f522fe039424b8395073e0ddc90540bb823a09442e7853f07ba16dc09e8e3f03da4c7c77180531db207641448ee9050e008400c801f0606430c9db8edb072a01b405d42518a7e0f7408e85b7027a38fc0f6931f1dc6014c76c81d905123ba41438ef50a16475c128806d060a1982285c11d0b8a3bdc0108019003e19cc33b8ef107765af424193b724da085c1bc86430dd611bc2048ea684a3475c128800d1da21e2a22ad717023904f68d8845500a6008409e8395090612ca1eec0531db20f7471f97310a15181e0ef8ee08a170f7471f91b1014204f4778842d1de5115602997311db10f76029845521e20f7222ac11d1dea17342e48ee11dee07b421787a91dc90f761ee808f023a16dc0298ed90a7e02ac0108065073e0e5424b80e522fe4bd4aeb43dd83b2014c76c84551de210a4217842d1dde3bdc77983dd1dc21286144973488ab0084055808f00a63b64387873901ca125cb768394823b00841cb96fd00420e5c1cf80531db210fc2858ef3023a38fc87884a1011e05940b8816b1dba3ba476d80a31dca3bd41db8eeb2bb21c643f196e908aa0fd43d083fa8c0700bc70784551dde0fd43d044a180420e74029811d1c7e43c424b8ed901560394250917f085e1c5477b95d91dd652d477a411d80420472285c021072e014c76c8173085a12848d88e3e894300841cb839f073a125c0298ed90a7e02ac25080e50f8a45fc00195ee8943014c87843bd89423b620ecc3bd1de24a5c2858ee5004207641cb85b7072a014c29f90f10c0645fcb2595d68a171ea41dec02103b20e5c2db839500a63b6429f86071de61bec71f850b0c0643c41d98ee50e7e45fc1de91df0e2a3b84030800703b51bee04e972f0279142e01081d9072a014c29f86030e7e45fc87891df07661c5428583e11dc1181e01081d9072e16dc1ca8483092e014c76c853f015605cc216922b00da47bc76d8ee101825bea285d5d91dd61116b018ef487bb014c00f842f085a3bdc77990e12bc209c4943967d01890ef600f83dd088907661de8e3f03b245fc38a850a877b07643a087e3073e02741de83b91dba3bc4775855b25fe197c739450b80a63bd41dd83b721e25cb477843e183da48fc00381d483b3014c76c850b011e05940b584451dba3b6c772809d0182030c71f83e11dc207b430181d92df9180e0298ed90156125c87880e683b31114772853f00420e742db874903b23bdc3b786772665142e0298ed90156038c250d73121e238fa222c0531db214fc0558021013e028c71f8edd01fe0594071920722fe01b400187151db6018406080c301790f860298ed9003e05cc0b2816b1de63b7476d8ed301825bec0f043ddabfa56cc77b416f803e5c6208fc28703c504768d88396817b0e7cb8340bb873e482a029c0bb1db602fc05e802107ba3bb4029816f1de612bc222405380a63b74149811d1dee028c7728677085e047ca5b8ee101763b6c03691d680a70f7477683e11dde047477b94b70042014c21d842f2e3a5c047798ef10b0612bcb5e907e80a702ec76d816309420f84777811d1dee047ca5b8ee100a601b429f80ab0042007c396872f23fe200498f86671dc618043a144a187ba3bb41f08eef01763b6c03680bd0a7e00842db9631072e3bd48c6839f1c4a0eec1df8ef31dd63bc48528e3e87bb047477b811f296e3b8405d8edb0a7e16ec21c83dc87c3047477b811f296e3b8405d8edb0a7e10d41f08eed0b760f762508edd02c60f72250c09d05260e9c37d8e3e87c302fc05e802107c211161ce86b50b8a3bd21f0c11d1dee10d4a5b8ee100a602ec76d806d017a14fc24b918d1de605bc27692110e590f76b69962c823b047c08e8ee9296e3b8402980bb1db601b405f80bd0a7e02ac010801f0dda1ad4779816f07ba3bbc219920f09da1cb439787310f0e47fc3ff91df0f9e29a42a282b7092e0f8410b8ee3263e158c2db82870ce20c0c339830504b2094477243e18c02160c1f0839d06623bb208fc11d1dd252dc770805301763b6c03680bf017a14fc0108ef5023e3bb48be839f076e0eec1df8eeb1de238fc01781ed1dca028c76e81630f9a42943878ef3101a1bb4b70411f823a3ba4a5b8ee100a602ec76d806d0a7e) (ReplayFast.packedGroup 6 0x102222ac0532dbe03ba204cecb0006061a1eec02f075e018a1c5c1651db90a5e02980ef052e3b9a06ec28700a6037492843858b7602f605e8ef686ef13f4097436d86ea0f22196c27721910936118824c84a358d48e9822c8353004c76e41878752018a0c2d7051db901460288ef481ef0944096405181423bc40c28ed900a23bdc0c38eed077e17243c29087004603dc77795b31de6435c7704187813e3b94b2280a11de2027476e81851db2003e215816502020e9c24f81a9001e3cca028c09f1dca59140508ef1013a3b740c28ed902ca01442178677030e3bb408096b7093e56720d4c101074e0cb20c3c0a11de210bc329809f1dca591404e8edd030a3b640b283bf1dce06a4770836d00de01c40368ee31dde3b6c0649087092e16dcb848ee9030e1bba1b6c3bf030a3b641b686fb1de50db60508ef1085e061476c8051013e3b94b22809d1dba059439888031dce06a477083bf0cee155c22b83f506da3bbc06487dd23150db604f8ee501423bc40c28ed9013a1c9c76e41a9877e1734b7b81a90682539c1cd4185a6720cac04e8edd00a606140b4816702c63bcc7748edb095e3bb4b738eef0cc614141f58133059e294a0c2c1851ce50cae02980f0830b014c0c28eed1dce0efc9a180ef00d212b414b801d22f906160c296e51dd5061619583a1013a3b7421596450ab63b9c02a809d1dba014c07880ef2476125c1438ee907060c243e392170ebe1eac90c81851d7a01b409a96f2865b059424f832c865310ac1d0910683570bdc1ce81ab03c10bde01181e084a30adc75e40139dce0a1c14e82991db2004c774424f805a1f340318edd03de5c32102c1ed0466014c917923300ca0f8487881e7850e03ba0bac33508b23bd433b94b51ded039638c87e30e1e1ce41d981ed0466014c84396311c4a125c775865f02ea3b7477984af09523b6487881d91dd25ba40f3920501ca3b9c87390d50d6a1e8494386170fa1079e047816b0c063b6a0ecced902e21f520ccc3ab07623bb47128eea827b15f42d940bd814238fc0538ee51dea3b9c05281991dc207b476e813d0216019438b878d117e0eec1e08eed1dd61cf477486ed1de602f40b4855506d906662e581e5053a0bdc76c416fa3e63b6a09ec3b107563bac7768123866a52d208fc643045d03060b4920e817b10dc77683bb2e5102ee0538edd1c7e3b9405d8ee10dda0bdc77483091c7e03fc04891d32cb23b7a05dc7012e69014e01080bb1dda02f476d80c10186014c21c843708623bdc7798eef0a0a13e41f9405380a63b6429f80ab03ce04f477b8123023e3bc414980a11dba38fc07f9336823f047c0cc8edc823f02ec77683a7027a3bdc08f8ef302de027471f80531db214fc02881e702460764765416f82de3b840cc8edd013a028c71f81ed1dc9066609e8ef70246079c0298ed90a7e02ac0b28198827b079c05d8eed00a63b641028ee5014e3bc41278edd1cc204f2127d70d040b02ec776816f1dc216ec0f380531db214fc194811d02ca3b7404e80a51c7e5b5c77841e781763bb4029971483b305c4b9a416f817a3b6c06180210032007c0ef81e12bfe562208fc01f023e3b84b8c811f1dc205bc0298ed902e602ec77684a5017a3b6c06180c10a7e02ac915806f00e23b8c77782d1272a188c35a41978b6e07820b7cee901763bb405580531db205bc71d87410f96483408f8ee102e61294028853f245608ecb8f416f823e05bc770411fa292047c7728123032e5b42091c0bd1db6008400f8122832f047c77280531db205cc05d8eed094a14fc05587c501fe04f604f8e3e823f014c76c817301763bb4252853f0156047c71f809d1dba065c77b813d033304043e2413d803e01bc0388ee31dde04f43108216832f014c76c817301763bb4252853f0b760ca408e413d817a3b6c05d8eed00a63b6405582b705a23ba41448e3b254a3af208fc0531db205cc05d8eed094a02f476d853f0042007c0f6811d0b763bdc08f812380de01c47718eef0c42085c09583f2823f014c76c853f02e602ec77684a5015643c43e2411d904221a41c540bd823a02f477b811f1dc2014c76c816b00da02ec776853f0156027c05180a71c7e3b7477880ff0856563490384a11de504760298ed902d614fc036805102461cc44019261243e047c770811d1dce0a247748287017a3bdc3768ef3027a3b8c08f8ee1032e02ec77680531db2129405e8ef702d614fc01085450a8613a42768eef07e60fac3008613040a0adc181831b1dba1bac2ab84091de104f605d8eed00a63b6405e8ef7023a047c77082891dd21bb477984a502d614fc036805102461cc440180210a8a13a42768eef0c420fca091c0531db2047c770811d05123ba405e8ef701763bb421b91e8823b3b9408f8ee101763bb40298ed9023a10acafb82931c7e213c76e411d9dca047477480bd1dee014c76c816b00da02ec776853f01565bac915411d823e3b8408e80bb1dda014c76c842b1de202841498e3f0e023b7205ec0bb1dda10e408f8ee10b76014c76c816b00da014429f872f0e62477c3e580bd02463b94194824f1f4238fc00a80070716037c8ea412380a63b6408f8ee1017a3b9c1448ee901763bb421c816b0a7e01b402887310f961cbc400926123f204f42dd80ab00420c6418182b70cce048c30084e9013e38fc0538ef107e6))) (q (ReplayFast.packedGroup 6 0x1a060c0631dca002400580151db2014471f808b000e05cc0b28ef31dba0a4c03287190fc6030477696d72da9030600a8ed902ca3b7414981731de605ac76d80090016014471f80531da6030407b8eeb2dd2180a07bc04b066a470a060c0151db2059476e829300a20ecc71f4065802a3b640b28edd0526014476a8e3e800f018c7728009002a3b640288e3f009e203490c91d526461c3c9198007092e01940eb839f06fa16dc1cd8eec8117005476c80511c7e01bc036808b1dc63b6c99a91ec80c7002400580151db2014471f80a31dba05948f68ee7050e0c64008806f00da1f82008c0151db2028c76e8165014e3bc40288e3f009e203438780628013002c00a8ed900a238fc02781ed03d63b9477a8edf1dce029c05183191de23b7407f81650182203490c870f242e57640088eeb0012001490387c503a2125c4268eed066a1e9a060c0151db2028c76e816500a238fc07f806f00da5b6408e401180a2436c71f400b802a3b640288e3f009e3ba40b880111dca029c0518ef11dba03fc0058ee105120bd477a81211dbd002e0088ee500163ba402dc0511c7e474c76f802d002a3b640518edd01fe029c7788171009e58d4771823b245e436a008c00b00a238fc00881ef03da05a476f819f1dc100460288e3f009e005476c8ee902e2030490c9233241a20343ac870f001600bc77580f71dc20a24806886707c206140ed85b700b600440c381451dda125c3a540f78016014471f80f7005a5b7207bc00b002a3b64774817100a238fc02780c1101a1c3c0178eeb00a64754b828edd23a60662017c0511c7e00bc07b40c180163ba400a8ed900a601bc0388003001a3b8c77780c11dbe0684b088eeb02d203dc38791fb030a474c7704185851207520b4c0511c7e07b430340f780a238fc02983dd00be0a4c0c240c18016005476c8ee900a238fc0f780c11dc20a2443e40c1ae36002e00a8ed91dd205c40288e3f00a60a1c0608ee1035201bc038800b1dc63bbc0d380f71dd6584476f81691de20a4c0538edd1dca03fc0f3416980a601bc77181a700e23bbcb088edf00160a1c00a8ed902e2014471f81691dca43c40f3c0e323d6590207bc1a90016000c14380151db205c40288e3f01ee3b9405380a31de23b741d780ff244e018207bc1a900da3b6c0388eef00de3b8c0058287002a3b640b880511c7e014c0f382931dba03fc18480e3249e1cfc09a87ad01ed079e0ff87c11dea069c918972303cd07fe0288e3f075e1f6c77a92311dce172c2e382951dee1ad494a850707ea56520d4c287002a3b640b880511c7e013c40692190e1e1d6490b920d03b605a40d48ee51dd60f740f78ef51dbe37848e881e79dda16dc19441db802a3b640b880511c7e013c0298ef10526029c76e8ee521be0c2474a8edb2dea48b20d4c0151db205c40288e3f009e20343878053087e05a477280a91dce0a540ba81999dbe5b8c2228eec82eb067c864416980a238fc05181a881830a1c00a8ed91dd205c40288e3f009e030480682f503da3b7c77a8ee5014e3bc4090c11d101a4864903870f2466001400895d900c2076c77583a90b6e3894776411d814e3bc400a8ed900a238fc037800b1dc6038c9ab917f1dd61c54aec40c1877a00560288e3f002a028c76e810b08aa3b8408e8199018200540518edd00a238fc027816903d63b7c773829b1dd2059c11f880d00de3b8c8f28175060a04820ccc015014e3bc4195842b085a5bfc776417588aa3b840288e3f02d207ac76f8ef5002a028c76e80a71de24d5c10c8eeb04b6576433986870e323bdc3f195fd26b905a622a8ee1023a0a1c06087a5002a028c76e8169056e07fc7748167047e0be20b4c4551dc203048fd811d050e158c77187fb002a028c76e80a71de20cac24b80511c7e479476f819305ea4d6c1fe808d04823ba477b86ed2e563bca090c4551dc2047414380c10f4a00540518edd056e0bec774816705e5047602980ee8183014471f801501823b8438780a31dba029c77880530766042c12795d91dbe3bac8e980e5833e0a8c86440c18e1e00540518edd014e3bc4195849700a238fc06081eb1dea3b7c77383b302161f34aec80271dd64d5c2d48ee30e4208e4776842b0e560484a0440c1802a028c76e80a71de2014471f80638766042c03240158656014471f8ee508aa3b840f680151dda12b42578ef300c61c3c3ed8ef501823bc421683b30aa60f740ba8eea8183014471f8053014a3b7408580652c82017c0cc8edf004e0e4c8e1406380a238fc06083b300c63bc2060c32b002a3bb42578ef300a238fc77284551dc207b410287df00c63bc4216855308a611640ba90f90cee3bac77a8eef1dee0f742e480e480c71fec19580151dda12bc7798ee508aa3b8411980511c7e125c02780a51dba05a42aa80c11dde150c2a0843b2dda13a477b90870cde462200acee508aa3b8411980511c7e07b4195849700c61c3c3e091fb2da604741c281d7002a0e1a08ec32b092e018c38787c12da63b9422a8ee10466014471f81ed23f6014c778842b070600540f381d480c7014c07780511c7e3b9422a8ee103da0cac24b8053050e047477984ab0756093c0318edf005e0a5c8b890c91dd5047611980511c7e07b421b811d02d23b7414983a7030e0f84004871f0edd04760288e3f009e04741c28ef10752) (q (ReplayFast.packedGroup 6 0xd4c6ad43e1820e1d8a1eec5730d861ab21dec6332a7d0ea62e581e487170d8cb2f4387896612c4076910e870b271416f89c286533b141fc8ec285f33bf47f6403385f20ca45704029805200cc01a8e9086671cec1ca432b8036007c06c4329a44a0be41a88ace8647035c06a934e85f701241bf42f9a6c6489217ac6d92c290bce213852b07e6107a14fc66b27050a5e18186f2852b011c021815e85270d5c745424f81724fba126ceb32d0620da125c60b0f3e0b12121c265047f550ca82423b9fee07140164239816a04ba102c73b073107feaad94891ad1079e315840f0459076e31b913083b3008c10741d787ce1cd20eac5e72a01074e0e981d51d0607ac81f41d583de07a474041d3a07639fc0f690388357007c00c81ca835300f403441a78c86082c1164199889e19e20cbd6530dd506563239140830f17b431e8f490096217a0c2c63320a5023e06b808e82eb19ac378416f85ce05e47c541698c92095434b4145aae20a0a090c357268104762bd85e528d903a62c1801b289d0376b179612818305e418887b90a4e1b9a05ec39125ed02ee92e867a81230ab4191408f83864132046c2ff088d01969a2806509b2137c6c5408babd259a2032d3451b864d142698d9480bf017c4c894f512d9018e13695b680bf138c268932880b725344a984d112b9014e31b85730cf24af42c8405184d6035482e402f8caa19e2016c64d0b650056321820b0c55004e66b85250a42369a008d1cd014a5844211400d8c82193c058400ba95652b46d340098d7654f2003c64f2ad1001673d901f03d6406a001c005050e002477080151db2000c8e98edf2ca25c4a002c051000a000c0038ee5015208dc05e400780123b8400180151db2003477480071dc659449c94007801a3ba40048ee1000e005476c80511c7e001476e80ff00a6069c0058edb0ece00b476f920104325802006c0a71de200247708007002a3b640288e3f000a3b7407f80030122023412196431dee017c38784052615002e16891f3217e04cc29694b280133b9c00a8ed900a238fc0028edd01fe002476f92710e221d849044009800608fc77482331dca0c6411c8ee304823bdc10c81a104b619ac10840078006014471f80071dc208cc120823f047207ac7728ef71dd23b8c77a8edf1dce0c64343821904b5001e0028edd000602440288e3f000e3ba411a96ef1dca3bc4009805a800f000c0488008800b000c0518ee5046a3ba41188ee3046e3bdc11997031dc1000e00a80511c7e000c0038005052610b421780631de63bdc77081d92e69001e0458ee500a238fc0f680071dc100160018051011602a40058eef1dba004477680151db238fc0068ee1000a1c3c39c91fb2dda032484384970b6e5be4428400b802a3b6402884350866002a002cedd001a3b8400a8ed900a238fc07f808b01523b94032800300223bb402f802f2dda001477583b5269a16dc24b964b22fe2142006c0652dba005476c80511c7e03fc0458ee500ca59043878717246a1e340478ee30e7a0034774408f80ca000c0088eed2e2e44ca003c08b1dca000c0288e3f000e0cca045c0650006004477680151db2014471f80a7014657f47788edd1dee10b4214806301fe3bcc7778ee1067a1bb477482891dea17241ce84470ab623fa032c00300223bb404780151db2014471f828700ca3b84045842f08523bdc777833d0176028c76e80ff1dea1724a5a839d1dd6125cb8595d88177000c14380651dc2023c00a8ed900a238fc77281ed21e247b2045c0151db2014471f8ef10526029c76e884f1dc9019614380111dda023c00a8ed900a238fc0038edf00c63bc414980a71dba3b9407f96410e1e1ce40748497251a3bd2031c0111dda10b42178ef31dee17540d54011802a3b64028842b087210dc778829300173bdc05d8ef2800f067c0f08ef51bc2172cb908eec8007002c0018ee1000e0026b6d80151db2014471f81e523a63b7c0f78ee51dea029c05185cd1de23b7477697151cc1001e0018ee10016005476c80511c7e001c07f8ee71dba0a64900932a800f005476c80090716002403287170f1a1c3c3e080151db205cc779816b1db6002c0018ee1000e0044772829300c60a7c0458eed0182037477181a705a242fc07bc11f27290376b74824c81830a4c029819f02ea3bac0cb83288117005476c81731de605ac76d81ab1da65bea031c00900ca1c3c91a80151db205ac76d800b00063b8400380111dca014471f805300c63b8c006939280c747cc0c490c2801b06543bd40098016000c7708007002a3b640288e3f009e4754002802d240e3b7c14391d2800f014c037807100da3b8c7778edb034e0b4485f93950266190c27f86ea8007002c00a8ed900a238fc029800900063b7c0c9800d0e1e1c5491a91fb0ebe07541438ee7000e018c772877b1dc6022c182831b1dba05949168865026a01b40b7408b80a238fc0018edf0326002c004800d0e1e47ec0ea8287000e48d40318ee50ef63b8c0eb80151db2022c86181d302d63b6a003c0151db2000c76f81930012003438791fb03aa3b9c00580511c7e013c07f80dd1dba203418d8006801b000c76f80511c7e00b4004801521e2017a001c01500a238fc8788002800f01bc036800d1dc63b6c99a81d4800700240318ee501820c14125800900a238fc02f80650006) (ReplayFast.packedGroup 6 0x4e5409580ab056e0fcc74a905f20da3efc8398171093e03aa74acf1f1ffa3fcc7f58fdf1e0610bc02a806b1d293c7e11a871b1e963d0478f800e846b3e4c7d28f9d1f1e08d40074f4d850e407c7d3809d239241e404a90211e9a1c6c7ff502ba6ca0ee495b5021853a474a80fc27d2205406e31c8e72a02b14a42a3900aa01b14642bb86552505402636b851927813f061f4949a89ff005432190330dd613fc89d86b49f77147ca2f4fb388da1a4a7d6cdc11bf2374c25d8db686fb0df47864fa98c86162c104862682db05b40b5816502e240220b6cfa902c605b47dd4fa99f5a3ea27d0cfa11f82058c7d94fa182d6059480a4f7784164aa27b0c4bf2a75219e4338a310a4235ca7aac02503c2121ca5c4f2983c23094243874c85ef17949b24117adee173417b409381263ca408b42cf859e5ac27a4ca8114f20d5453a4f3989aa13445b34f33807659fa77bc03321ed3bd6293852314213bce23f84b29de3149c4a64eefa84214942918a328a7b14f47778909097e23ea777c4c109b2302a29ec8f917e613345ff40af815e04ec29e4eed9dda0562617cc2f18693bb697091d8846301bc11892189a73125ca4e8d39098e252a775cb85080a2e32774ca911532134454544238a5e118434b80990845071e32685ef038e4c5c9604d2385c64ff24bdd49d12f6348c26e8dc29dcf1ac42ec4ee588ee04542854ee38c721f92770c573258d3b7e2a486f29dbb14dc8a944018a6e3ddc2004edb841206c276cc2e50ed13b569b983630bf913e627c83109da718dc7f74ed182fa04543cc4ecd822a2192765c6b90c6e0bd2762c2e710da5952760c2e71d7b4b9cb2a4e8b90ca4934b2a4e7f8d7259c23ccc2e70f32219273dc4d3099e2282739c44f0cfd39862f495009ca7129c3794e3f8cde3a9a71dcdb30c6a356a717c54b052d38a61738f8a9c4b04047294e21937e092453641c7838e16b270ac6b10d5e03b40624c9398b618ec6494e138c6e18e462c4e0f872e4c420e3cff7038e16d26f0d1af2be9362e8c59595096930be2688c2e9ad31484a0f4cd785ce1da2534c0c5269d21f635e8f6090d3324429089f890cf147c2938a5a90cb0b9cafa48639efa578c7df485fad62467c096485198a6134462b484f9ab218c46ad484d8d6209c4a69483f89b23d52410cae10c6e2b9a406c9890c662632400cd9f0c66368a3ffc7ff19f6134c49c47ff899e135c4a947fb82fe05e44f947e38a8e50da3f0c47f0a9a42ec43584b28fbf255431b895a8fbb263c49a817d11651f6e6fc939114d91f566e785088fa302743a747cf8cd65a2a3e6c6b30359060e0b181828cc3160c330474388261d0a220c1012d750f8e1f184408f93146493c47c58a423ce2049c42b01251f0632791b88f5b086c8df47ab807a4a7221ec64708791ea62c1907e8f4f0954b1447a581fa566a3d0c63d2be11e7e324959887af14bc1eb478d8c7e217a334c63d0cd11e2e28c94d68f0f09c4abe47818c9256d23bdd3092ac11dbe32294248e534d2c39447678dd254a2264c4c92a6d1d8e9c594ae86cb18cc9fa407f80fe0d923b0c635229d1d7e02391c28eb714bc2b7475985a204cc9f880b529650dde05a815106ed1d3e3a783ab074e0e8c762474f8e9e0ec41d68ecc8e9f44541d98ec08cbb14bc325845b06c61072123c2470cba19ea3a5c52d2bd51d1e35c907c8e87455c058473f8d720924a3e473d8d664f1c281918e8e730624193472f8d8a3aca396c2590e5719142f795088e4f0f443a583ce8cbf197c79f41998c720662390c25d236d1c7ea40826d06024f3238cc51b022a538238bd0f50d951c3e2b988368e0b0b8cae9470185c61e2237dc6b90ae618ec8b992c68cc70b7c93f436f8a921bba022c36906de01148b646618cde3a9c31686432295197e04d822e8c2f1ae435d8d0c8b0f160c2c382168c270d8c82c442587ce599c24380d90092010421244c98c261324aa246138c26133426c8d068c2724ec25f893c8987130ca578d0b12c6132c6c54607896a02cca984603841a06c22e7c5ed0b491716b2482a88b4b19142d7456391b6158c5b086d109a62d9c22386cd24ca0de4868854b090246122b1cb610ab32d8c26088da8aaf0abc10045538b4a17e22a0c11505c205e417391cb0e9e57d229fc24921b9142e1ed92eb0c11141608a95f489d319ac312443b8ae60482048c2ff0121103e132958e8813194cb454405880a103c20484e909a610ec46d85f111cd13e68de828c8877134c45b863709a6147435d86730aa21b4415982af11b6236446a825b0bd623a42b9843b03a2235c0f28e29085a0b8c44c80b1082623742279021024113a6204840f080a19cc2a88b610be217ac5c38a7917121ae431b86d109d2194c32a86f117160b9427c867f089e15642ad8b730c820acc8aa8b5104b606444e483151c420b8c87944f990861ee415988df16a205fc18a44e98ae618dc33d883b103e20dc1578b2c89c714844e444a785ca57d2250c2e50ded115e0be928e885b41f4417855b28f504f631f813c881f1544207842d1f3d1156a7e8024888b1b6412e884688771b142b986370d761b6416f825d0fca4f0424587028873092453a442d89a610b221ac54d08fe40aa219c83b103e20da216c8b704923ee446c440f8ce6598c5a88fb9081315447cf4405899e495a1fed35f1a26)))) (q (q (ReplayFast.packedGroup 6 0x1b6c38b8d3984922b2a4bdcff30daa1a6436d86d705fa3fe44bd85491a5634e469786f102ea194c6968717031e4e124bdc6d712f634e46978d2509be24fa69cc3211fe525ee7f983211ff2153469c897a8d2318f43484ff9a78e3fca7c0c5291f013fd632091b89fe71b6462086d9121a3fcc2698c469fe71b6436a8c4d0dae3114294925f16793fb68ab8b3c9fd74e2481482070545182e37986ef05ca194c16286a90c153f7e32391669f8317e43664fbf8a9225027d8c54919513e9e36b91509f3b0a64b1a44a585a204c2049c4a501253e6606b95749f27178c0194f8f8b06190cae0862c86530ca47254f818a9215a27bec1c50c9a4ac27a3c3f707fe3d1a7bcc0df02d50bc61708718839f09740e782f105193d6e36b927e9eaf3e0c72e81eb1f013d560658f509ea70e948354f4d84ce54827a5c5350dd53d0673481e91ccd3cf60f493009e7304240818f529e5b074cb27810b02025934794c1e91cd13c8e74181031f6d39460f58fc88283334c0a08e50885710ac1c14f219cca03f472b4f1f8c62453a782c6bd1e093c4e124912e9e0b18c432a87169e071b5caea4eff810e3bf6327822e9df71934a894e9583664132534c63b0ae65792512c2df10c9288e31d927e90b3099ca81402f8c6200ba426c5830cde177a3e1c1892ab91eae09487ab20663f04a2b47ab8d660a8c10682da8ebb1ae49e0471d8e3a3b5caf391288bb71ac43598c090bb51d66936862a8e3b4c84b4e8ece8e37032481746658186525a2ebc8e30b57534433d45018c724aba0cfc581033e16ba22cc2e71d66491ca184441a59e4204a9140f781ee089a09dc4411eb504e622c813b02723de222cc003026e3c82229d067205a04dc7cc44419e26050409b8f0487f341dc7a5871b1f490ee679c9572846f3cf4833871b1fe108d60ac80b1026500d601a81a8822f092456340e58d6a01de2809594806b08d413e91d3007a474411a803501b6067c03b81170bd617942e383b9253a09ec15382f71e66460c02f83012ab101de050807701ca0f1a073c0e7244210bc11b86770cc90f8640d85c0877312d498886b300c908d60cf823503c10e26541834384922eda03cc6b90d7636aa037c42907f2114c924807880d701bc03580711e590be612489a6846b028417c819f00ee08d490083c72b661bc2032d4e72b79017e032805e846b0be42e5823485f30a0413291d285ef1ad4151c487090a00920b8cc2919e60b9c64f4035806a474c1519021007a47440cf8281016611541384035a3a6474401a85eb2d2903ae1a19542806b05c48e880a100ee03ac01a42b78d7e49fa01ac035046b480437841838d5e29a20b8c035240247442e586f082d73bf417c816b1dfd00d601a91d304ca474c01e91d1054e05c49a780b5050105c601e91d3013a067c35a828101863ccc06c848502a21d64a3f8132806b47440508077006a172c075c5d5078d00d607291d3007a47440508095013a01dc17b929d04ca472401a94fd2a86460c1a1921302ba14c477d80eb1dfa0be40b5c3ff1fe903ae032805a806b47440508095013e02740cf8f330b8e160c7f88ffd1fbe3c0c7df8fb11ffe3fcc075803502c610bc11b93bc81d70fd477e83ed1fda0ffc77f40e5a3a600f48e8819f0ba60e3c1378f33050101de1e1807681c7288c51984bf144902be25f84d115f901de05080e500ee3ff4050902121fd01de07280e3007a067c04f80eb03c2474c03b929d02d6086c132809d239243243a6902101863d5c7d88f031f7e00c408380ae80ef03ac8e9819f03c217442db809f046a0e7c1dc80e301ca05c4215803d06c216ac42692c12ada3d540c197111eae3fe47d8970f0f861c7403b80951e0501de018813b00ed03ae0cf80ea846b067c11a80eb83be067c07581e0846b0cdc01e819f2b460ee40f085d123a6562413784871e5253641b192f302d64a720b8cff3204243ea073c42f0cee1162072d1d301ca0284073809d20ed039e0cf81e1073e16dc11a80e70e821f2c0b840e7850e0394071809d1efa02b407e849f01cd08d607283b9013a41b20c1c3612582030cac440e581c60ee41cf816501ca474c1438183246216dc11a88590e8248343e5875d056e0f840a08e94856f16dc0b842359f3a10ac1c44183813e47441cf80a1077203948e980eb0b6e0a1c071819f056e1eac1b18265219202ac7948183240247220c1c165046a03e442c918103050ade8e991d12cd605aa0c1c171219e44348938429200905c621582b682d700f4132809504560cec327837081d7038c1dc803d26ca03ac2eb929d0c9e16141b840e5833e077c05080e31f4a0a1c04a871b1e95038e1dc80a102d6039406d81710202038c894849f016a40dc05c80951e9604e425a80d5114d038e0b880b5015605ac072816523a60a1c1dc839f01c648343ae84412062156c0c18e95812a3d02220c0ab02ca0a1c07187410f96067c21581e10b6e0ada1c4c2b70f8e45fc22042b7893e0e220b8c19f02e103968e982b70166039215bc27d1fc909c605980f082d70ee404e906d014241dc215819f013e474c04a9057050e3c8c8e8806b02e202ac13880b3016a02e47df90130e9a127c0b59079046e48aa0b8c27b219103ae81583b91e9a175c2c285830d5e02840cf803d04ca4a741cf8287013a472404f80952402408411592e526a2) (q (ReplayFast.packedGroup 6 0xde467b44018b72462c20085ff2cf110062dc918b06d203842fa8401188a349c6848d2d1a5e34a4a868523097e40b43ae8d1709a20af469290cb0c420de2200c4010c371bac3218b608803186c2fa819706d2185c07084750802313c6a68d451a7e0ff435e8573205a432c16191e0880311d430d85190bea065c1e983690c2e03844458357205a432c34c82bd106a1ebc699884b1f4e1f5c200469998a2223425f84b11885186e30d86ea8b731a6494c8fc10b7125ee16f8b4c8b731a6492f85b916bd199e35e927e8b73497c94c836916ca065c30b85f511162d8430080e108ea0d5c86584ed205a446c1ea888d05820b0c88486ed0c5a448c2b88589047a47841cb91170b72199cb1f488d98a2134425f8c470a96310a445cd0d1a8212fc2688d1b25e234c2436c6370cc5201e16f875c8c2b185437547af81c21d723cac66f0de1199ea288666857f03846278d4d1a8a0afc35e874b8ae6478238dc4d119f51b7e2688d308d331bac321926c89db448488d84ed20590b669148ee283ff0d5c9e041978c7218ec69f40e19fe6038416c819703fe1bc437985490e963d0c9b884fd26320b4a0ffc1970daa0b64688897b195e03847f986a50d321b7c172830117c607fc69a874b143a05f418887b50f260a3c9d280db0e6107fe1a080e0832f07fc0708ff3032e1c6c37986f104ce21649b8871324d21b3238dc2d9032e1c5e33886f08e0f0924a4642d981c20b6433587cf06de130a37ac6cd214617e216cc6f501c23fcc13381972a060b5c16a86f105b20b4a37ac1970de507fe07086d503fe352cae383418a52073219ec1b3018e4132166cd152a1e35020ffc1ff01c20b342a6938e859b0cf437481ff01c23fcc851938f08fe4dbc3799087072e0d04166433d83fe03849c7847f0a9a4dbc284833d21460e5a0ffc0e10a5215247f990930dd6065c7a186150de907362a4900a832f3fcc18080e112f6099c0ff8197039a41340d4870708fe1cc4b45938d2d7e0b6a383c9232a5e03d470581091c2d07364bd8197039a248c0708ff303fe3fd46508ab119620c045e482e50d4a499413e92d30e623294a9791b71c1638643ca81ef0e12386c80d80a7014632a47d8856c839b065c4bd81cd0da232ca0e6c6c912f6065c7f98301179207fc13382e501c21a9434c8ab10d96214c3c7828d039a0744656866f0b061ea435a85df0bfe11fc38d419783fe3fcc38381970cde57b45b7419795aa3fcc1808be503fe099c17286a50d321b7c6a281d1051a13e43c889490ea205fc0cb8b6e8e0f03840ff8ff31fea0c0417286a50d321b7c38388f5117e24e4124830f0f6a1edc3c98709051a406c0e88fbf21462512383c0e11fe63fd418082e50db61b7c3838249061e1ed43db87930e121c5c3d78bdd28f20dba3d7c2e501c21a9434c828d051e46dc0e880db0e62346468e854921451cc62a68ef28e2f1b7c1728249061e1edc38487b50f263fcc18080e10d4a1a6480d817f17aa13e48db81d119ee4f2467f419781c23fcc36e86df0c8640cc08681290256065c50b8d0b02f2032c0a1470781c23fcc7fa8267158a1c1c1228a750f7e40cc0e181bd0256492c17b47079fe60c0454382e501c21a9434c86df061e1ed43db87930e120a3c8db901b01b62b24566847f21a116ae33795ec83ff3fcc18082e501c225ec36a86a50dbe32bc5f18d4903fe5a2c68f8ad304920c3c3da8793236e251a0ffc6d51a9225ec65782e50ca607fa217c08f1fd507fe36a86db0dbe2b4c12480ba81c31b5c36a8d2b03fe34b431e842f01c234944bd8ca70dba1c5c3da88070e0e0914349843f0b560b9418492b9254d16ae38b87b50dae10bc0708d2512f6329c36f831102fa285437886d71a12038469293ad0dae3fcc1808bdb0daa34ac0ff8d2d0c7a34242d585ed03aa1bf46938acb03ca34a41b4950d03a238aa38bc6d70daa34ac0ff8d2d0c7a10bc7f986a50d32215c3c986cb1a5e1bc40ea82e506022b2c69491b517b51c1e36b86d51a5607fc696897b194e1b7c18782e502e916ae36b86d51a5607fc696863d085e53fa0ffc42f03fe1b5c36a8d2b1ffe3fca0ffc6d71fe610bc378830117b60b9433980e11a4a25ec65386d51a561a9434c86db0dbe0c3c3da87b70f261c24147867f01b607fc9a48b652bda3d9c684839709764c4468b442f8dae25ec65386d51a563fcc329866f0cd634a469685ab060210ba2d5c6d70daa34ac7f985ab04162d922d5c6d70daa34ac3358d2d0cde34a4329897b194e3fcc16a826d085d0906374856e81c31b5c3838d2d01c21b5c36a8d2b0cde34a43298ff30b560c04223893f0482345a2d5c6d712f6329c217cbdb15961b6c35082490b5620da120c6d709823422070c6d70e0e34b41bc86f10dae3fcc1808bdb05ca345c4bd8ca71a721b5c4bd8ca7111a222c36a86a50d321b6c36f830f0f6a1edc3c98709051e0a3433d867f01c20904217873115961ebc0e886668e0f1b5c3838d2f12f6329c36a8d2b1fe61a9434c86df0cd618f40ba81d515960b941808d2917b607447d9828d048a21b2383c6d712f6329c36a8d2b0d321b7c38b8d2d0cd618f40ba82e51f66091438347178dae25ec65386d51a563fcc34c86df0d9621743dc87170ca61bc4172830f1fff09145b2864304163ddc7b38629010a3fe62c483ea8e2f1a6436b897b194e) (ReplayFast.packedGroup 6 0x3ee465741fb81f235e415e844b07de185c6868d3d094e349c1ed84750a3234fc448888f01c23b8ca4791532452209408a8119023614dc50c86ef0ca6182c1ec860903fa07ec6988579106a14ec1ac91f4894f349c1ed82df05c22da46558a190566556469f846f1a62127622790fc889731346248c4109e6311215ec0f91af2185c07082bd19f2341461f8d031a0233d467e84750a2e112c3f29229093a328425382c30d8213ae0488bd4894f0384004853725961bcc2538bd4893b127423a844b01c2145c3ec87092d0a12861248ac4858715d40708a75229e194c1618184893b194c53a444b8aea0b7c650809117aa1b041a2c44524a90b1e12e93e0857b03e46bc861701c20d146848c411a22343428c83db057a1f9480091ad0ca61bbc29b94770942341a15ec0e10c2e35e468488891a22344c4438d0d1a2a0f6c1638ca30aea0b84508809117ae0974360849d08ee341c25086530882112c1ad82bc8943344c6848d1107b60de41f7846f1a16113c2ff912a88970f6c68993bf293210fc2258537259a342a15ecca305c228445b083db0a3204342758119057a13b479a8d0b105a113c3eb880b0806137c03a855c893b15d41ed877d0f0620ac3fc8f35057a44fa163c3db0a320b7c77190eb273240048d69229069a0d6c0fe81fb0ca6195c1ea948f09ea1aac29b84a1058d0f5608c811b23e90d1607c8617068a12741ea8d2d0beb3524279c3db06ae13ca1eac61701f20d1424e83570a4635e42fa8d2f1a5643ac96782e11022285441c84bf1a2e1344692854b07a917d630b80f9068a12742918d7901c217d417083570a86352c5b68a1d09a2556469a45f58fb21e2440a885706ae4b3c0908d4b0d361b2a2a1c3db09e7110493d860c893b148c6bc80e11a4e34f46a08475093a32ac279878922a6215c29b92cb250a2f7a279cd4101222f7c36084f323565302279c2e114322da408686df09db14c43e1449d9a4e11d416f948f22a6045429b8a1907b21b7a1eac6ef0ca64f8c9764345989a31246228c5107b60d5c22082bf8ca6100215dc65306f105ce6a084d9128503e615d80f91f82428c2c18c0d219a1ad207cc2bf01f105960048537214503e615d80f91a0a33d456484d119f614c409840f98bea0aec8ec8369032e0d140b98d091a26343468a8d0f0a320f5416f82e10c3628442988151029a11bc685844f223e3ff47d2907706b602b407c816523cd0f5635e84ec82e70aec1a281970bea4764086836901c2148c33183571fe212741ea8d291a8e05cc090869b09a234cc29885b9143512768ec83571fe20f546a384d11a6612fc9788d1c87ab0d5c086930d102a216c0b994311a5d05ce40b87ed101e46b429184751e6213cc24a83d5093a05cc3d287411006150c901855108de447a331c3450cc6222a1a2c19718923104628941318950aee1a286af0d660aecaca871b214619bc71f866125323e3c321820f0e76581c9d5471b9f820aea277c01f28010aee15d82bf8bfe0afa200cc412afe12fc1bc8c42857f59e43d4918b0cc10aee07082bb19f2341461f8d0319ea33f467f86bd0a2e18dc27784d119f612fc805854b19ed0aee2fa83450c2e065c20082bf1a12343468a8d0f0e36186caca82ba8e371af428c84ed81c249fa15fc3450bea065c20086af08e20da430b871b0dd2198c1ab902d2b2a38643128d2d057e3c7427646638a46065c07086628e37148c1a285f5032e100423883690c2e222c1ab871b205a038470b888d1a9a351415f86bd0ae644248f082ff04ba2f92446c88d16d5385e0708e172ce6351270bc0e11c2e1d746564e1781c2201c5b5cd4709b2251238dc523032e17d430b871b0dd6190c4458b6f16d60d5c446ce1720591c6e16f8cab1966504c656440186d231246208c4506ae2234aca84ec868b0d14374871b0801386e70d863701c209248ad82e7055e2f5270dc2df2d45382e16f969e9a730384b3944019f820d1437484010e37160c3378e3f0de21a668c5962088030d1428980e10802341461f8d0319ea33f467f86bd0c6e13be93f82e1141e14c438d44018bea0d14289861701c2065c34c8c411a1a345468786bd0802328c277918b24fe343c68982e1142214c42378d0b089e40dc89482bd05724364889862105fe44b489985bb218113be68a86bd1a12144c070927f057715cc35e8d1301c20b84508853108de342c227912b206e13bc15d870310a650c2200c6bd0a26100234cc1970bea144c1b4861701c234e41e9918b1fd60d5c8168699188a3ec469646999f7e11d41ab8699022a386c2898e171c153fae0cb85130c2e349c6248d4108ea3fac25f8fa71a3614dc2584feb9a820b8450c85310dbd34e60cb85f506d2185c69c8357205a38646968fbf989e353408a8a1f09a214c469b4e1986ae144c0708e19188a3ec66978d290eba13441708d250a62285270cc357205a144c23a84ed111a045470c8e171c37286c298846f1a66113c88f4e1781c215cc986875d1c2e203a70cc3571c16351c50d853109a234ca705c51301c2201c7054e1781c20aec15c870322121af436282ff17cd382ea53853113f534e60cb851301c23124331cd411a761af436f8531143216e6170927e8803038433143458b72462c20083eb068a3f0435a866f0bbe50cc378440188022b2692f8b5e94eb134467d87af897e))) (q (ReplayFast.packedGroup 6 0x8c48e28bd4846311d411884eb19fd08c615e85750d8a098c32982c2823700e407c82c103fa0fbc30b82311a1231046868d110a3215d421582b125964e0c2f385370ca6343c941869d023510ae1ed8ac717ae10ac2388c09093a074415990a688570f6c31d851901c210ac24e4231807203e416081fd07de0da430b84a7238a08c42a18d2b0aea2b2c1ab863b01c22f6c2758d29089607449868471101e581440d90af106e18140d690948a870d5c31d84f30a8647145f1454388ea03842258d4309d7179c98244a78a4603846938c491a7a11d431a83db094e14dc275857708564a0cb3b8bde89d70acca1644a781c24b5c9658d3b17be10ae2bb842a83fb19ac31e808d0806497c21b8535056607f2160c03901f2185c1608cf9187e33d467e8ca108ea145c2758d010c66150c253942919fd129e3198517094d150e6508c3f17aa150c8d48cfe8a870b7c27bc25d256913ae335863d011a100c21b87fe894f0b7c0708789102642e423cc1b30aad10de23693e4880757e4aca926c858300e407c86170806342468681fb1a2212746208ca308f211dc68383db05be18ec28c80e1127610dc2a58d0b02fe1f643f2903d0ed220ac8d682c10f15127668781d508f719245b0447985be3b741ed82df0a3210de30586ee885709743628831060e20a4a6a4403807203e430b840303f608c42158ca705be34ac1ab85232ce110ae1ab863b0a4613cc657842b2352350a215c2df1a7108c61188c448807349c6248cab08ea0b7c20192d704c214dc8a98d3c8807312465582df1a4e11d42918d3b03f634f42bb84031dba1bba201c3db0c6a0b7c07092de8803250c2698d3083f705d48e38302811b1cd47fc87a0807303e430b808d19f2341461f8cf519fa11d401c8ca1057a07ec3368261270634045ea86c1058715d40708703101e4c540d98b5f0c92095432f41fb857a11d467e8d0519fe15cc35e81fb1a02098c3299383058e2f5215ec25d09d5098e07088310e0620a440793f3262a07e40d987a716bd00e667c8c3f1a0a00e43368a7484c31e5c3368583094e19a201ccd0505be11d428b8cfd110a220c0708cff0ae61af40fd8d010c663f1cb38884b0fca3fbc53a82c300720d3c3fc881b04c6098432984bf002e13dc2de87cb2bf507ee335863d0bf61272046c0f90c2e07ec20082bd011a19b49c1829f080634ac6848d2f2a1a2f6c2ba825d0d8218ec07084d123c23494239951d1a2d100e336861b04b22d843248f3f01361e7c8fb822a87b309743608830853f160c334918b08f20faa046c08d1a1234bc25f84d11a2e34942a5846d0327063c2b6408d857a185c14f808d1a2a343c35e83d9023734442ba83db110e222428c863b060a194c220952307de0d341ad8829105a204c40f87d7217216f42df8193023611dc23d80170f9609641c1842b086e100ca4c811514221d14a7286ed21d9046e28c80e102364a0a046c08d09e6352a046c47509e60d5c31d80e11a8615cc35e84bf23c2134468f825d1a6a02345f1429f8c2e0a7c33583d98bf656e45b0429f853e18ec070835708ea0f646a38be7089715cc12e86c523c10f6614f866b08ea112c1ab863b01c215cc35e84bf23c2134412e8bdd06f22f6215ec6171a4e34341ec8d3d0a8634ec33682bc8a8711d46a085770d7a150c2bcc6530579150e1ed86350a32038494186090a6e20a4965883104ba2f7a23cc023289d0f661ec8d0c880307ec07c86170802349c6848d2f2a1a329c29182df097e345c23c96711a5511e63358379289510060fd80f90c2e038428c84010c7611e42a18d111a2a328c1ed82df10961fe42bc8d0f25ae14dc278869d24fd150e2a1861ba5ae14dc3068d4b09a234d4a8e95468a870d5c30b8543196632bca538e8505761102305c6532001150e16f83570c7614642a180e12ce6350a220c3db088111e6200863b0a3207ec07c861701c211e468a8ca305be1b9c3d185791a1e4b5c33487972a5a14dc1e982e503f23e9c35582c48af3038416f853ba8de1e2223cc0f90cd611e42c186690f2e129e8c595952c4111e620080f90cd611e465984bf194a13441bc8ca888f303e40fd861708f11286335849d8d1e029c348447985be19ac1ab863b0a3203843c48813261a351c225c4d1097e34cc1bc8d1c880314640fd80f90c2e03846868d41195611d416f83d91a7a18d41ed948f22a614dc96b8d3b0d7a15dc8c3903c87b319ac15ecd41273e0af21acc4d1057b12fc69883791a3507ee07c8c491882311462881fb046313cc62641fb8cd6100208cd5950d6903e607c8d79057a046467c8c3f1a0207ec7dc8ca083fb094c39c41fb99ea33f4681861703f60b7c67a85172ce21b443668e1b1f2507ee07082df0a2e340c3ec870919fe1954250867a823303e415e8617089607ec08c8d092a1a34ac291967105be3ee4653411983f603e46bc844b0c2e0d641ec8118823720c429b825d25962f5a08cc4f31a2613cc443888907b614640708ee30fb240049cc91ad104a1c24329865703fa1e2c3778119023614dc278947708f2341c1bc8d0b106a406c1ad86ff04610f6615e81fb06b213cc68983db01f2112c1f782e11c162844276846f093a342a1acc51901f235e415e844b0c2e35241ec84a706b113b6a8995590ca1129e07086d115a609248ad82af05ce2f8a1ecc2df06b3) (q (ReplayFast.packedGroup 6 0x3ee408b800902361f045b7411b82360c441ecd06f19510d66292851d142d0c4620e863702360334004861707b20d64188441d96d20f6600487c1022d0c4618882e50de6153468c84d312790d6625d8b6686232d9c28e843924a5046e08b811b00110bfe14d80f4857f05e43b44117822e0af67dc818480f701ec28641178012045c689834103f9045e0048117068252c208bc2bd0c6e0334004861701c20afc2a4854d05fe20bc41c811700120afc2a4854d0ec50bfe16f8ca3272e32a215fc2bd0c6e0334004861701c21bbc3298341057e20bc41c82ff022f33d46518d0b022e406a17fc2bd0c6e185c00480cd030a0d0407086ef0ca60afc41787b30de60b9437a92630586113c2ad831119410b0e7c296711a690afe31b82df12f60b846518ca1195227ec1ab852d0dd6190c65785750b224af40cc42bd819a002430b8d0d1956038467e852305be065c69f882f10720d0469882bf20350a9e3e08b66830b00241a093ba823714ac0e640cd988200241a082fe8073191c8dc4009857a3ee415e8039001206146848c4119461bf450880cd022a191c0ea8d0f158e3a2c08d418585860a9c15e80390012191c30b82ff030a471c0ea8359194e28546928d2915962f6c0be8ec08773074427c435981c211d42008359195a2f2455889fb0ae6097436281d1234a49ec0c0435986b234cc5f08ed114350d6623a80e10ae60d6408a83b917ba134c47a43b984ba1b14713886486b303844d789db04ba1b147c8965485ff311c269890c85e30954323866b23650b0e01c86fd00110af69dd82a78012065401c41658b06570a07cc641226901163378a1a801300247dc8009008a344c6518d0d0c6e00e46208d090c2e03e45b0411ba38e2f5a07cc0cd01c2193c37591570a2614bc50887e51096342c08a92290eaa527c43280c729c62f5a022c0090072185c02280f916ca2da45b7811b0c6e145c23a818501c21f949148165138e046c0c28533169a145c31b80e10fca48a4432810d0ac6525a08dd1c7165103e60c280e10c9e450407c8d271a5a329c08d8d250c6e471c5ed82e71ad103e63279141080203e40fecd3709a6252207cc4750c9e1bac2899157030a038431b87e501f248a40b280e113f626bc17395d281f311d432786eb0a2645040c280e1105e1ecc8e38bc906b22f74543871904925a32022cc49188a313c61586370a2e0384022882f0f662cf4022864f22ae45044f48c4702fa427454e40459fda5a9a004c039008a00246208d131a2a343431b809117ae2d8436080cd01c2193c375851324fd03361708b6122ae2842004c045007203e40fe80cd1a5e353431b861701222f9c0048b7082cb045438c8f892be900260b2851701c2455c510811500121b9c29b87a31ca505961708b7122ae2882066c6170072011407c82bd03fa03349e991410c9e2dba066c0cd0122038431b85170f1211d415383d909a215d40b286e90c8234d4978954682cb45548a08164854f2ca432791572282059416182ff055a585c132965b054d059607086370a2e1e2423a825d0d820f647f784d10aea34cc50b8d35022a059215ec039008a03e40fe82e1023600e4048847505c2185c17883590d820af45b6857506890af6170864f22ae0af21accb2922ae276a178c2e10c82455415ed14109a2285a07cc0390c2e349c6248d411a7e03e431791410dbd03e615e851701f2194c1ac42bd85c22da48ab8a18808b00e40228d1319460af428982c1a2ca2d8215ecd0d0c2e2d8462082df0c9e18dc0709141158e342c124842c808b00e402280cd1a5d046e50a915716c903365b2864f2282512a022c6170072011408d82c1019a0af43278b70857b353431b818505790b16327808704590336066823084c71c2431b87bb0cf508c626c8922830b25ec3278230819b185c022811b0582145c07082df030a3524319927f019a4f4a0c2c11b05be185c01c80450582145c23a80e10c6e061432782630ca61bc437782e50a6e3e9c32985170c6e1b9c3d182f10c0a0b1434f927e85e34f541bc954684c7038430b86370fb21c2433d8b6d04923d24b38418585be061431b8475097e098c9dd418581c2145c31b87d90e12194c33d82490c6e145c07087d90e12194c33d824515a63f1c0c281b303f21fc48a083b885874504a5242c18a2e34fc6558d3d0af2038416f86310fb21c2433d82bf84922b3a08dc0450072185c6248c45189e314462685170236193c59e411b82360afc31880e10fb21c247e381b3030a19ec0fc941d1679011601c864102e607f40228d2d1a5e329c1608d290cde134469283792a810b0607082c10a4a455450a42c18d7a21b2022c03902e6011431b8d4d0c8218dc8a093d2856307e49d140458c2e00e40fe864104620ac428b84750c2e0b04656866f008a529a160c51708ea185c16093bb008b4d24320852f0dde14dc2318fa707a6011420e42c18a2e03843ec87090ca619bc6a2867b04922b42158c64103fa08c41588d4d057b32cc15e847501c21bbc8aa853705e2288215ec0e10a2e1f6438486530cf6092456b42b18a2e038429d426381c20de4377853722aa0bc4509423185be0b848aa89fa83fb3144abf84bf0a5e4bc4621411b98564554b5340f981c213449318d31097e10fc2978e9f1a3500e630b80f900720b040fe811b1a0233e461f8cf519fa) (ReplayFast.packedGroup 6 0x536404b809d07ce14345628cff17aa34042b98837103a57745af450d86ae0ca429d8573261a203c40d850d11ea20dc45f450d8196143229dcd2909e6350a286c357261a205c08187ed02d612540778471233d0f9e507853b1429050e0ca841d04ce0ccc28683e71a3a24f45098cf70ae6032c0bc82e306ae164440b87550fda050c24a810d08e211d4b138d1687cf099c199850d032a16fc2a483e7055e1c7a2dfd40d07cf079407a85bf07cd17d640e88368b7f13041ab88f5117e25140e88fcb093e42b2286c66d0bce502cb4a944489ff00240228195159e250c67e84c11a36152c1bc951d281a4054329866b1a762f7c6938d3d0aee0f6c31a84a3906e1824217c8271039061629886cd070254920b9c173030910ae21596a502360f66105808c85830c042234173808a06540b982a70582252c49c8357097e24f4a8e940f12890b060b9804505820f6431d842b1a0a19ac3d743d9883a185c070884b0eaa1fb426c82cd1442032c0bc8495028611c423a810d2c4e34ba160c2e309b22882022c617008a344c6868ca3058210bc6858a110a4218dc65183d9127510be6898d0d0012342c3a18cf5296224ec0bf8ac7089e18dc124867f06b3210c42087b910165a342ae42c1808a3434651861706b224ec5088d130c6e0f642898527058233d21ecc2e301c220bc3d9850d158d0d660228ca3054e00246898b610a62045c563824906b215242174359811e01a4b1d8d11127633d4a8c8d072a2634241f783db06b2035407883d917ae037c7ec8e6f0146042c7de43d984ce0c0484b43599276341ca71904d17ae03d411180df1fb10a9e29882a683fb5694826821d28fe0ad2022c04503fa0f62118ccaf09e6329a0fec045001207f45a6823122863282118c92319560d5c11887eb102a13fc9678cae846327ec0658525098212546528475202a329a0fed519197d03068dd927b24c5011602281fd018218dc118804506b2002430b85bf01c20b8c41787b30946250445f817d2139128e17180e1094516fe11880451cf6285a2bcc2492035128e0bc80cb1a46043476c937081831004022c045001203044a484a30a5e4bc42acc4c11a41128e4a482671a7e340c2608d21202a34b425185f481830304297916525e215620cbc1770add030611881970c6e185c070841d0182283c49c82e302f2130467b85439db2111a060c231083a01140048267032e18dc30b80e106ae150c0dd8559088e236c80a82e5094659c40608a1c8a8708c40cb8357083a002431b861701c2150c1718701102613fc2bc844705ca59c406089468af359c468f84c1128d13fe13384fe8a87011400482672d5e405450a84a30a7713cc50e44ff89fe15c409041979432250c29d862f032e450467e453b85c603847ba87b3159e1436124848785c605e418b4231808a002411887430802099c24380b109864094251c49d0da21b342fc90a30cde160c1f586f10d6a18b42548f9d0bbd12762c494e6890f1d0c1fe84c3204a1ffc21684d308f7251c279893e8897128c569442d9a6a13cc69243fd811e099c321820b20661eac0928443023218aa1f3c4c1127108c6a8c8559001254642988231022e58ec81381cd07ce13048058939127e14dc30643e799ee347c2798d168463546468d84c1128501169dd8045099207ee2a5852f201501160228185846232ca022c3e7083a13241bc80e1008a35346a082cd14420614171866f0eba351a022c341083a0de432980090a96503421681fb008a340c1fe8a1f1a5a4b741718d45214635241ed9000808b10741bc854b281a038426c804505c64a0447a404593b6283c360835722224fe40228a1c885b10740708a1919fa2f7c171819725010f9e1f3853127750f9e15393ba857b110c7b342a7a5e213220fdc63b0c6e340a0ddd6a11699061630b8cb3059a352c51082e32ce1045e8b284132a690336a0383ed097200840774009857a07ec6518d0d019a06ec2168185022e002430b80e1054e1ba4289852b03aa33d46878ac70c761e244098793217259540d9855717ad0a9e0fd847b022d07ee0dd81170012112c29581fb08fe15343e792d7090e12720fdc009089614ac28983e7019a06ec2168185022e185c0fd850d0c2e00240668117030a06ec21683e70896144c29481fb09760a9a225c1bb00121f841f380cd037610b40048617089607341ac82a70a7612ec3e08b628a77185c00480cd037610b41f3844b039a0d6415384bb0a1b33dc68f83572ce10a9e15382c2890f04b4243885e89d71524b1395550a19112e1f380cd022e00240c286170c7a046c0eb81d509d6112a288c63b1ad113ae98c85108897038468c8cfb1f0a34cc239863b0896471c5ee43e7819a06ec21681170012185c0708cab14320d0469884eb0a5633f41f38d1b0a9a1f3c3798d3d05ca18d46b444eb837600241f387e11a350f9e0048341097634c20ddc117001206ec296847a837706147dc811700121bf41f384eb0a5a4c64288847f0a9a5a2cab286f325ae0a5c6e781bb2591144625d8b6289d714b498c8b6687cf15247cd41d78c8e19acb3786470cd60f9cafc81d688f711ec375449d893a1442253c0c90bbd1276a03936e887314b4849442d85be0b844fd442b8c7618cc680441d8a4a148c507411b8cd60dba08bc11b022e00243e08b608623043485d411b830a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bbc28f8ad8989725342668d4e9893474c15b4c4588ea4ad2621c54925d90cfe011833f227131065fe84d9120d04760e4811c980b176c1c7957097e7152c223831b0ad92cee38986b494a329442938b3a97c3148c4514bdd9ec2364c26c897896b32f8426884df11f128be5178b5917e928be26884c517e5289e60b84d117f9038e51380e30a4e146c6a8486597ba5a6c43247ed8fda28fc2918a2e8fdb14942938d5881c7289c3f680e2953b2a746024ae58c622b9261fc67106f130ae5fb84bf1805306e6d484bf1b8d303698b8c0983be02f2602cd5b0a4e2902600c6b318123b9a5fcc6c10d7a306a5acc4bf180101f60e1807d045d2d165ac82df1689184e78c8f071eca400a22ec6d90daa2aaa179c64508ba0d8c3098e2d013215fc1794be78a9a0a5a3e5d42b0f952f8e0d082b68d7f1af435f4be191fe13645fa47ffa582416237fc6ff0ffe35b25efccc509b224c25eed69b1479273e4e782e116892f6e60984d117f120b6b63882c885b11d4216450988fe42ac284886b280e12da5eccbd917d6148c5fa4bd98a3e14745f44bd780421204a984bc9849e181a3bbc6b30eed2e6613f828501ae55c25b8cf9905052db67cc957105012dae47c852511352da67dd8adf0a4226c25b3c27f050206acb644b6589b228e215bc269056d2776a659138935f26bc5f4852713bd26be292852313b925ee4d7852512f51afe35f86c118092d8e29389568fab14a43ea4b61acd600225afc95b1e06261259ec54916792d3665d852714152cf616786f294a3294428c8a2a9677146c6b34b2982662b4e2a48296959f2d6c16f8b489597192c8dc4ac980920362558c6d90daa326a1ebc54b07ad2a76292852314612a1e17089a694eb19c41b74063ac66018c15547d58d5e15243ea836e948f027404a81608a2b1454a2c85171731288604d926e943b08b404c822894370fac0684721860251fc9188720943302dc06c4a1784a6572a50ac3cd0991213e42786391c75284e8e882aa94230a6c37949fb853206c22b5c54b0ad521064208d6f0a4636824f4c9db1b4a147c6ad49db8a3a533a4e3d4ef2522369232ec36308b619743c69189078d26be56c8527136525ee29189b0929702d48c949438c9a55aa4a0c6b10d5e24ee13885c48f8703b444340af815e1f0a448c5771dc9223e26f88c2911b317c2628c629117291c51c4889ac7205e40be898a910f45642bf840e910b15fc707426da8fe4c9c1364883a33a02da3a2c7452b9e3632436c86d1b1e13344b3486d89b212fc4ba48658a4628b2420c51d0a3e355a41ad19d2ad920b64c484d112c91e2e12b8696870b0e143c582e1167520a6011801d0395200e91891d104511ffe2918d9e8ff314742918ade8fdb146451b47eb85320a023f0c115291d1f2ea618d9e8f872bac2628aee8f773ccc14147af835612223d5c0410f011e9e00e91828f4b58cc9b847a183360022347c6e90abe1a3a3c5c2e307091e1e7cc81608f071abc2e984b88ecf22944b49691129906ee23481ba8ec711a41e842dd8e760f32136c26d06020aacb1980f105ba007c9724745899a12fc4b247418c723c0a39cc469054d1c8613682d72c660aaa38dc30125c51bfe28f851d1aa9090e15182428deb4ecc9a746df8f0e5642355c2e31ee910ae05a80d8883b10ac20e8a14857b099c0479033024a0af234fc6332bb51a76855847f271a12ca331cbd709b223d2253c4a71d4d197e29c91a48c371ae492d44038cd618f4201461786061e5a305c54f052d16fe18181748a7714e423b91a48807100c046450d8ae613fe3628eb3254220da251c80f104a4fca23dc66f256510b608a913e8857146c2938cf8883b146450744018cde1bda049d0fb1e6e440487f8fe5012643da194c3291c9e0fdc1ff8e4c87fb04cc0af43e783164a4c15343d985ce05fc9738720858719c437b4143a5da01160c5809b1cf9002600480450642050a15bc32b050509d60978239035641320a1c143277508c62a793c68377063c2b741858e2604bc13a949082870024022951b099103862a493c6808b050c022800916c203843e0842c81c301140a180e1030a34345b084c3001208c41f3418581c2011400481431a1a46a46878573158e06548e38cf508562f5c0dd8d1116c2061498c83db0a523422153c5312a4903860a18d0d008a002430b93bb194634540708267032a33d421582a71dea2844171884b0ff20d0468482c31a2219ac1bc82b71a0d0b0e1ed9399200207e432982db06f20434aab8d06846333d431d8b610c920ff40ea92f91a22343c68483db04ae0204115822f03f206cca238f348377046c1ec8b60830b192412b81d51f66343c32984a2828700240228143030a1c8c295842d203a2d9a0c2c1432962061402280090c2e1ffc3b1840106ae08c41f3841d03760b0cb38906484631d8c812823109a611ec1fe88da846308c41fe8b6688f711ec49c442d88ca191c1338257010a08bc7bb94d903860dfc20f441d8f9e14d484943e784ce192498c825703aa14d42a687cf08fe5a2c37986b51b9e5a4c1688229037a163439d936e846310b467d418582864eea0b9c6492a01050e0228143195605cc1bc8195202a19ac1188ca082e732fc0a1c4ff001201140b9818504ce06541b4841d085611b40a1854b06f25474a0693670ece15b480a86530cd6) (q (ReplayFast.packedGroup 6 0x150e0e2805120ba1ac413492c10059016e02d8543120a13645fd454380b61b042a189330d96215c32e89692a9a13444c6866311620b8c35b854b088e4bc41a082e50a5e260c7c5895902ee1d042b684671341198e02d854312d213444c695190cbb016caa4454380b6136426f85430cba331c51f8da302f20b8c93a8f8a8cbb150c26f84d900b654646d1454389b213346c8805b8d92016c2a188f30a7a2d6433189010cea226c5b582e30d3623e426a88f516b21b2429e86310c6a310432e88f68d371b5435b927f0fb21a6c415837925e20d04329852f11fa18241ed88f68cc7150c02d88f916b21b2429e88f30d56226c5b582e31cfe0d5c0fd88f68a87016c36484e109b21aac29e8bcb13be2d6433181790a8618cc318863517ee31045f4865d8bde1f8c32e454393be0b8c36a8d590d6e150a355c05b0ceb1b2429e951916b1016e02d86750d5627b436086cb10aa05bc36a86b72c3a226446f96911eea18c469488ec93db19d402d88d88d57016c35595192c391d9e26889168d57016caa5467580b61b0426c86750ece1b2c42a86ab2c3634b435b89c925e25a442978b728ecf136402d8b508d5713642668b808ceb016c26684d909be359c6a88b812a3202c4631416f85c6226202dc6c10d921adc628816f0ece19340e2805b13da1b2c42a885d0f361ee46b08a3b05c61aacb488631181a19d467c8948981b071470b890f123e0e2e2f7838a9477385c44e49ed98a205bc3b3805b0d821b2444f8ca31b12249c70b8c0d0a4a2ee44858bdf04ba27b233ac2b50ce927b636a93e124fe11d43188635125624d43f1892480b71b0436486b709b65b340e682e30d962154b488d0500b511061ab84408ecf05bc62889ed14761d9c355862f2282317a355c2e30d821b2c42a86d50d6e1aaa3b3c6c10d96215440888ad114a15d4090914311451aae35591430ecd229e45284bf114d28ee628816f13da1b04493892f22220d5c8a1892493db1b5436496cd105a18cc0e682e32502148488c41cd924e1344496416f839a0714326816f09b2314436086c90d96215451d8d5129e61b0436588550d6e37fc4f696912282314a51dc6c90d6e27fc6518a3b2d2232d4682c363056a41c251dc1c51a0907366878d510d8205bc26c8c51147605e41718f8b05ca07342238744839b0b8c36a86332502144c28d8447039a25ba51dc6c91476363c4f64d0f82de136462886c10daa1b246c48cc30c6615d48a381b31a1e49fc6acc51325e1343e3648d05a9e637fa0b7c4df09b231443648a39198205bc6318e1709b2137c51c82e30d821b2c42a86b72d2220fc36a88011a0a4a0262fc6330c6a2552628cd831df6360c2988e0b0d824bc429886cb10aa209c42b87450c6615d48889147069206cc687931918a212fc1ab894e98a31b2435b8c5129e6317c6ac4d839c16360c36086cb10aa209c36486d509b6017c6c6882d0c6615d48889147069206cc687805b06ae258c28f928105be53cc4884e0b9b061b046a88e0b1df638626c6c1c5287a3634a8a4e198d82360c6a88e0b2a321b243a28c311b1f18cc6c74e0b89be13643648c631c16385e0e294f29c171b2426f84d9105a20046c7c575228e06cca794d839ace360a6c6c0d70719360e3648d89124e1344a8c892c9acf1b246c484d909be54646604d59929a213c78189609aa31b0436588530f1e0b7c12e82e7051e04047c54d4f8a524c626a6c04726a9352602e8ea89a8f05ec5aa4d438e9212e26a0c1791a4d34fe4c5844f12ad34f61c995309a770704a8a4d3981463bfa606c5e518191eae629844f18c519d60e29179287a0adc3d586749a6b07448204d33a426568c00347cd8c92095c3e682289a632f342688bca9a5f356428f8da29107220c06c43118a560c421c6c777071a55c21d2c0a1074a3ada695c64d0b5e1ac46954be18a4a2f82696c2e3139134aea6d957693af0b8c16f89d69a53065446e4d27941605fc52d4d0d9a1a4fec9cd8cdc910b15ec44243d985be0f62692c2df1d15045e299811688b31af422c40bd8bca02f2691c637261911862308fde9a4314b48234339867245ba093c021024d01e635b807880db01b4b4b47198db21c62126c6c50499004604180109a3f1accb5c42938c760a4a0b7c2df02dd347613296ca9a3751949874d198c624efa285c6350a150f7635c83dc9a2f190cb474d1590da595a688d5851731343e162952b0e6d343650388ad02fe295a684d0f721f60e8487f488b911613442628a34968f012433a49c185c227024e8cb4705c22742683c2df11ad328e65184d909aa248a651c92709c2328a5dccd0705c60b7c44e49d997720b844ec4d07913e0b844854a05940a0b8461a4c5f8d92362416f8c31986212fc26c8912986324442668c5e93df27bc61882e11b06133444f4c319216133461849ef85c60b7c44e84cd13dd30b616f8cb893d727ac61682e113f927ae17182df13d5341628991649a07443475f83a522112cf63598b3d2c4d340619d837180920dc267ec18b02b533ee19d95cc99f31354270896a996711fca834cad88ee1112655c56f00bd32a67a193710de60b4e16986f0994f0f3405083c6950f2a1c53846658dd21ad405b8664994332844fa82e3186d3296222885493a7274c1708b4899430b7c1708a0698a315249bd8296989b070415b47f98ff2) (ReplayFast.packedGroup 6 0x34a424184b50ba617120edc74901120c7412c81da864f09ac07741db8e920224368856903b6450c0e291d30bfe0c9cab783691ded0c9e12981db8e9202240ed831d831e0c9a0edc5b101120a0413586b10d6615a4ad291e50e92356404c81b30da2363c167831d1cda029c1bc854b07ae15ac07786e91cbe12e48c5862b0ce20e4c8ac80091e12076a2d8c5690e9202246ac827b008e2d9c99d8ea10da217f48ca878d187d15a62b48089168e1d24044827f050a15a48a186b10da217fc4318e3b1ded15a6044827f0d621acc14287491ab21b448f884b50ad23a142d88e5b0bf9363e3a484471ab1174e1328a191a52174a431c27f1e5609a40ef47a188de1e823a4c0890da24eea2b4cd8f2b0106e68f881b88a1314241d883b321c9142675883ad1d551386099926e8113356404495191cdd10468c580212a61022604483191ab2111c737419b9d4a00220b4cd8d001104ee09d8e42820b45ec303408981120acc2088105033605a413b8009014a442c752410581120acc0828411a6764eea082c10506490ab697d8862820b066c044816904fa0acc1568d5923a639bc8a09143001206ac91d852f0ade15a420884170a8e04bc082419b9ab205a413b819b09ab167c22ad4f10d69066e15985ff0bf6394c15985ff0112191c37585fb02d209dc6ac832503361a4c22a85c90dda120c91d84b683370acc2ff8465011103160cd91251d490226737808909aa3562044cd591cde2fcc7378169018a356413b81c9038239ec04484e108da30fa270c57d0c7e40d435a40899ab205a413b80c5039207040e280891cf639bc15980a908da17f2229d36d09ae138452140c586d23a2c0048ea502d20ab4159827d1ab239bc19291d31d16114c75f81bd0012070c13b8509018a48ecac9802106d236341cb874906f1031604d8eb309060314a8d81309d67546c7594ebf9cde0c940b481ab247650bc2298e8b055a474c13e8d5904ee0acc2848eb304ea464a759c369001204cc08244539d1605a46ac8e6f06d20ab4192827708a606f40e180091d4a3aa432191611d6648ecac98021072e4f4435a4eb3a2d612dca7383969d53160c1fd44539d1605a46ac8e6f055a0c948e981ab105248ec229414182825aca229c7a9072e4cb2082c10526da114c1d88e42820b13840828ea89d1739bc6ac82b31d1617fa082c4d7020a390c5214ea995f2135c4694ea1838239ee2bd83fa88ab1ba4934869287f74ed422a43b587f63e5c7ca4105876a03ec0828fb503da3eda1dac3b51ede07b47b643b5ab7603fc0f68f5082d339bc0b4933b02d239bc6ac83b51d420a0c3588e7b0b5d3a867378d5909aa35640b483b5064a499444291950b61396e2e483789cb339640f48e5a876b05a415982ad1ab20ed42fe8ea105061ddc2e48e6f06f23562750ce6f1ab20ab40b483b5056617f42bd91950b6639ee37492f0876b50543228e7b0b664654141877702460ed434941699cde0acc0b491431d09135618d844682d339bc6ac8ea1056605a473782ad056e063c26a4ea59d4a0ec41d68ed69d4b3b1c1d9911e89ab0da42ff832503be499474b803300123b1c7f8810311a613544614ea1850609ac0c783252476434a745d51d0bf505a674582b302d23a16004954f1d093a2e6ac82b30bf654747374e85971e135c4774e7b8d6222148f882829ce301249be80d89cdf0acc9dd4e618dd216ca4a0c57b1281394e18d879685ff0bfc0624e4fabc639c26aac8d31aaa2a6209dc13b03d6184a726d635075257ca45ad0ff21ee0ffc79b40c98192172481747a585fe1e920edc8b3115a22d444d88a50d82076a3cfc1d10c2505a60b4809b0f3d38ee0248a189c5b0024708c3690e9d1d7e02391710d6a1d7c2bf81ca9b23384498d8d909c5338a475083a71d3938a61d583b3216932be1828cae9c37195433d4e1984ce0bda70bc3950e9d382e04e92449b233a9476486051d85363e024804b05093636968931c9b070ec41d58e1103de42424eec6af13b9359e96981a9050935667dc84c89aab037c5834d5181be307a6a5cd9501be2ffa697c5250a2e2952668c5770caa09321dec6b9077932be6578d0f19a134a613f8281008e45a2687cd0f032634a2696c3910eee12d413f828109065b220c9c54b08d2064a2e9c5d3055134a67dc94ec9a1f3ee4a994d0585ca4ab441b4cd1995e3ee44d18d4b09ae36d25a3d071038a2d1c14246779fce3f8c33b8fd2995f33c44998caf19c2134c663443388660662657ccaf198e473c49984c1187e3342657ccaf1266135c6634cf98a963e6a652c3f30879328e6af84bf1aa931de2948c770a9213ae03d83ed09d600840964c7786023b7a62fc1ad0589314e65b8357198107360e684df09b23302628d02517cd2766596851d1665275e4eb89d898835b045994c0d977613445e046358c6618d45f64c0982fa38a25fdcd2f0a4614746b846a790221fa42c886a709292fde25f8c7696d719247304a3f8db249fa51dc4d113e527b623a8ca49343179460445098a52151c2848e6d027e151c095940701de12da4c1cb5505be2d0a482c2e72836577a32cc2570cb123f608a8a248fc709ac594474185de1d023bfc09b07a108f679d95231e6a08f43bf474185da1d92355c52316ed1a6e28f8c528ceb0714838827f06c20d9cab84663837a051232ec23905b5))) (q (ReplayFast.packedGroup 6 0x19142d993eb0879378e64e8de320de381283bc6bf01c63156365927f10aa1b5c35086d918fe2044630812118a941ce52189f913ce1aec2474b4b96722ec45a589d520de2e72833d067193941c66ce8bff1b622be4636906f822a3492836c6550aee10ca705ce0b1b693d560e880df1ea936fe5bf8639176d13366df84cd1319389e22190289a870de42a58d429c13118c20f469d8a5a1a726e9cffd1852374c7048db70a0a097423986c70aea389a833cc0714d623f46f14fe79fce28341708c3c9dbb3b746365065971e145c5ce4f8f9f1e3222830c8ad13260df44b950538dae1b6448a4fa3841619725d6cfa30c664e824d2cee3175a1e2440990531dc62eb44d24fa78e160f7273dce7b1ca5191e3d3832b1f4d108e32383f3084540de81b8cea9dbb3b745ff505f8dc618dc80a50599f7a16ca82bca671b9a377c1018df2a0a733ac677914519e5411e52684bb14b940567368e071ba6327c6db8e031852141423990148a0b29b464f8171185214146f25041a8a6125281ec079175a0e147368d2f096a363c5b68d09a9be1e221d2d0fb21ee0e94684503b9fa230fa76bc5bf04251a0e1bc854b0d064bb23f1c53105021f8ca4b49a58fb220544d28628859b3b5c166502b8d4240aa61bcc37191205f44fa503998f6324425d8c6c9d9b32645338ddf1d9a308a81bcc9505ce307a705cdb10aee382a1a3c347004930ce36b86d9186540c66e68db1097637ca816d5950c550cde8ed862a81a3286c19b80d08fab1f5417b502b8dae1b643518c7f18aa3cd4630502987d618aa812c0a707a1267e4ae899f12da2484810c357100d407e3578379088e152c30f8729096524de49b8f639996134c6724e5f80120e5c6c643ad801211bc1cb83ac96f3120c8cf49a5934a05fc6f98e5f1bf118a6771862883ff01e40ff8cf2934b26945bc899e9e173c2c7b18002a03b4dcc69580b09b931aec6e4896ca02b09743d183dca02714c4655809b09c1387631486bb171d372635d8d9d1b6a352c6ae83db1c39165e1cd8d8c89d70d5c2cb411b8236152429484ea9aa335446e450058caa3b92801d3190c92055c11750019b56134c6f64fff88d232aa76cc75d1db13fe67fc8ffd8db21b5464e4ff99dc656c403c94850fb218a440a817f16fe37b46fb96871b4d3fce260895c9fe30c0c38b4e619cc2525a7f6cc9105ce30627f5c66b01361a4a7f3c2e305be27e27f1c4751e693f7e6f68dc9098e26620ffcceb03fe332a314c76916960b9c59c46278c4e3fe431444ab890612ac91d86f28167009412780b309653f4e133904d2066053c0d34fc18c8628727dbc08b105a4fe44e340fbab763dbc74180fb1f6d3efe6f5863b1ae53ef619d932e9d6f022c75b882c9f77119c74f4fb3ab22467436f4fb1879a05a27d3c58d27710d1e151834689f713ec3774dcb9b9612fc6d743878682017c9dd854d08fe0e1a7d2c81b0fc93e762218025112a55e27b0c17f1ec13e5ead494172ac91c7e38f9481025634727cac6d91f092ef65dd84bf17791d2e23a83570e953e4e3378c7186061bc2446c88d097e13446384bdb8d7a1b045ed4f918dae1b6463084d118f93e3e1738c10978749fc94086bd178531be48a84cd18dd3e2e717954a8ecf13643b34f898a46318a7c2cc8f09a231aa7b3c66f0b060de49dc4f65998613644974f6182f2273277bcef711d93d4ea0c960a9e9311d42854ec38d7259ca6eec23928d5339e49b8ec314190ebe9929061075e3d4a61cc1151bb928266738c3914123cee31b85b89e6f0b7c41786e70f661e8c6b04f3586ae4f7409041ff99de07fc65e4f1d98da0b7c6654f1999e20b7c64e4f09acba0362783c9991b5613046e44eb387221dda731c3b5065203ec0b54e4f9d6626925d6cbb70c6e2eb215fc2e3057d0ab61568e4f1cc53aee234856e9d733aec75c4f03a59e4c344cd4eb9a20a0eac75c4ef78c6e239a75dc3b107463aea77ac93705be2482773c8fb11f212ec47f461585ae0b540a886149dc72d2c16f8b5c9db339fc70245bd8ae616f4859859287cb3afc76c8e0283b316240ec83e48c43188410a43ad875a447c1d3911687d3113488f43ad875a0e8c894434787d20d1a651cda71b6e113c6ae4c1b994618e460d4ed98c6e18ec6c34ed79dae3b646d54d2f9a5e367428d8a429dbb28946ce811514853b661a883551af93b5e1a983551ab93b2622d864122cd3b1e35c86bb12c93b0e0bd817919c93afe31c86371af93ade2b98e8a9d6730a406f8dd28fbf1f7c31c863b132d3a2e35c93fe82df05bc46c4e7ba62a451470244c5931a13144bb4e6f8a9a5a2c151969307d21874ac34e6d8dae1b646434e5fa28a37b272dc4d3174931fe36b86d918fd394e7048fc71c05382e5218d9d18da35747728d94989713646254871a6d6149428b88a887cb0f944384d8f9bda26642698daa9acf022ca1f882c96f345144cc4b6d933e36c42698df290c71e0c1fd40ff9d6e416c07f8fe48e93113c83e45b18b6218e431b8b788b632eac31d8b7c896b36dc4d284d31bf102266ac8089096a359c0508bf2896b39bc25a456b844e08bc32181ac896b382c04440dd8e7612d2044c0dd1ab21d24044921d0a6206342b4c0a70ad50f5e5cc81bd03862db21c9c0211a790c766cf83511ad9076e1a983551aa503760448d5903b6585c06e82651a3a) (q (ReplayFast.packedGroup 6 0x14f468a940312dd0ee635f884f13be2f7468a82f3a50a510447140af840602bc5578af9137e14941708504815f02bc1798a8b097e2a32179cb972286080caa4960f12f6117452683b905e60b1c23984d911890ee635f85b913650bce26c88cc85e311d4a8f42d984062e5c02d82d907c20bc45cb820305b20f8402d8ffd1fce0ee43e08a4914ba0bcc7ef842d04ba14e2216c4bb18f50bce5cb820305b20f8417983b980b63f9c692903907720b9c7fd43e180b637347fe91431a9e29246dd86bb160e378c6929419195a0f845e389e717e2303c08a94dd2d0d0f862ba86bb1b9a3f9c62583e104ba10b44188cef0f3a3b321f0c3570aea326463d8c8703a24c34306880f09360f82216c25d0d7615dc22288310f221fd4b2a8cdb085a2832625cc5d1466360465e906f1ad52c1e02d8ffd16462c8454c8aaf137e2b0c586857704ba045435687a314490b66101805b1b9a3ff47f38b9705b2004c2828d2500f22eb4615882f103a20e48438b071846309c61482491c352c1e02d80131ffa3f9c4828b0688af016cae280131ffa3f9c5838b3d0d76332c5218db71b4e328c1248456967b20bc3f287b3103a48a46b09086960f32746368c9f0d7618c463745059b9a3ff45918b2115322abc5838af9164a15dc12e84730d763c7a16cc203172e450c16c8b3d0a9214a415a827f0502070c78444f780b62c1c57c847309ed0b6602d95c51dde37347fe8fe7149236ec35d84f71bc60b642bb850518162f1c4f38c2917e2401460745059fce312c12e850485b33f9c6c082d91c0d14167f381d10aee060441886550f3a1412692c2b5168d312e6258c9889ef016c5918b21153213dc5574cd1898e374265dcc99178e17d464e4cad9f4e3252639ce011c0637b46fe8c1f20da35f2482c6b9175a20bc3c487910f6620744099087120a39ea637cffd193232744348c4b993e3e944714c2b98563252533c1e326f259b2144c1d10512299c3828cee985738047018dfd183e40dc66845f58aea57742fa47e797fe308c288c8a717e10ee636c8dcd00f209741dc80af0a221f9c1ab863b20624c3483f880e8fcf42046ba45119aba369c521851119950ee658e8dfd215e0ee4675465f9e7e022229dca8b09a22a42178cc2b17fd080e5cb82030c863f8402f4203972e14ec1788a3d0fce01e473690391fbe197c05790470cbe30ac12e8fad1b9a36ec52782e10406207460d8c4b1da6425a625cdf31b8615cc0e891a509361702615d0a51815306e6ef8ed31bc9080e6e687f320ae15cc2228c0b181e080c60c465f9b9a36ec6d88da714862ffc6ca865f1b391f9e1788b970a7628f452786bf0fce1b643e5888b1e763702522c47508e6291251ec6430f323d2a178c53b172e4c6429a82f10b7d1f9e29d888c8f33071476a813c8e0707149b985fd056a19d229dcb970c863f4437585130a761e6403c8a3d011242ec1f28b5b1e0e0f7629e8dcd1b7639b412e8d150ae61c0c8f087e707ba0d5c249904112b90f764b68dcd1b62365457c8d4b07ba0744385829096b731ec63684c1124128f63cc853b172e190c37585131fa228f42df8a491f4e3f9c6e68dbb1cda01e482f901516b6308c5e9902117e12d6e7f38e6d04ba2a8c1ab91e10ae60b6667782d91d992a8e65e8ae9146629a6173870494932d6c6654a3d8f323f9c736853b00f22e5c32186eb0a263f4464c8c9518da3174453c35714d11e6629d8b970c861bac2898fd10d7e1e6404490bb18621d14453853c93bf1b642dc89de914f2f7431b8c55147a0b8462588a6947b18ec3658c5510aa0b844088a3d024212fc2b98a48947b097436c86b715463b2c51b8a35219628f2551c6b71b96366c6568d92949b2a8425f8aa28f331e6436c86bf0a762e5c32186eb0a263f442df8a4d13ae30ac93f863b0c6e2fba526c5bf0f3214ec7e88a4d178627bc83b4bc38c7618dc8678cbb08b235fa526c53b1fa216fc6508c1b20ed1e6629d8b970c861bac2898fd10f3216fc63786d713de2f0c31d863718b51e6663284bf18e514ee5cb81c50afa04f47e082090a7602241b383611c76051229dc1c526e604f429d826b0b7e4b042fe453b838a545229cc53b1b9a51c46928a4d1b9a045429c879919a914e608a86b908ee14e48d28de10ae60b9c677453b9b9a2a6429d8b0c9f4f376c58e8a631bfa307c8378cea94bb29746484a4d941a293453384771f4e59523ccc17d0f31434e0be8ce68a771ae45908b07137e15cc29d4d2584ba377c52a8cdb161a0744173817d09f129766728dd9162e297408a8d24a19f18ec41050cb88ee50e2656c573195942ee3358f3f88d63cfa6e6cdcd18161b0c6114dcd8d8a1b1c6e65071a1222d747f6c013171e275435d8fec833f18fc0f18e4d033d378e02d8c2719e2378c5354b5ba0e2290a5a5cb4b16b92d265ad8b49175e595459b4e9794f212fc53d431f863e079474b50af9bda298c0be8ceaa083130482083571ac53aee04e8ebaa15b2ce45d88ba720da2dfa855c57d1c7604f2852c4bb1831425e6e684bb1b61425617c89ac815f02bc58b8b0709762be276bced70e691ffe7fb87fe9a4b30646f98d251921424602d8a82a10f016c5e98cef19e6238c6784fed80b63ff4a4386290fb605f47f68704a10312ec6b1507f8f1e1cba32fc5730cbd41e633591dc85e74e3c2f782f2887b) (ReplayFast.packedGroup 6 0x19340e28703187e115a3a3c459049632f45068527187a1b647f381fe849711647f386bf00f6092c12487470c9a07143818c3f1ffa5714a31845717fe2fc460c86bb0e911d1e7f3874718462f1c4f38bf1183e1b6429386b9114e2ffa3a3c2491c5e2f9ca318ebf1fce29747368cad1896113c3a3424b88b23f9c35f8b2115322abc57482e704ba18e43cd864d038a1c0c59185770caa092c0fc8a1c8f3726fc2938aaf0db22c847f38b1d0d72229c57c44598d7e01ec35b805b08b21fb4412903b086a1e643cd8ced17a230ec6748cd919921af4a18857313d91e6e51386c10d962154429879b0f1e3e14b2a8a2518722992412c7ed08b244dc02d807b0e0620946768bd1187633a45a686bd0db22f0c93f4825a26e38bc4338f95104a30845f78c1d0d7a288a412c6c125021b2c9238c932caa2f0c6fd47ed88b244dc02d807b15822ab454b89bd0fda40ec21a8b151da22c2a3f6c459155a1b644de8a97163e44dc02d870315ce2c6c29390cf2481116602d86bf00f6044c22c87ed086a1e646198a03104a34c4360927f140a13446ff48258c6e5b0a3f6c4590226016c38187ed0db230ba3f6d4611062275c41286b70f12215c9429431179d11663f6811300b61afc03d8459086a1e642fb885d149e219443487e090cb1b5c36c8bbf03ca219242ec2490dc618dc5fc86cb10ba1ee418783171f1e30dc0be82e713c511663f6811300b601eca11870308b221a43f08be71f2121a66ff82df05c628ea381c7030d7d219636b86d91c62074464044598c7218dc7098d7708b22fb23f6c11300b61afc3f687990bee0ad40c896b520b51fb603d8be702262da402d86bf0e061fb2418c8250d8249fc50489eb194250446ff48258c7218dc65c47ed8d6e1cfc3f68ab5157a2a6c4d68ab318662aec410c2e1114d1fb635b87ed0a722a545458a8f15262a2436b88a68fdb0b7c17189aa8e7f18e441046bf80f61afc61f805b20e11afe1c281130d7e1cfc0b88e071852327c5928cf30fb63af239fc6bf00f62a0c39f86bf16ba044c35f8a83049201ec3f6946320e62f9c52e8a491cda05f435d86288fdb36fc39fc43516951afe089873f0fda2cdc36086be8fdb0e145608aad162a2a5c60489bc8e7f044c39f8c41070a4a1442e87b90fda2d542688b508fdb092418b830f05ce2d0c0be89c28fc31adc3c4885717b61b2a39fc1130e7d1df69408ee88e7f0e1453989a714de29c46048a7e8d7f1b2c429878f1691044e717807b80f62e5c08987970cda197c18141138226017a2dccb17183233946d383458d7629a211ecaaf13f232444348c9f192a30f40be873e831f2a6411e89be830329ac5918a69184d044e0898ad3031e0222089cb97068a044c7f3877d00f6126c65791430d3e060417086bf14aa13cc521418198da321c2798c9482270d146dd807b172e450c24d869f00f2044c35f8181195e16e43bed1431aba3fcc6b145b98936450c6dd869f00f23bbc73f835714861f846ce41819dde3ff4ae28dd30b721e2437388130f463b7483396870301044e7778ffd2b8a2abc4fc8c9d1102321c62e811319291afe03d8131172e126c8a183ef0d3e0d147008a631bb635f408a83db01ea26646a88fae8d3f59ac32681c50a0a346ca5f8635842e28722dcc51b0b722f4a28dc51b14aa1464519451b8a4e146c6b545b984ba1ae45518a0d19aa33c466d86c70aea045423b91a2847b2b0c47e8b0c82270f6c35c87e51f8e39fca478825036e0d34089823c868b2e5c03d83450c6a1a7c35f87c1284635e4517888d11161b0436c85b88d7f1a7c5cb807b09f7190c3378e3f09f61baa34fc07b172e18d41a28a4f0d3e320c517888d111637043e586c11e751a7e1a2807b0d3319bc8ee4635acd614146ac805b019319bc0648e4d27bd0d1603d844101120d140c7c469031d0d165cb914301c601ec5cb849b0882022428291431af21adcaa4853d18621d142ba86c10a720b8428583448a731b0462a450b948a28d423b8a368a0b1794b35449ba286160c321866f214638fc7f086f100ee1a62220cf9300b5047608e85e51809063e0c795c8885f083c8ed82b685b357cc81785e52c6a5c9a101c5e9289106065518bf0819303242ff40af89be22ea03dc05f015e37341018ffd172e0b6403d829100f2095432f86530c92450c6a78dbb07ba10bc7838f531c16060434f85750efa097460584c1121106066038e0504ba07442b98180885f32ec64a43dd95d22c3458e8b2308822be2057c0af00bd0a463968088815f080c5cb807b05b2095432480892286353c8478c830cbe17bc3298c31015e5524148853c87a715dc08a850a85231d142fa8d14815f1afc057829105e20ee41e9825d151226a454686351dca2a3a1e9c6b70efa1a7c3a243b98aea15dc58c429195e62bac4d98ad915da517444840af95ea12fc581407b80be0ee410180af05b22e5c8a18eef2b8a03d46578b5b052201e478383dd0a9214a403d83d30a7a554c68a83e1a58a10bc471429196b637347fe864d038a3f84ad08dbb1b9214f468a825d03a215dc0c084450caa1e4472782908773017c0578203172e450c1dc89af0fda21941798a9c87732e5c8a183e107721d1426c8d15097e50444a7442d8aee341439743b9840602bc5cb914318620ee4aa443e1972e080c0578c31228619347f095490772)))) (q (q (ReplayFast.packedGroup 6 0x320c02d8fe71a5e2924717819114ba036c5b680e91a4a299c65680af14aa279c535847504ba1b143198fee815f064415a80af21a634d408940e980b60ad409880e913a9036e15a8c3d124227e406d817d0196078c1958f7086272f8c10b42eb98ba32645578bc7190e32740e883db214d05c62df801282cb42ec20140e98322434c80381151739036e61e8c99155e2f1c4fc817d1a6902be2168af8802701ec009808901b6064c0578eb301d205c47cf40e9872219bc320816501d23ea475441718c9e094c862808524e6085a087c4d12ac5036e009807b03260c44009807b0326079405781810262036c2fb81710626043c18f86371059036e009807b032602bc62680db042e0bac7cf4181886a060218fc6d9149e0b843f04171949e01e4736832f16da363c2b9863706c60c7c52a89bf13ce11d412e86c5088a453c3c88170863f0c7c216cb1709a6234a18fc11305c218dc2b981d1204642a408a8dd9130e05ec745904b03660c7a1b1ca4317fe2be492c8d9c865f32645578bc713f23244636892103a205ec06590a91f0e412c13e831f813a0c7a189c76718c6137c4884311938e12d2175c1c5168e1fc4165c3190e2d08f629b842c822735ec60c40db802602240578363159601ec0c9857d147a04f40ec81c92ae21152057c013011201ec057819301b64ec425a80db1cda044c03d8013011202bc1c88193049608f4a118eb317ae04441f58537051e343c16782cb14aa290c2798a62859701e417082cb1b1d0b3ea758d7485970b2c2278e7f23760d5c0bd896c8597369c2798dd885730dc4b118282851f160c337866128a9092e6488c6d09a6248206dc01300f6064c06d89c6847b18bc6bc85b10dd613ec29a40db80f6004c0578089072208f412580db0a9a50d2125d13913ba0ada11ec013011201ec057839101b611fc2a6968b09720c9c93440db80f6004c05781932846044c29a86eb0c5e036c5ac86c1021e0b8462a410fad9a137c5b240db8112064c29a86eb0c5e303408786c1250a215442d885310221c243c788511d6608f437882e50496036c8f8828f05061aa495f424b81120e4498885df1892077a11ec5b70ca6066463184d92ce904469e884b7276a03ba087c91909be3222057c01300f6064c05784b5002601ec0c981130bee079405784970222092c11e813116da043c60c8d7b17fd043e12e86d900f20f94a3186c503a2408c0878a551486298c3a58a3284c70d5c8f0410f8db20b8408781151ad6229c6ed411180f2518c5908aaf137e2c745748af90db22082087c3e505c2044408781151bb235ac6ed8987089e306cb39817b24c646ec197847d0cb61ff42a2424b99322f1c4fc8c9118ba24840e8817b089e4304052904a815f01ec0098193138e01ec057823d83021cc443580ef003e006473740af802601ec08985f7032614d4375862f011202bc5ac882d01164b74a1f81d1069206cc43e82b71f3e0dd43218bd70eee0f342c687ba815f02bc0c9c193011106e632a83db089e34620b8c1d10e5e0ae481140af8e7e02bc54a8a8513521af417081b8815f1cfc36080af02e254e417084df112d05c64da82e1154d02be5b48171015e06e65b48a3e82e33d6c58441138026022403d806d189a268408981810a6a4c0c0b88bb7150642b45da418f87b60f820b8c01300f6022462689a100da044c0c085350dd618bc981817110ce274c5138ab1250105c603d801300da044c0c0853502e21bac981862f031e273c4e882f313822c9a0c7cc8328461f820c0c6712d1505c603d801300da044c22e8ae5284614d49818a870ef9044e044863f0afa1bac29a847f0a9a1ad4379826904d60b3c73792c1039204f2036c0890a9611a45f9915d037212ca009c07b0496004c89b84571f26016c7fe8bad02e229b46798e030d7235a47178df88027092c03d84411fce115c7c98ffd08b22eb40098c3d17a628346788ceb04ba1ae471794670dce1f943ec8b5d0f4646b43278263199601b45f38cda80db045416586051e61004e22c83f50882115c03d824b1f262eb47fe8fe7022608f403c8013030220bc37387b310721d5c3d1818f049241cc53485b910fe307c5ff817d062639fc7e3907d0cf60ba4175835d069e06d4224935300da1f120c7ca99031e0c4451244598496115c7c984411fce11645068cf119d632f42938e7f06ae332a22cc45708823afc03d824b1f263ff47f38e2f28c608f403c87890302204c22c824920e629a45f88c1f2d0e2ffa22cd4631fce1b9c3d18be7031d115e125807b08b2115c9e78e2f294d115e220845908ae092c34f8b5c88b3110422b8459022634947f644598882092c22c93cf15ae044c27c8b1688b3115c22c44f9899e2be222cc24b0d3e424222bcf9304951106220824b80f611647f3824b02e2381c6148c9f164a33cc0e886c504ba38bc3ed84f8849711647f386bf00f6092c81d8d250026115c6758c3d19de2f4c56186b90c6e1b642b986c504ba453c482843519b611d4665445780f6116435f824b2076004c692864f1fce115c7fe8bad047a1c0c61586b903021f641318fc70caa06cc59e8c228e072c844df8b1716462c7429086550d72098c3ec445780f61afc125903b08b23f9c21a879928e229747368cad0d7218dc373823d0f46063c124969920e5092e22c86bf00f6092c5e98ac30e8e) (q (ReplayFast.packedGroup 6 0x3a8c13e8eed25f502be03c8e6d15322abc5748af9161a2c740578b2080f70224282819f00f5071e0748f9e831b261c6ce816589a63762088cd9d1b6e36c46ae900d1b6903a6009800b031a14c404495191ffd01b6009806d22ae03a47cf406d8016022400980e902ca01b43cb866d0bd2071c600846b06461a5418c828080db03a45ac824d001601b4074816503b205c441680890722359436086cb10aa216c42988110fe61c243c789c709be1344759811110f224444b0887b129a25a44618537039e066488883db262a195c1ad834d09ea06d41ea424d81d22d6407481650542002c036801303b205c44168d790d6e1b0426c8c631b461b2c2ba88552c3a11148a38253010211c40d9856a82e3002c0448391051e2f5c1f5416581d22d64009800b04c60964a4182e501120594036827b01d205c4416824d09be565a126c6c10d96214c3c7885510221cbc2688b89052236b20b8c0130016098c12c948305ca0224036827b01d20cbc045857302e209343298f3f1f3d09ee03680e90a761b04005808904c6004c0b2831f04f61344461427b8d962154408827b09b22bd453c8291a62a19240d9865884f713645784263801603a403685f704c62d6404489c7105a022c31b81d125ba21f41a48375194d098ea9c853b0d821adc36588551022271c416808b1a4615cc222831f0916223a0ecc0e900bd04767df86391ad903a60058013031a490c00995192a9501b6005808901d215ec2f280130a0a047435a833f00da3e7a0e3c6ef298e153a036c6b52a2601b4332848881d3002c044801304f603a432686eb00a2150c33a81b9838e055c165894281d309ec074800b03720a440ec8baf166e2ecc5c69403173507661488b7b0372325c35e8d651936316c6428c6b0aee0f6c23a86cb10aa1fcc41394d509e106e60ec81b904c62e220dcc2eb05e62ccc59a8b2b03722cc2163c655058d0bce17984d117450bae5c582f316590b365558aa9153e2a9c55281b98aee06e2163c3db1a3109ee07480130016067c03d961c84c713445d0407b8afa022485d807b00a207142a1813d04f23b6c96041d994f2134453f40e98026002c03695130c7e19143268e9701d221b40ec853d04c60bcc6dc82c684c712fc5c941d9965a2e2c1798b8c81d301b4a89864d1d2e03a463a84bf18cd03a6a8986450c7e03a45de95130c7e19145fb82f3097e31e2074cc6918d60bcc5dd40af8ae611d4362825d04c500e641787912ca9008e62e8c6d190e32542798c9c8017002c30b80390026016c00586fd004603fc05782b51906299c49b83ef05d603a416f80792a2220bc3c881d90fce59545b641d9983e59546fe40ffa8325832074c2df00f254445908a9915d22be45868b2307721b1412e84750ec102be009800b2a261a0c009800b268e2e5a011c013056a002c32295131a22008c010801d0ffe4eea005c0391906004c02d82b501d202bc29980ff00f20764005805f059a021c1eb802129fa120413d83fc859b2eb44778ba716ba05fc314427b84f6317a0ecc0af228638bc5cb40ff80260ad499d80fe815f004c074803900b60ad405781d92776017c19a83d7059a2d7219ac39117ad0b367fc88ee83b300e405784ed0025043e2c2833f0d6a176c1c78335059a43da057c01301d20ad405780ff9a22017c8ae8392815f004c01c805b2b8a320c29895131c5e4c0c05780d51dc654446c4901302ee3872074c0130072016c64182b514ce03a42fb8bad1c7203fc299810f0016017c0ec8363010e0f5c010848107fa317c13d8a5306761cda1b1c2b50bee38e412d92ef134907665908a99155e2b0c57c8b0d1646097416f8c44821f03fc15a80e9002600e402d85f71c722eb4a89903b228603d4b048b5d1dc63f9486e906509ee092472740ff856a03a401c805b0bee38e45d68c8301fe51d449b8d8f06c612d44cf82492d8a0b7c9298ed920fa0b9c9b08511194503fe07485f7056a004c533803900b614c4a898c3f01ea19447f28d551c9e13246c4824921ba088c75d8f2a81d300e415a805b00f62e3c35d8ee311de521c8328c83150603a4717882f103a421c314817f174d03a602f8013056a00e403d9513015e035402d948716ba2e3c35d9065190618a40bb9012815f0ad43f18012807316fc7c98013007238bc15a80e91cda002c057807901fe043c0ec89a503662e6207fc0790bee002c73682b5126e363c25a899f06c6092486e825b07ae0084051809f01de03fa1b1cb21155e2ba457c82df114d03a615a8a67007238bc07480af0bee2d6495d808a81d30ad40098a67007238bc05785f701d25874087c533010e0f5c0118021003a120424e8d3307fa029c13d856a81d335940668b59039a14e416f810f15410336867873f163502be0098039056a15f48ae863f00f6344405784110eb100e60098039212614c402f40399f2600e402f40af8f320764688407b8cea17f47be4039856a004ca89863f0c8617dc12d8f8b16ba0e2486e4013802601ec057847f0a9a1f3c96b80e9011200e4396885f019a5a4a074c07b17ce02be00980af0cda03a404482590bd253e2074c0130c2e02be0578089002601ec0c9825908d6036c18980e9218a3e7a197c98909b2367a18fcaef09b223220b8cc6309b2245a074c07b002602bc0c9853526323e7a06dc63d247102be03d82b502e2) (ReplayFast.packedGroup 6 0x192411c8257231e01f415a824f22f2071407081052a01038606e80e88193002c12c91f101fe082c070802304ba0ad402d917928e206cc0e28219019234b49dd40c9832217dc86e819f0192416a131c465083d096607f800b2b4a099c82e820b00460ad4044918f271a04bc89d929b16f1093625485de846317f472f40ff8016099c1188f4d01fe0b6a118c0230016099c0dd82b5231e0bf416993c68377099c8bc95a5008e068412793550d6a1d7c2be894a81c30384011800b0326099c15a8d291a4a45e4ad281bd0386093c21580d91a8605c68198b7881c30d0400580230a96099c07082db22764f2c25940e18016008c133819306f2466435a82b522ba05c2011c00b04ce008c07082fd2a0608c401180e1011214c40dd40e18016008c070825504990386005802304b203840e281c304ce548410e821905fa0c94131865f142e194c0d9820b03f20a04144827b1fbd0a263e581cf09890a061408fdf039e33446fb42818f96137c0e784cc84f7073c4d142638dd6099ca90820b05fa463c13185350e7a04ac27e95070585098e3758561278d0386005904d00460974070805e84bb099c11c918e84b3002c011824d85fa32a210dd07b1d3a07a475641d991a2113c460419f96461b5410d402380be0d040114171856a2d9a0b2c6850151045e33586910d2611ac2fd40238046017a087c413016102be2c1866f0f5245ec2ef40938bee024a011c0af0016099c0119515021e4d1c0b2410f8016008c08b800b0046544c29880af04ce54548e981b302e2023c10e81bd044a190c11182db05aa56bc02d810d004a067c13e8dbb03b20934191810f0e7617fc2ef84690dda4bb2126c5f71b1214fcaa941d996462ba458e8af909d62c320cfc1fd2a2505c60058023015e099ca8a8165905209347cc916f22e102be0058267004654540e280af2556191429881652a2d02be011819d0016099c0119515038a536c05791d3049a03547cc8ff702e2076435a80b1067e169ca89417180be002c13380232a2a093413e81c504b6474ca89863f00b62a0c0b88343033e42620ecc57d0c7e19bc16c84a68047008c0ec82558c9e094e8a0805e8193032467341d984a6002c133824d0cba09540ec81a129e5095600582b52d11094e011933b00bd08f69d385fc84372c8c1dc89bf15862c7417186331d15059625085ef271d03261248e2105c6394a049d2d5271d008e01180c901264c643cb92d7038e14d2049c2550016099c126865d019208f410c821b04fa011c01185ab00b6094cb1a80d902ca0b5c02f800b0f4e58941338d0104b211a40498eb52aa619dc45a963c81271774376809284b300241ca83a484ab002c133824d0cba032411e82190436087413e80470366008c2d5805b2b8a094c50c96250ae2170c02f85ff0dd611a437785611e0e554c05485930cee362402b88191aaa092480742538c9a07142bd80b720b10936005824b856a56920e7c4a326290326011800b04ce073c32e80c91a9a08f6a79800a8193002c2f080c929e5073e011800b209a073c2f0866d031a0a7c8c841cf8016099c06481ab105206340d081cf03b3099c13a946a839f160c99740c98016474c133857b03821ad40e7866f0f520b6406441cfa27651aa0e3c6490dda10da0dccb2307ba2c9432a8b20833f2ec40e88b3882e3016c677817119e50636133827505b5062638e83cb001105c66788bd307c232f467883db19b5059600580ff856a56948bc80470855008e0058267056a569432e802301fe082c8bc81c50c8d044e16b83770de503fe0058267056a45e4ad2865d0342377402393550afa19ac08c902e8047002c15a95a52c4a099c32e8a6722f2008c0e2820b043217dc6bc805b0a36525471c90dd1fca42a46aa8e4f0512524a011c00b056a45e413395a50cba068402393551bba15f450c401384b655bc541400b8016004c011854d0d3903a68b8886e815f09a469d407b837a070c13b82f68047008c02f406d8c864be2028c51f0a3a2dca011c3410017002c0098023232e0624041813301aa4cf2011c00b0112071c0118b6b0026002c07481c700da01ec0118051011202bc1678d8f02e205944c340af81fe51d46ce8dab194635746db8db50aea0f6c68c86530dde14dc02f839104a6062404080af09e213d4238810d0c0e0562057c5750fea1fdc409882b262a574430740238026002c03680e9038e01ec028808901fe39b405780230226192412a81b9031a36045f88d7d033e36120c6c07928ea063423a8171183e37f4700825d0d8a15dc1ed8847060e1e4440e823c837309543248bff1b5636c46da819f8bea194c79f411381fe02bc01180791cda044c6c08bf11ad6361c6ae8d8525b619540e8825d2979044e639818d022605c627994ec82272ffc6db8db1031e36d2028c089260601442a186750a0a06e203dc1c701d2002c009807b02261a6413081708227004c00581c700f601e4074806d1cda022485d83e5015e092c0898d8117e235ac6ae8d7d0ae6097436284750d5a211c385881d0a19044e005806d01d2004c0e3807b011242ec12583e5015e067c6c7835716da4c34407878f10361434089419f801601b40748013038e190c03d808921760f9405785f712da2ffc6d58ca31b4e36dc6d881d10ae610cc3298fa903c642a486086f1063602849d780812096))) (q (ReplayFast.packedGroup 6 0x17dc0b2873b0676329c0d4816882cb09940b98283037a070c057c025015e019208dc0b90016472404984470536152c1328283037a070c8b580648173046c06480b902c906ee15284ab055505967cf882900f2002c049817323b606ccb0b826506f2111c2a581fb0ca619aca6c82e520164724394942f2c46144c25b8375072e119c2b68177013a05945bf8e6311dd05966418fcd070a1da45ef8f650d7a16f208dc093019206cc05c811b03f63e7a08dc00b012605ccb0b811b02c905ce2a68731142247220b2d4230b620e1481e8f911d6d046e223854b239210bc14d84b3054630fa05cc0c90016024c05c87c30e6102e6064800b0126221c20780af82623852049c00b04ca024c057872106025204a3f87a72c660aac0ee819f0422017c8a18240815f024c0058265015e046c023827d01b2286469480b912820aa489e85c50b8e05ca08dc05f012602bc3d3811b282a06541b881650dd219b40dd84c882cb19b496b86eb22c21a3c34985e9013e0a0208dc00b015e024c132819502360594323863d022e095c20141658016099404987a7015e065408d916f0d6a19140b2846d0992094c2f785b484a716741a58373013e1c9a0b2c645009216d42f784c881c71a1c0b240af8126002c1328253015e011c13e80d91432174c69480b90af60aa489e80350b8e095407140e588be0f3a071c7a72c462852057c05f015e038c12980930f4e002c132852f068245bc35a96fb0992171c22d8cab013a0f3a057c0e30016094c049832b04ca02bc10b8b970c9e021411640af8f4e10948b780ae81c7002c12980930f4e099407182010532039402f824198ee1bc48b7874c81cb160c33080e5080108762c1829f0d69038e02f800b04ca024c195821d042e2e5cb09825318ee1a7c1388c8301c601e46bc82ab05ca3624264828f08d2456c3b4824502ee0904114421d972e0874129c09300160994129804704fa036469480b90b89094e005825d0126094c02f826514ea4504325864684a70974320825284bb2e5c049832b0f4e097410b8291013e029c144823186e217dc1e88230852308a4113864d0082220a144c64d1439097604987a70512047c04f80a721560972144c0930f4e025404d8041143215f412ec3710bee0f442644239812a027c113419384724b52049c00b032651fc049825504b9024e02f834104ba024c99d82c2847b192c11e85ae84bb024c357800b04ca09748e482890f2e0a64101428980be002c1328b97050606cc82e81930126097414f961706820a4414485752a9254ca101c66d0bb2177c2f48332837706ec101425d80be002c1328b97050606cc82e80930d5e064cb0b834104ba03c4165864911d6071c264846707910b2e1488d150ae60a22161c0c910521eba151c3410d5e0994aca862b0c5a1ba480582830dda284a14fd0a300ee4a6212ec6af0c863f84816424b924a24cc44f893112560f4c48541d78d5e09940f086de81e34a7c7de40938016092c078809304ca1ad42c19473218e032402f834122860fcc0e5804300963822049c0f10496002c13286b5019245c412a88290396163401e8043009609740eb809284bb1184764823083af075c83c40f180be002c13280f1218e092c06481932c4606cc35a85830ae2585c1a0825d05224c6432492d70cda1a3c0e3855f0bd20a02148c0e3190635e41448e8b051f27bc7f342898e8a3c1a12ec0f100160994863824b0192588ca3981cb007a097423682810bd20f42140ce1700110976005824b01e2032413286b50b063f34b0b83850682320c0d985710ca21bac289954b1d163c1a078c0f100bd071e04a828081e3092c00582650d6a064c1a080c922e20a2412e919d01d223ac078833b051e4c64324825710064a2c155846d012e071c2b6428f801609942fb8259142909762c49623073a097400582650bee09641e68230851320a40e596230b1a00f420185f725aa08c2140c09f045509ee19d82b884bb16241f587348497092c02f4259835208e605082388497002c13286b52972002c132857f0192167c2d1824b25aa1322125c1a908d208e647583c68377028c053856e8327002c13281932392417414181a103761c8418094810f4a0aac01a82390e26030c9f490c90b9617547d842398602099415587210e9a1bc20ddc00b04ca0a0c0d08217032606ec10ec49b00bd06ee0c9800b04ca0a0c10e821920ba045c02f800b04ca064c82e85f7050606840f081c303760a8c357821d228655ecaca82ab0c4a1bb426484690e4e02742b641bb8326002c1328283038606848e486b50c3e110c1c386f102620bfa0c9c00b04ca064c3908301290258cc1559327033f160c59d84008327476c06440ffa01655ec98340c98016585ca1e402382b20b44378400b8046002c064826701fe035c8f881931e9a545415a819f037a0f5c12780dc833f3e7c0058193004603fc064826705b60544978419383260324005802301fe035c103824f04ce3e6439d80d52a61064e07f80c90046002c13381bb056a064c17e80b10c2a1bc207fc0230016032413395a5209a0ad40449521231e0bf49e381a1024a1bc4864968129065244053809f01c312a41e440c98016008c064854d278e11fc13386b5056a56948f8916a8193002c13380c91e9a197412540c984b2002c07f82070416008c13391f10192) (q (ReplayFast.packedGroup 6 0x8f4a8986b508e20d240639613096a02e477a96c505be3d8a05cd5b12b8a02e4ae28ccb15f20924088419b8016099404980e10506035c06a8ff70c9a08ec19d802503ce584ca8986b508e2031c08d819a833f082450e419b8c9a066c0cf41e78dfa1dba0cfcc83069208f46b289c7039a022c35e86cb10aa216c3f48709092a213c93f819f05be09243d5867e833f0b3416f8ab4833708240f34183974a14745c6417394fe147453c41118222328c6d38ccb0aaa4a3a0a0c00b04ca064c9c7411bab52017a070c0e11f3d03de005809304ca0a0c06a86b51f7a12249c7873b194d038604980e108da0a9a070c00b012603dc53a80932a2603840058265050603dc32880d501ff04cc8cd40f78a62544c132828301ae035413f844301f24bc407b40f986de3b7c17b914d13f503de132828301aa035c22186b50a621264277820f2b2a18b40f080fe81c3024c29892f10016024ca8986450c7e099414180d514ea062c80940c99b1a1a143a740bd8b0603e410e40b98d7641a2057c63f1f3902a67fb82f6812702a400594810126099405c80b5017a1c7c057829d025e56a42a68782815f02a400594810126099418080ae817b51fca40830104ca48c4057c0af055502e600580a901265204a3f830104ca41340d080b9055648c4a7e819f0422070c9db9469004902e6a4080afa7961534a0640a98016099405c80a9017a1e5c14c80af0192192413f81c31432171ca8040bd8016024c05c80c9017a070c057827d143203642e995be817b03240058093017202a405780bd04020a6422380e10472046c020804901ee08b432786f10b9617548128240823728642e886f081c3002c100829903ba1e5410b40c9801602e405480af017a509c00580930152080414c84471f3d02f62bd8a191c760724a6485cb0ed60802057c00b017202a40ee809304ca585c05791c9287a0a740e188630a9a07740328131030502be7cf80a90016024c13287eb088d02a604980b9019202a4005826502e602a405e81c30172024c005826501c20e4405795a90a9a1bd2057c0930172002c05e80a9037a070c13294fd015d03860058093017202f405481bd0386071407093bb04ca53f48a18c77015d02f604980b9017a0326a8e866d25d24eea05ec0a9017a06acb648f9f017a024c05c80e10152569c0d5800b0122096c13294fd06f2111c2a5812d1a3a1ca40fd84b7285e0ae41c885c9035200247528453014a3c2c0a08032817b002c13280a90172024c0e48ea0815302e4049800b015202f4a8e92d70cda4c642a6811b0a6a161c12b87f0817b002c05482012c2650f415b80bd0172024c13280e101924eec1c882170472092c12995bf033603642e180a72809094e04983911c76093605383c884971fc41138d01042b026c1e4419b8d5e4a6c93286f08193080415b8265088e0c4c9328d43049e010411682270dd2028c2b440a98172024c054866d25d2024ca8e93ba81530324049800b04ca02a4ad4854d040245ac93286f2815302a43578093017202f407080c9065608547cf800b2c2602e40498265088e350c3948200815303240058a19008200ec05c8093017a5154329950b01c2320c5d4961304b60e1403c819b0322293c054843f24c60c420cdc0b90016024c2a58201095612dc1c88e8482370934a8540e18b0619bca2a40bd812602e405e857b019238ec2d986e925e24eea05cc0b923a202e4064832b03c102e60058265017205cc08d80b904a60cac10b80e104ae0a42070c0b906561e9c129800b2c26046c049826504aa220c2c6803b00920104a8595a901c232940cd40e18322038472f80e388d60f42070c5fb01c611ac07086ee8337046c05c825304aa220c024803b08da092c3b1819a8497024c1bc86530236002c05c825304aa220c236826506561e9c2c6950b03760b94ad493c508e20104024803b00f2584c2fd80e31f760f240bb8513095a092c5bf832902d6040c477424b9f9a320c1c28769049613645a8425581721e9c129800b2c26024c08d864504aa0e2c8dc92d3072e098c0c8820104e21694a5d95bf159109c63d383970c8a09742d98e0f2b7e499406c86f10082038a131c7a7084610f412ec59d1c75095605c87a704a6024c08d909f07da095495592370a690956005832b042e584c0498379088e152c100872904aa45ac2d242558c8a1e9c2f78785232a562c25c42538126046c05c863d0cd60de4855811704ae3e7a08dc0b9001609940b9811a84834b4c3d0411b823602e4120832b04aa220c02082530c9e56d2129c0b904820954441803b06561e9c08d8231014e094a12ac0b90482046c326832b0c69094e10b82908483002c05c809304ca0904ad4854d2d16187484f96928483002cb0980b90236080485585f70482190c13293bb04a6095404f825d0692409212eca4f1f6e3f9c6c784b51cda1d745b64255810a047a129cd0104a608bc04f902484a702543bf42418126190c2a5901f14324d9c03e411b8172002c132811b02e709f469482a88237046c0498c3f1f3d05a604a80a1083d0596333808a8237002c04980b906563e7c132849d0122152c0fd8341041e402c10083eb0dd2407c31540b98126002c13280b90506070c0de811b02ca4c640b481730a6a4f14057833b010a098a0b4c49d0f9e02ba0b2c0b900160994141905d0126) (ReplayFast.packedGroup 6 0x24c01180350356466c0998463188500d600580932a260034009802304ca09fc14180d501ae03fc9a780f88047544c2988023017220a40d5865125ae54742a4848902660a5489e4023aa26099413f8283004619443cb951d05320c8c10140238b0619bc05e86b506f20dbc277820e8027024c00582652a2600342bd8665068204cc0c58a21054d0036005809304ca01e40d9800d00260c04a40871b28fe1c84086812503f206841608887219202c404780650ae2505c39b86f10ca6008c054908d039e4002011c08b105a1af40e7933f107e2562009c093006a455c03c807f04fa024c06b80d5004600d4299800b04ca4a7489e959108fe04cc0098095013a0572009c00b004601e4049807f01ae44f413e826501aa4a74ac882a9095a01b401a86fd012217dc00980e509b501fe0498035001a01e403f81bd217a028c10b92c280ff01b40058093006a008c299800d00f2099441481ab01d2017c23f80e080db00d4a938092806b003403c8093006a01b405781bd2632085c0ab8257251501b6005809300f2003401a806d00fe023400f8021106a06ac10b8649038e4a7c9c7846b01ef0e741e4408d812601e40068035011a1ba405781bd042e03c612b9550815f024c0058079001a00d40368f9e811b01fc005809300f2003401a826526321baca4b80e1105203a415c8a470a0611fc37788eb0d023ec203fc00b00f200d403f808d2ada03b42cf85a3015e06a404f872a815f038c44240a992da261c4ae8f4913450236049800b00f2003401a806d00bd01fe0058079006a024c0e0826529b61ffc44384c880db47441328531268e4aac41481ab01d201b413e8cf91f6501b6298949701c2140c7cd4035801a01e4005809304ca008c2fb808d1a0201b40de80350dd2055c10b928b038e029c7cc873b031100d6005809300f2008c046826500da06f413e800d006a3e642428f97127500d6049808d006a01e403681bd0046002c1328d0104fa035c2fb8f9901e21cec35785c523b201fc0ae80a5013a0622046c035004617dc0068079012601b40e181bd011a1ba42968217038e03c48ce8079037a070c0058265004a432439d8fb0811b01e403681bd038600d401185f7001a024c0468127233a03c2046c093001601e403681bd0386008c2fb8265004a432439d8895011a559412c8fb0811b024c005806d00f206f413290c90386009439d80230bee0ff403fc0951f6101b67cf80358046003403c800b0126099429895130ca2070c0de8225006a035413e92f103c2564201ac53102be1f540998021018603a2011c079038a3e7c03c81c10126002c13294db0a62544c2d086b50cca008c13e92f103ad008e05480e0801b01e4005809304ca00d4180948128fe1c84105820d02ea049491882c1093a432444394a31f3217dc3d6803d004605340368e5f001a01fa011d47f0602008c0dd949080db04641d6403580f2024c00580af006a1bf4849863d0a5a045c8f2808c806b024c2098093006a035c0058079015e17dc05c82651a0203dc0368079105244f423f814081ef01e407b81bd012600d406b80d5001602bc2fb80b9088603c207bc00b012601e4057803504ca340413e80d701aa17dc05c882926aa4a7489e81410552389c09984ad075a53dc7d8809d24dd00d60498413012603dc03680930016585c07b864300f206f40e180b9015e17dc0d98265050e35940cf80f10ae2162422182b9028238540768153029a0fac01a83e51cda066c0a580a10372064a01ac10d1aca17dc0d982871f22046c0e38035014207e415582e5035e05940dc8149028506e61da816b046e3d1c1fc41af8dc606bc164879d10ae50c404541af9c263e120cfd25f01ed066e7458d8e8297476477a82ad029602941f58e630327317416f8cbc823747642fb81b30236359a0a4d43f0115050e6168c5882371f7c1568119277503c603c800b04ca0194078938f0326096416e4119814a0f4207bc00b012601e405c8f9e81c304cca4b40af84ca536c0e281c10afa02bc17b86b500420354061820f292e14cc50d40b984ca14c4a8986430c7e06ac05c80d704fa4a749789590817314c4a4b81330a92050a03cc00b012609941418079290251fc39081510292053c16080b901624c64005826501260a0c03c9481029205440a7947f0e4202e418087168173083424e878680f3024c00582650506038403c8257200501e607b80e1012601e429680b91a723bfc62f808702ba029c28380068173046404980790a5a02e42fb80f701c2002c13282831a02046c287814f0336027c0538fb10e7608c20cdc227035e085a08dc00b04ca1ad4ad48485028104661a08079817203dc07080930016099414180c72c26320c08d8d790336359408c84b51b1e06e41678b6d00f23bd478c8f1d0526134ca54407980f2229c0ff8ca3273904666b28d791906059441689c7039a022c7db82df2a72214412483570231066e049955901c1046e77f82c5014e4f5c00341199e0a31a207bc0e10126002c132828301ae035432180f70dfa19ac97c84430223046431240f78126038403680930016099414180d501ae038422180b90bee190ca8980f7093a019410482c5205102e607080930016099414180d701aa3fdc32695130236002c132809301c20a0c06b80d51fee193411d833b004a067c0cd8ffd03ce))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc4544195832a130a11dc39b0e9d06561088089056a0814014839b032a0da4366823d0d161d3a11cc241209a084404482b5040a00a498c864904720adc14186b10d9a092c1cd823b0e9e106420684e90f0108ee324823a84970da41cd80c918e108f61cd874f019208f2120c4c3040a08440148e710f4e0e6496982791b1a0704064868b047b4584377423ba6621a3411742398c92025411bc257045d08c630f858c843b4b4c04a8a47209a0a0c04e852d2acd08460148008841b22541f54209912e149446142078d721aec5784205805217e404486cd0569073e0248279033a0d2a0e0c2050e9d03462b7839b0fa100a604482b501ea079436685ed01a2070413c827d027a00a40ce80d501ae002c11d85b30d6a1ba4261847101124b4c1cd834120160fbc2778537040e02942b182110ce2096c65f90271b22073c45b81dd049212f44b54207a5a60e6c3a785628053130c06881c104fa04f413c8089056a1b342f6834100521e9c8b786b50b36458478041cf8996043456d8b01160a2bec8068b02821b074c02e81012c9a3ca4b27402981120ad40f2839b03824b4c068874f06821b342f682790f4e45bc35a85710b361bac2b1832b26760d0413e813d04f218d4089865d03f200a404b80a3128500a617292d30e9e154409e856d0a6e043420e813d25a6031c0448cbf2d5a409c1718179040e250c122830d0f661d4441381470052073c318928f00de183a103c41d018e01cc04c814703a61d4c56a8ad1158a112c88e41c181a2022415a86cd0382081c2d395130985073e2ac8d12821b251c4a2893d127e252408689388383034404482b501ea081c13b84c3040e07240e086cd0b3e1ad42d382f7035203ec0f2839b01124504a17913b2b2a073c2b281fd113206e446d41cf8e9e073a103c6cd0bda0224100c13d209a3fc20ebcd8303ae07864b584bd12f1075e1248e0d20f903ee82e81c50d6200b2068c089056a1b342ce80d104f2012467d80b7033a0362068c089056a079436685a90bda154c07a839b209a03ec26183412a2604c4068905d0d66075c04b80a30ad5075e826803f011207f40eb8099040232fc0f088f5128a24fc450906f1219078671481e10492080c1d583a71d61080e10d90848403230c45f81ff897a23120ebd04d0112075c4a1822d027609140fc889b113e1c3444e41fd997e3d3cb5681791e41034636685ed098616a4826834101123fc499d80d083cf237c25e88e081a352fc10780d083c3241c0e8899c83b701747148f3d03b507761248b9483b7397407e964681f71b342d4904d007e17b42a981e50736130c1a095130262026c05280fb014e250a07dc0fb03ae04ecb5540fb8112096c07d8cbf1e9e390c17c8a1f149612f452041d7917e2314466837d112d073e46d8e6317aa2b145078cf519fe3d5467b406da392011c0e0806d081d07368e08a80837f228c49c81bb9e163c341d081398272404409c8f111ed106e678583a31e1901b6357857f04de01b401241af8c9a16040df85b2835b02941e4419f9ee6000a0cdc2130c3e1884a5041939c6e38d20a9c1dd02a505160a28b850a4a27320c5d1d12b21062626e84cf124d059646083571185057e44a83f082bb1b6436a891c82a71abc35986de82971ae429188a6829315cc35c85912ce6205c35193c280a301443558b84828b147427140eb8c8603ac75340b58a463302043c0870c8214cc69c82c51dfe42f40ae8209014e02d49518893084d050e04281a680271b5c00940f184e603c20a0c6d91e6d049e3358378823716ac7c941198c6e3efa049c4770125045e5f08ef11149043623b900c81ff19bc1bc40f996c622ba078c58b0c05006e00d866281db09943bb40e5838a34aa070d1c7000d03161908006818714c41f340b98d724022057c53119f902a613a813081270b8438c4091860a2222046c6d9100d022e01080d5028901fe85c8a2c80f3076c18e406d81da1712031c6ed00ee189202fd07b04363a4a01ac51f20f9008e1b383612945004e36c89f08023120caaf86b4801b1b24003400b8d6215fc2c08b70800f002c1328093001a004c003948128fe0494008808f040e4d3c1fd871b0a9e5032008c3010f2a02c2003c093004614cc006800b04ca00d4043801101aa035ca83805f1a72001c0ae8cb30265017e06a8265037a3e6486480eb0e6d001e04385331a723bfc0ae80a72426001c28383388023008c0498035010e193c00580910a6650f485e815f037a004405180c32586104c0d64023804600d4049805f01aa018a02fc00b0122003404991c9287a01ec0e1934f0b06049a011c035001a024c011864904c219640de82170c9203c2011c00b0126003401a802300be0994a7e801307ae0ae403680d504fa4eec1c8807f0792025404f809d00f101fe0538081014a01e6099926f045d01b600582650126003401a80230122017ca7e8013287a070c0de802507f6120c07695bf253645ec0d4800908de031202fc26529b619340e2805e80cb02049f340638046024c006800b04ca32ccad495650a9a035c6e786f722d60a6c8e4405fa97215ec2d9921b262500d60098f9e8047017c009c00d0016024c13285312a26004c18094810e360b0404886f100c619bc2e585d504da07f48a193031a023ec439c92d28027024c00983412ab1004e009800d0016) (q (ReplayFast.packedGroup 6 0xe6a0ddc5ed001106b621483f72511065627791708237065446c410783c6041c08d81e90436127c734411b9d26127c7334107a0f607bc0f68fc28127042421081031ea101167a7804501fa041c73240459e9e389472b4033803217cc2f885eb056609e413e96250066024c04f8095078a0efc1e1809d008a0a9c0fe811b0359065612488ec808b00ec04e8095018e1e9c195842b14320b6c9b885710b1a0b943df86190c461bac0b48513008a3e040ca81ad835a22da0cac0451f02046e08b811a808b0654102816f0376232c46188c5008a23020ddcec70b6206ec46f84730382075c4978f351249075e12487050dae38cc4a8835712fd07064cb8f3512b506ee2d8897912e624a44af894f010252340904195822e06542608a78832b2b6c5758aff05e23cd208bc117098204040a7cb8d04922d4208bc081020304047eb8fdb1df20d7c7ea41018202045a049c2790066589413e80190be617c42f582b303ca23ac04981c103761d0c0ca814f03ae046a0a7c27d03fa053c0ab81db2cc106ee475809303c206ec0c881d30fba04340f18249125a12ec49341e191d6024c0c881d6838323ac12d81c102861f040aa409388d20a9c1e48d010a5e024a0edc21f0dd5075e79681ac81270cac3d38d011c7612642c6403384fa09e400c85f30bd60acc01980d501ae07944758093013e02541e1809d03b607f414b83031fe2153c3788443068e4be48a681b0812700ccb12827d04f2006415981e10be2024c2f585f303ae455c08d41d783ae23ac68083c9032a046c04d81fc812717ac2f885f303ae079404981ad83ce06b20fec22f023e089c93790c30e2d079e26084c715dd024e2f985f10bd63cb4475819522ae024a0f1c203093e3f147288e6a83c3006439c803283bb2b6c5758aff160613cc57d41db8a623aea0ebc25b22ae23ac0e0cd01049906b657e84d315d5065668081ac817b23ac1e4403384fa031c00c85f30be217ac15987a7065602f404f80950786027479982970d5e163418185370ad61bc430e861102d21bac28980331f02024c08dc15b11d9024e77584c109a62e42019c385205600cc47488e711be052c46e4033806640ac2d88092822f415478b904f06be4142049c117098227245c38b83167e1ae4049411797022cbc5a989cb172a0d145a040bd803217ac3d3839d0656078cb12827d04f217cc2f882b3017a045c1e480a7023606540ddc8c9118612ec462419583221e9c19581d30fba06542c6821714320104113815a832b06440e987dd0136065208dc1910f4e0cac0f18f2d0236163410b8a190082089c0df4195823e056e20288e482373cb404d811f037d045e3d3832b1a0238ec2c684250c150436b158970817b00642f587a7073a0cac13c85f1068245bc35a858d1fa2340423483c8808b11cc79a4033934e29f45398a710a8229ba00cc089056a0064a748089056a02f413b910b0d9a022415a8019017a09dc01980650bce06a400483330e9e0114079c46f0a66455420b80a502c102f6261808900660194141826b209a14c41a08b2907fa025c0ad406581120ad43668065098502060ee8b5280cb022415a80190bc6019413b81a9235200cc00480f506820ccc05e91d3109a04bc89d937f27ee49a4040874f0de2029c0fe90c3197e409c6c881e1049207fc46140bd86660d042f180090352022405e81ab10525134244874f227a010c05281b903fa226205ec333001206a404481c306fe02043a781fd013606e4b544081814a08e2032c089056a1b34261806504d61acc00c8089056a178c019904d010202549a1803f0142027c04e856b025a00240dd96ad03cd02060198089209a02041d48c7081030194019826b01e6022415a80190bc641348d48081017a41340448302817b022412d80090de21e5437985c9017a1944231819503cd02f6004914122c23842040c089056a0d042f180092286046c1b483ef06061bc42e4874f0136347a032c2830067022415a86cd01120ad400c91a9022e4b4cb12827d04f2178c17d81db038200cc1d485cd0e9e0194237874318e1019696982fb0e9e58d4a8984632352020405e8650806707042f184c305f64b4c11c846325a60bec29882390666544c8d48089109a0294328806501020c8c86181f90bbe3ae432981d70066409c08683651195075e0eb8cbe84730ccc3a740818102089a0edc089056a006413c85e305f64b4c19981db014e1d3a108cab515762acc55f84f3156d045e04482b5022e1b320ebc1d30612360c10183a31d55045e2618089056a006413c827d2c4a178c17d87a7056e46a496980c703b60d048b78f6703be0e5414086b524d20294053843f08c615c437785371af232fc813810d0daa045c10282e303ae230446388c30c1a232a102c1170a16228c4568f351149043608684d709962baa0edc089056a00640e0c5e30011034624480e88033006413b80292216130c00c827703520814014800901a208f20dfca7f14f629bc53983d914e1065626581db14f5006610882050052006437e821d06d2065411d839b019236341c0852d23b9065601482050032022415a86fd06d2087410885310d9a0e0411d40d183821a2c2cb40198422081401480890482413411c81950986028404e9343012a00fc0348019025a007423080d10a520fac76b81bb204e5ab483081bf114a) (ReplayFast.packedGroup 6 0x4f48af8e288287017426b8916806f00c401b8e4a828323643df8143048a39cc49241298ae607442e0849f05150496373907d0f7210fc0cb831682271c3c859930c820b1b442a58447011f023c91d80bf00421e14258408f896e587c2e49376811749ac003407981963f8a02ec0e1001701b45c2800b1b4a192400381d51b4201746cf8b85028206cc11e405d970a07140058da5000e2e143248bf52c6e567c0f28007170a17b466080e512c628e40c881792095002e5fa8cc1000e2e1402e8d9f038a07f403c82df05c6318c51c8267209a40748ab808f0116002c01981af29ce009203cc007170a1934577824900f20714b1b8da1061e3b143da8c63103e345c4718da280f32e1417282e718c64c0c0e2826702260a0a02ecaef198209245fa8b8500a21ae431b848f18c6017417286f10ca63d147a1867b1b4607e49f6405d970a01446608bf515de092431b86b9091e318c2c7812904ce01740d982190446088416d823d0dd6027c05385ab1b461b543828a3922ae4be4092815107de258c0778d5304f6398a02ec05119822fd457782490c6e1ae42478c6304ce04a45c2858f0506041404f89630146017405383d1069209ec04c81a722ae368c51c82e31cfd01766608aef170a342c03c82fb014e017490982371d1d04165c2858f000e099c13f81410506368404f80330bd604142408d0b05f6029c3a7878501b7036c3774129970a01446608bf515de092431b86b9091e318c2c7800704a61efc6d186d50e0a28e477f808f04ce05041418d531b420c8c094827b1b2e057c1ed90ef21c617ac911425399822bbc12480070366094c13085eb04b22e140e181bd1a162bbc13b801912c63aa402e93811b450986366800684b3258c577800721ba17ac68581a91a91095631b83b10766422a129c06d01c208f66608bf515de4de4acf8da1170a07140e18d9f047a092c6d28249049b2e7c8a2424ba34e001a11ecaef1b3e258c685806900ba3a8c11e85f880f319cc6858d5308de0da403c83e88487469c044423782f228e20a0ccc100a22bbc11b8c630db20b7c0a08da5016a1e3cb2a80e117e905060a08006846f08dc0708bf5000e163c7e988011b462bbc66081411b4a090632a82490bad08de2c785b71472413466080071a2e155c0f291f117ea258c15b81910f4e567c0bc858d1f6a3ccc0abc1031d010506660864902820b8c16f8a3918c64c648268157046d0506660855717ea1ae42c789630282200468b85be8283192402882410282318a120d31900a2099c826811305ca345c6d186d50ed2456c0bc8245200628e211fc1d503c908f657793bb1a1646a46d091c70ae62fd40e886c503e61dcc3b88811103616541d194fa835b2b342698ac6831739d480b81ed2031060eaec9277035901c6038842907ee458a069c71123c6034a0b9c00d1321054e00688d2828b002c2e7410f92c605f445240b58d7218dc3f24047800e19bc2d586f1008e0c0a036cfb9000d014600386d10566001c05a95ad00da2764120818302e61b940a28051021e08f417387b104921edc38486e10cf603ae3298c7080db02d412581450aae538c13282af01ae0354075818b00da11fc89e40eb855e099411f82431966054a05ac24b048205148ab85130dc21b944f487f924be4c0c5fd86ff0aea02d4124824d17b25234075424d93d21fe405a82490a26051498186ff24be2fec2ba86e10dca0a1ca468593036609343d887b50f6e207c38488e30cf6210432980430de2035c1918303025304a4133967b1c3109360a282e505ce216412640b5ab5602d465b41af835e4c5c2f894be849b09347c48c56849b147434d424b828a35948ab85148483144c98c81450dfa014211ecb3f0a3a2d0a0a2ca4f28461f040a2423b830e1f7211cc2e50de61bc429b865323760c2433e41c186ae2e7c98640658ace14c48e386cd0da201940e08229896212dc24180ee844b001c0ddc1bb0d9907060e087850da2008424084b3108a03ba10fc0a50089087610e83ab074e3a3210ed06b07663a2210dc21b000d04fe298813f0a8e102a085c10302160a2c8de831484371b441578019043a1bbc10d8c4f04ce00243668b6f038a41748f88885096e048c016421d855e252400c854b1a6e134c689421b8012086c9818b6e84370224658800905be2b543748b6f038a155cb1b8be51a8a3b14b2a82450f220ac4114420583fa080e157801883fb1b4400340eb88f2164a023c2af0b0647247d480eb0aae011cb3f41cd839a2d5a0f3ce451c9207a472341e3a1d23b3c0f690b6833706a410e4091ac7202440bd8cde830f349c0bd8d4119c505d6459891f2d3224d2021c0070d9a413400382850506010c15985eb003203b43c28c7081c7046c45b404384d61acc00380431a7a0062021c5eb071e176a014c0b10425008e01480230be6001a011c02326aa00f402580e30051008e3229513005211ac01485ef00861e340d08175004647940cd869482eb010c01485ef0c8a06843c68361217e1a5c04c80a31f32056206dc4a922f9010e05895a68053001c02186450bda476c37e95170afa1e340c3903528b641d41b5866904ce539c01486d280874d54021804703c646448ed80db014605d20f1d355008e010c052919123b605d60ac82d102e9078631b8d0883b71aeca2141d7808608940e541c18b92))) (q (ReplayFast.packedGroup 6 0x17ac48d839f121e005c7fa9052802f243c2b980e1123e18dc35c860100622274290800710ee21d405a875d03c246b440d81b3036a06dc46b85570f8223c448a89110d8a1c3c3de834f0ca6196c8a786ef04be14dc00b83df09e1038607080068063001c01880e1a34e0492018c03111ad01d67dc890a8063247c0a3891b01c2247409a80070c86455c92f92f9121e144c48a89110c72113c23a84cf008e522c48c800d0ae604841ab805302f2203c40b88110ca646b43eb880b10721bbc20385790a6e00c4a62855d02c601d20b2c4bd122103860a380e11235054e35d8910828f001c8e78125808e03fe267891081c3038448a800701fe0494935891e824b001c070891501fe522c023857708a2195468c83db033a243a07fc91901fe243c279891081c316dc300852d01c2244c2a68f012632235a07fd15711ad038625d891081bb18c4120405b925a23fc02d8991131a262440688e501ba09044c740dd83a216dc0f281fd0aee19240628653022620dc2fa881d104609143438689104e1de40fa90c103061822062cc7126321ba413380c500322de4077825700fa1a4c06e809b004a06f411740c58dd217cc235878a80730b7c01c40b98c9219ac12b869301363ddc2df407382e623fc7dc892d049201e447280890dc60b7c17181431156455c628895300ba25f40398d17270e06cc0e089888113092476287b102861ed43ba881f225e238c0d98d17131901e649686730b6e0b9417386f102863d0c338820b11c901ce0c7898c808f001c02381bb0435011e003808911b6011c47a80790011011e0398947008e243400481c51a2d011e491800d049201cc4a382df1d8a011c4a2407391b602240048073044a086c0068923049218c400385e3128a195433d883b103e238c47a8079838a155a039c2250436003449182490c62001c5b089450caa1b3c33d883b103e238c15788f480db1374039400d80da00348ab88b680db01e404788c1000e01b405c88cf01fe031407288cb0c6e1ae436a87891026230c0b292150eba057c8e788cc817322dc4608079011e003406280e51196011c32188cd25f2231c0b280b880f3001c03c80e1118203fe29188c281c31bf40064079801a01e429891a701ca232c84988cf0aea18cc07f80e10e462302070c15f018a039446583530c3501e646480ff001a1bf4460851f01c201e446640ff801a1b5c36a88c70872233a070c0e51196230406286fb234e057a03cc1d50c9222da006c00701c2057c04491c7117a003433988c31172133c464807903fd03868d3800d800e3ee400391c7001a230c4648197000e473c45c808f001a5ad40c888bd119208244618897018a03944658873119a12ec46280e10dae1b6436a88c71176233c0c08267093a059415c8e2281c318dc35c8f7510963b0c3b4814b10721d541ae849305da0bbc11c814708921d92006c00701c2023c104889701ca232c35c86370682231c36b870110260c1400688d31186031407f815f239e233421d88c1228614bc071812481ff039446580c50682231c36b8355097a0ef476188c5119e03fc46640c59186001c45b80c5112e054c37286e301ca232c0fc88c922ae23040b28fb9117a0b7c45d813f1072469c8e7808f03b223340cc802f0ca60af446740c585c20b8c45d80c5117907e607288cb22860d0436888c1118e0acc27988bd119e0b8cb1d889682a7057c04488bd05c6225c46184cf119254640ff413f90221a9c19e859881cb039409f81f9011222f417188971df622da072c0070be204fc98288bd05c6225c07288b6827f054c09f948b040904fe0a988c30d7607e4045808f027e086431c88c1228622da09fc1f91186148c1048517118204fc463421983f2522c0af808b011e086422681fb118108660fc808b011e0d041bc88c70ca61b5c93141f982a6230c464948b032f133c0af40e19f7222f2047c08f032e2c52047c00700da2b040708a9711a201e458284c115ed01e622383790da21b340fd854b00f2023a0b4d6e502d100de1a08132805700ac01b4185830a04c2031c6af00c506be36e902a835b18f47f540dd890203720d3c265071905e62918f3480f30c148d38ae729162c6c14386cd239e2c7c2b988d102f22c2c28c81a7162a54644de807915ed069e8d3819791a2134c57b4179868215346288ef326de2c540c88af723e20edc1dd8f7a82bf057c0d688be82bf001c3688007020a080c00341058d9a04141bc411d89aa002201ac44f006904462be866b0221046608c811c82a3193c77f8e3d045d050e00381431f7230d20a1c30501c20544644800d19222a9c00591a7028505460a1800d29163242039c4d700b9002e00580728287050c623400ba9d232247c98c8d0c6630d464781790492054417189f322ae315c0058811107259940af400bad0e002a0bcc98329d232240a8c007186a323c124863700a252340a88c8f00ba4dd41aa815fa39e311a0a8c6370d721a842ba915b08f63232039cc8f186a092431b86b9122e2d0c02880730f82455c63e89f30ff603ae36b82e328f901ce039800d192101ce62b8c8f0c72092402e8bc1060a322c0398c47291632241ab80eb022501ce62b8c8f0c72014402e8c8b178207441cf8351089a59942378839107620443e98775103e3b8420381f103ea238c64480730366015c646864d04a2) (q (ReplayFast.packedGroup 6 0x16a01fcbb90c5e1904327805b023600c60ba917711cd00a6141827b22aa455c2998743083606ac1fe401d800e471c36886cd0046006400e80310bf200a40368023003a001c36680310bf20674237803f008e471c368801900520acc628819b0e9e4ddc358827904d6099c0998e608063001c8e386d1003200740cd86cd0046178c0048031008609dc885807501e61d3a018c0070d9a178c00491c70da20064159801d18a2066c011827901aa00c403a874f08de02948aa87430106138203ad4fd0b92036a01fc007238e1b4400c801d0d9a008c2fc819d08de00a401f80a3012e250c032813d00db457c0e7806981da0a0a032c0070da20acc8e3802301623fc201fc007238e1b4400c80230d9a17e401481e5033600b413c81cf00ca4ddc3a7815e805b001c8e38045064e0a0a014c0070da21b3413b84d4803b001c8e386d100320acc3668023032200fc01481e50bf20074034806500da09dc0d4859f26ee00b2036c0070da20acc01181910052007401f80690d9a17e48e381e50402019600391c70da20064159802304fa47c4969888500ca3cb2034c023000e1b342fc91c70da200648af8007238e1b34b72859d04ba00b6022801101dd007600391c7007e1b4400c82b30046007411d806d00e500760238023000e1b3401485f9238e079401f86d10566064400e96e522be16a410e80a703a5007601180070d9a00a42fc91c703ca00fc36882b3032201d49bb83970d6209dc00e802d00d2096c0e94075808e01d407d825b0236413c1d1905080eb09f496981d3014e0eba039c0732ce901b600386d105660384267804680cb00b412d4029807e001c36882b30322471c36680230bc6002403282a100ea010c9698031056e01b404584510052029c0ef81d280eb064413b81a9221601b403a808b899e25aa03ac1b308a200a40538189099e09244b282551d0500a60148e8c80db133c0704065800e1b342f180b8807f0034036815e80530ec48314023800e07f413082af0be600640148023001a022c05c40298be6152c1bc868500c9008e045800704c217cc00481fd055e00a401182430322031401f80c90d1a01d4133904d016a00c43a740c9800e07f412180290322031401f82af04c2179c0f2808b0be6002401180c904ce02d406740c9800e07f415782610bce0794011824300520644062803f019217cc00c808b00122f9c09880cf016a09e409d806d035a0384267805a819f0abc00c80ed00be0e8c1d5828300623aac74d81e91d21032600381fd048600a40c880c5007e0abc13085e703ca008c06481d2807f001c0fe82af04c217cc00c808b0012179c0148023048602549698069007e413400e8be702620e5c0dc40c5800e09842f9808b001201b406240c98116001c13085f3001207f415782430d1a01d404f821d04ce02d2062c0070052098404585f3001222ac26788a4817301b400440ab8156226446c817d11c902ae7b08d47138900a60118007028a00a400386cd0c7a1ba4055800703fa0abc12185f30d16006474f92d901620c0a014c0ab0046001c0fe82af0486544c0ea8029209a16fc13085f3001202e4036800c817301b402d84cf11bd00a600380290d9901ae0358ade80531bf40fe8279000e340406b82af23e208fca8980ab004617cc01980b500d200245eb931101923e643bd8625005206c2055c6fd004607f40038145015609e480180a7013e09842f980b51c5902ae003802303fa0abc121904d050616fc3e6406b80ba2c2458784f31625008e00381fd055e090c13e827701fe041412581a9016a043c052809b02c21ba40ea80230172071406280c90011008e087824b01fe001c0fe82af0032546404d80a50486314413e802300d620a40d5877b0e6a08d2035c0ff0046001c0fe827d021e092c37e82af0032546404d80a502c21ba40ea8159271a474c053824318a209dc05a81a9020a04d42f681c90b5a04449ec8ff7016201ac0558303055a011c07280171a06334cb5981e302ce00ac06791e70e660b9c174837b1205043e00381fd049609dc05a81a9020a1d3c0dd405b80b6262a082c1fd04ee041400340ff83fa001c07f8277020b0cec8d3926b289903fe0fe8277000e0abc1258019016a03fc236846504c20e049b7853481ff07f413b8007055e092c00c80b503521d3c08e86cc81c3043c49340b5800e1cec8d4839680eb1a1c63840538a9608a2018c27905f5005e00b81530061005e00b8143000e014c03a8105122501d60298165008d014e00b8143000e469c36891cf123e246c00682af056623c44858bb901ba341cb1d891c806300c448f8911002e050c00391a7008e022c48c8341122a145c1de891d024e01d2018c0170286014c31c803080a7014c023801702860d0448a90531222145c3ec8709016a243c25e85010576244a05ac017028607ec03ac4bd1225014e4888007002e050c8e7891b291624641a09053029600c6487914311ad005e0038031113a1484070891f002e057448e863100a6054c3f2881b01fe011c8e7948b1236246400681e111c606cc2ab88f080a700c40298006802f00c4003801700a73ee45dc4017800e1b340038017123217c4092401781c2247c00386b90c6e04942f5891b001a005c0299053006a092403a40539222038448f844f09760d5c489840900a5005e0038125001a) (ReplayFast.packedGroup 6 0x11401f804907ea00448e386cd0bd60794a45839f00da1f048b280790106343407086370132156c25d867f2c5620e441d88110fe61dd400181f703660a0c02681a68007212403980028107020c04384931cae212404c8002810f3a1c42480991e35020e7638965114a249c4b0863701d501e60c8804500f23dbc827903f0926259c0e888f880f306440228d0d01c218dc2ad867f107220443f980791cba124c75540798ab60fd442480731f1a105400140738aaa2184249848d1066348c4c0406d800e10143664049800e1b4415980290322471c0118049008a22ac4c7967511fe24b403c82e301122392024c0070da20acc01481910022471c366801d0bd60794011827d04f200cc02380131e5a01ca023c6eb0a56008c12d80471f460c0c37880a70132107c792822c808f4f140538099083d00fe00386d1056600a40c891c70d9a00742f581e529165824320803f00b6011413e8f2c807f193c32080070da20accb04862f0052064400891c70d9a00742f581e52916008c023827d04ee20a40748045007e0144763816f232605d40ae907d0fb210fc38483c90cf623ac2548fe8808f064405581d2807f193c00386d1056600a40c880110d9a00742f5948b004601140288ec7007e4134054845f1052060407b403f8c9e001c36882b302de190431786cd0bd6008c0ba813102ba41f40c083e3087e03da018c1d30ab6422485081eb1d6100a600386cd003a17ac0364011800e471c366801d0bd6079436883b7002209f413c91f1009200a401986072c324c4406c91570e86104c10981b1049d00a600386d1002209e400e948b1a01004600e80070d9a0f041db96e50692471c2f581e529161b441598023002203d40148031008a028c04b806d007e011c041808f010e46847bb854f0b621bbc3298baf02262cda043c023011e001c36882b3238e182c97c827b0c8609dc0838b948107001c8e386d105661b3400e85eb002200a4b7280f50062011404b804700da028c1db81e52916020c30592f904f6190c13b81bf020e10145c84083800e1b3400e85eb0052522c036826704f5011e01181551a423fc201fc03f008d01b68ab841300c9011e6e384c71bd500fe01f8aff1b7a37146018ccf1abe0744124844f214100fe01f84c71bcd00fe2638b0f1822337406f81d104923f22018c029000e471c00880f5003a1b341e083b70bd60794a4586d105660034018803f1312264c4b98901125e074406e8995082625542278fcf093e42d201fc031001a00a40088349000e1b3400e85eb0da20acc8e380471a4600fc40c881112e223ec49487791072092406e901b00da25dc4a781b3010e2382023c6370d72003400386cd003a17ac36882b3238e262c48189310492011c69f89572116147c0d9848f209a005a023c0070d9a00742f586d1056645548ab87430c822d140288e7f133500fe018800d00520d2400386d10566471c6918811107200fc47988ff0af223dc8ab88d4807f00c41a48d23101e206c3c786c30c6e00340898653008e1bc2018c00d0052004400386cd0692471c00e85eb2916008c4bc8907132e267436388ed22ae1f7c089930d0ca6203c378878f1036011a014c007238e004407a86cd003a0edcb7285eb03ca522c36882b300460644022800d0062020c0148979120e00fc4ce4083932625cc480803f83a23ed424f9044805300a40d980070d9a5b948e3801101ea1b441598191008a003400e83490bd618dc2cc880f10321e3c40d877900da00fc4b388f91e26249a036c97511f63c4c4944031800e1b4401481b30d9a5b948e3801101ea0acc0c88045003a0d24a4580230476343408686370b32203c408878f103620e431b800d000e1b3400e85eb0da20acc8e380310ab619fc33c82490ca624c447986f10d8a011e17281288063003400391c70da20acc018403f801a001c8e386d1056612ec018d67511fe01e436281288053001c36696e5238e004407a86d105660644022800d003a0edc2f581e50052074c083810c8053001c36696e5238e004407a86d105660644022904d002e00341a4801d0bd60794a458023050609ac0968051013204ec01888b3115e023444f4011803a001c36683b701da004414140138322023c11d81d28023001c00e948b0d9a0edc076936f005217ac0098010803718ec0894013800e1b449b780ed238e004cb0c812f03460cb2009c0ef271a05c40d54011800e1b44366801d076e03b4a45827b00a206cc159936f00520644b728349238e17ac0f280230262006c0d5801122ca15c420c803f0162004c05a808e80270644028801300da011cb5a89b701062c3a009c6d70db61b640098c7f190231847208148816b061c05a80c90172031450540c9978a325c3cf89f6818b02e44f28ec114c902e672084d31eb204546cd40b594b6050c6eb8c1719c639042a040b19bfe134c0a182df140901b60c880471a1a01b404189e3140e297c4fa808b84923b12041ce4109a63d646cc811518c901b66f38a570f3e3042023c05122ed00fe0c8800d002e2ee482980310b2a203c3c79177120e24d4b2a899c8063264c456879f1201006e00386d10d9a00741db80ed291609ec02881b305664dbc0148191238e2f5cb7283490bd6008c0778045262200347639053007e1bac206803100360cb2018cbb903663bdc08d83370062)))) (q (q (ReplayFast.packedGroup 6 0x1b6416f8cd6805f000c0128ad9004a134c00640258026000c00386cd003a17aca4591c7004a00bc01a817f12aa1ae4028803c806b00bc01280130006001c8e386cd003a17aca4580350d761474269803d8492008c3ef895711ee255406e848f12b2005c68b81b3049900d60128003129a00940018007238e2fa40128003000e1b3400e85eb006a07446ab40358022001c8e386cd003a17ac0f28035078a02541df809d20923c54822835f208500d60178249004a001c8e386cd003a17ac0f280310146029474c80972142013c08580591e4e11243a0403180623a048f881091ed900be00386d105660094001892509a632d2012c02509a6009400386cd005e00d400991c7003a17ac0f2948b0da20acc5e58cc30ae610cc32986550de21bbc6638537008e00f40bd803f13fd00f6227851f007a1572023c191007f0af4181403d889e201440488110e12451480d81b303d209140e983c5209100d600386cd003a17ac36882b309a63312017c44f0a3e09242bc817f06b1009628f86390026004400386cd003a17aca4586d10566471c01281b3005e264c49889030d7209242bc848f1072005c4088d1700523c0a017c0070da20acc8e3802f10761e4c01a8901125e0374b2a89951a2e005a01ac007238e1b44159802f1072204431c86b90876249c124803d002e1b6416f8034807b345c4b480dd11f100be22786390af20664017865312661bc40a08302804b001c36685eb29161b441598025089e18e44c989310492422c014c35712cd0096227800729161b4415991c7004a15cc8a2880f103220443c7881b0ef220e42bc901b005e23cc122893303a21b1427f81f30b82005c02b8375042a3dda012c901125e09240144013800e1b340128405002500a6897901b0ef2210a009c007238e1b4400e948b002606ac077827d0366000c01185b100221b342f5808f175e2cdc4768bab0ae642e40e886c5101e206440d87790b8207cc1ba8057043e0f22012c023174a001c36882b314fe009400386cd0da20acc00e948b0bd6008c00981b314fe471c0d580ef04fa096c0f28029174209345994029982226246f381d11f0603f47e440138026000c003801d2916008c36882b304b600448e386cd0bd60794014803d008e00ec01f840526d1011e202808e807f134c775403d80062ddc02e80290026001c00e948b00461b44159825b0022471c36685eb03ca29fc01d849306ae30444c48de703a23e0c74c91f102063f2201dceab213607ac8414029800e1b44159802300521b32009c00700461b3436882b3002600a60718029011e396c0a74029880a5332012c24916a9004e00386d1056600948e386cd003a17ac1df801300ca07940198bd71f3203c46388653018e4dbc001948b035e47c404e8095078a008c2d8825b002204040148acf080a260a014c051001a3b1c41e9369120e265c089899c804b001c36882b3013a007436683bf012a0f1400180110bd6522c8e38023209a00f41c2803b004a03d4014403b804a001c36882b30046038c366803b0046012201ed04d02c20564141852d219900a602885b104b606440808ec7002e3b9c03686d903261f642478d3f102a24bc492843b124d009600e80070d9a0efc03440038022001c00e948b238e000c8f880ef04d648f4003948b0d9a17ac8e380f50da203bc1358b7909061ad49c682b320660a5c257802508be0f22012c64102d2188c0e34003803a001c36886cd000602541df8169013e00a4327822b1dfa068413b803d008e2254b0c8024805300fc0068007003a522c36880031d8e008c159809f00a2015c0148ef702de046c02681b3007a011c0fb93550e621dcc0c69053105d013600386d1056600fc006802302360074a458ef70d9a000c76391c700520efc009904d009a01b60ba898e809b056c366403f800e008c36882b30006027c3668029003a0efc0088095078a064401f80471dfa040401d803f000e1b4400180950566008c12280471dfa012604084c1029d011e00386d1003a1b340b480950bd6522c15991c704ee00f444a80470f82193c11583f30416182a023c02303964d540d2819528763fd47f8403f800e1b3436891c70052000c00e83bf0022004c04a83c50566064401180ed17ae5864141803d013e00940de803b0202053c72d824909a62d5201dc08f080a29fa009c03b06562f240194003800e1b4415980290322000c006804504f209f4b5a80110d9a00742f5948b238e00cc02380131e4600fc53f4047ac12011a01fc0070da20acc011808f0d9a471c019827904fa091400984048063055c7da401382a21fc405b8b790416187c6384003800e1b441598029032200448e386cd003a17ac0f280230006004c0228051009a001c36882b30046046c8b2948b1d8e091436685eb238e09244978931113e23cc2b986c503a200c43c8881d11c653ec27f8375002e0f2420a8f77126500c631b881105ea451474a80168027000c12280070da20acc0148191238e1b3400e85eb03ca008c13e8f2d0236193c042822e8007001c36882b30052064400891c70d9a00742f581e5004600fc024800304fa09e40198047002600c404d822f0809000e00386d1056600a40c88011238e1b3400e85eb03ca008c0228003009b08ec483899d12d607447b684932085000e003801d00a21b4415980290322) (q (ReplayFast.packedGroup 6 0x39640f781ed1efd001600381fd00061b3401386b3055e09ac07790d10406522c1cf8267006e09e4021801105660d042a880230d92025c016800d002e1f7c5dc81d3005600140128115130a25fc4a8898112562584383843a804b3d7472a81ed1ebd00160028137004900ae44f889b1166022c4574025831639e40f48e76800b560c4308715000a1fbc24984e6800307f400380030d9a009c35982af04d603bc868820304ce09e40218341003a0004b188c25079100760fe800700060acc15780231fa23fc2000c007000607f4366802704d2099c35982af04d603bc868802f041e080c1cf803704f20044159855100461b2401583b700621804000801d004900c600381fd0d9a009c13382af04f2010c15980231fe100be1338269044e047c10b402b83fa001c00186cd004e1acc157826b01de4344101839f04f200441598023005e00c4731816b076a0ca407180ad00560184069803a80632dd446e84c116e500be0068e6314ed009e00381fd05660abc00183410aa2008c3648011005e125ca8c854b088e0de417286530506031c8f8832b0f4e43448b584b71e6602cc97881fb08e238ec2e487852316009c02086e9291619c41cf83bb0c5615b425280a300fa00c4006803914ed00c60188033039a053c01a8b4f007305ac0818328806b09245d78b7d0ae605e2019c03b0066079c757806f1d6100ce0818fab1fba3be47e287251fb100c62d880e302de139401d87ef26d21c5405d806106522492017c1fd000e0abc0198282804b003453c84c114f5007602f810708620cc41c180810f8e1fbc272801381264bf2008c00703fa0abc00181e50752473c1bc8018801f03d400681dd15ba3de4547400b84ce008c37986f105ae1c5c7a28184800700bc003801d2916000c01180250232004c8e386cd0bd61b44159805d001e338c66e892d157232dc66f8c53087615cc089880f0ca61954260878f1036338466684ff0c865a2c005820b0c4d003e012805d00a200bc00180070d9a00742f5948b0046003c0a18011011e2c3c56f8b1106ae0232008c6d900ba1aec0288119091e00e41248df0801f009402e86bb00a200bc003801d2916000c01181190022471c36685eb03ca1b441598031032200d400789891bd6379c6868a570492074417184871c3e43ca007c0070d9a1b44159801d291617ac0088003004a008c08c805d006200d40178013007a1e443d9881d1072003c4c58df101222964171909c801f001c36686d105660074a4585eb0022000c01280230232017401a86bb00a200bc8e381e503a21b1438794fb0ca61bc4172828d05161a9400783571ae61c14514400f8322012482182490cfe091c007403583222c3c56f8b112d6a26d41ab843b05c6388c40a81da8063099c01280130006001c00e948b238e1b4401f8031001a011c0354031807e009402e802f000e0074a4580030046046400986cd0bd600d401e881d006209246b98df11bae1c3c2798653057a37d201ec05d00a2008c408813f06ae35cc6b780dd228a35c40d98d16806b099c01780250026001c366801d0bd6522c8e386d1004626246f58de701ba011c6f44031805e001c00e948b0006008c012811900261b342f58839006237ac6f3867b01ba194c15e8de880631dcc01780250006001c366801d0bd6008c018898f1ae637c46eb81d10ae611d40fa810902f100c641c8773005e001c00e948b0006008c01281190026471c36685eb0da20acc33d86530de20af4172805b006235bc06e8d70806300c40e88dd509e637ba018c10b03e900be003801d2916000c01180250232004c36685eb0da20acc8e38a911826305c6088bcd17d60924028805d06ae10ec0468811291a002c41c82e30cf627843298655057a3052012c007238e008c012802f17fa00bc012802312d600bc01280070d9a00742f580231b5e008c0038025005e0074a458da90d8a008c012808f03a2001c36882b3005e00d4018803c806b05fc66440318046009435c802f0006001c8e386cd003a17ac0f286d1056601446648d5b0c7600d4635804d00620f1404a904907fe3c52026c025005e008c2638d930006356c0098011000e471c366801d0bd6079436882b3014602740c880a5012e31441e48f771b36501c6d98f0106520f6c25786f8807b15cc0178023004a000c0088007238e1b3400e85eb03ca1b441598cc91ab605fc01e93408093064411d9042805f008c01280070da20acc01784d3126900be01280030046276c0478011000e471c366801d0bd60794a45802f02fe1f7c9b4899d120e265c0e885731c56186c2ad830b2162029c84d402f804a008c00391c7005e134c483402f804a000c011808f0022001c8e386cd003a17ac0f2948b005e134c3ef9369133a4c340e886c5007b203c821881b013a02941b694fa805f008c0128007003a522c2698996804b009400684d3004a001c36882b3238e00f40178a8a807b00340bf8ab4805f009401e80070da20acc0178ab4807b001c00e948b15e100be017844f0006004c01280510046001c00e948b019a003436685eb0da2471c35c8af30ae600d45508267007a030417189b3007e2bb41638af5008f190c92f8d17041640cc13e81c7271a0534022403f800e1b4415991c70d9a314401991a0807b099c36b86d515da2bd468b9033038601ec0958442806b) (ReplayFast.packedGroup 5 0x1147318177014628c44fe8a2b062a142431b87b3001220442f5807e803b027404f81a9077e040200dc1fd000209dc00386cd055e522c2cf84550031003e00d8249001e27f200dca31001f0ed407e816a801b000c0fe8001000e1b34002801f04ee0acc15780230de61bc422386530406522c2f588eb00260f242b0809f0202003400782491462299452089e506ae006a007ca01098227fa006ca610492281a002c01f03fa000413b827d000e000c366801105660d042a88023011e00340618005008a028404a96e5013e06a41df80670ade1d6c2b68101073e522c2f586e90a26152c0ca81cb00421ad489d8077001e018c7bb816d004a26cc4d8801d06ae26da012cf0d0c263c2c09c805506be08cc038876d1e1d003e0fe800700061b3400f8005001a000413e8045014215b43ad827700421ad403b80c3068244ec2b78095013e152c0d496e5032a019ca4581cb2516008c06682070a6e144c15982af2de2003c0ee821105ca1b5c01282bf136626ec30689b08043000c0fe80070d9a007c002800d000209f402280a10ade025404f856d0a960d040d496e5032a019ca4581cb25161d6c01180cd0a6e144c37485eb018606cc15982af0ae200846388f771e5e003c0ee82110dae00942c98e8b101e0b8c8d689bb0f9226c2012c4c115e1008630f8670803f07f40008277000e000c36682b3055e03d407780bf088e0de400f80210d6a49a4394859f04610016001800d014a025c00081fd013a09dc13e81b3000e1b341578341004600142a5837903f6014c6c5916b0ca60dd409185c91cc611545708a8915c6033436285bc800b000c052800103fa027400386cd04ee0d04101948b0bd623ac00283c8803b26dc4d589ad011a26e2002c1950009004e2b7809d01790016025833b0572450c0e54001800e000c0fe86cd05660abc01180270d6609e41358267008603bc01b90d10406522c00083c5012a5b941df809f005e007404e82a7070a001408b801701c600ac7b58f0b033e124c46f4005811e00340808a79039a29dc1ab8f0b2129000600381fd00061b3401386b3055e09ac07790d1040611a4001800703fa1b34013826b04ce00dc15782790086004415980230002028c01682a70132003400b8bb9027600aa000c0030002001404b875a800b001c0fe80030d9a009c35982af04d603bc8688203291609e4021826700220acc011800506920edc0198107004a004c00b897912ea257c494897309220232009c0250126004c07e8f408067001c0fe86cd004e0abc13580ef000209e40068031812e0112002c1fd000e000c366802704d609e40008267006e02bc00240259eae))) (q (ReplayFast.packedGroup 4 0x1c0fe86cd001e522c3ef801f000206cc15982af0a96111c1bc84b71e020b943298375077615b40518097052e3ddc0b780e3002a235436285bd11cd00564ce80bb1261003e00680070d9a008c00d85f8801b007c0fe800104ee001c00186cd055e473c00c80752659002e0038003068207f40008277041a006c366827d003e003400480110aa2008c2fc839f002e002c010827b001e025404e83bf00ce00742b7856d0a961bb40ca81cb251612947868613027200947d085bb01cd003e00f81fd000209f4007801f03fa000413e800700061b3402280970046006c2fc834104ee08340068005056609ec1e48e6311d6152c8688c3f22d611c400a814f039a032c01a8b4e8043027c0518044802f008c003800303fa1b3400d85f90682000413b820d04fa007c006800900220acc157855102620c0c22388eb002e0e7c1e48095013a00740b68024801307f40008277000e1b3400485a9002f0cecb11400f9e724bf2004c00503fa00040d9800700060acc15783410046002443888a5113e226c45988a911461aec12486d7003618e424788ad002e13cc1ab81c1116245dc45785ab02dd002600f81fd000209dc13e8003068208340068009012a00c2006c0a1043d002600682e5003607f4000827d000e1b34002801f03660acc011800f003a) (q (ReplayFast.packedGroup 3 0x413b827d06820014a8c853104f6065400981d7014a39f2002c00703fa000c366800f29160034002801f000209dc0d9801105660abc1a080230012002c3ef80150032005c00d85732172203c40d801d11e624a449281d10d8a09ec49385c106ae127c7e5401da172204c35c82e304922d7a00dc92f0492265a00cc023001a002c001800703fa003ca4587df0012001400081b305660abc1a08017003242e4497897f1202294417186d7225e1dcc763882e8033001400081b3000e07f415982af004620643bc81f103a2241c47982e32919005e3ef89931262260407c895705c61b5c0149174802b008c006800b0006) (ReplayFast.packedGroup 1 0x1c001834103fa000413b800d001e522c002914327523f440d588290a960342002c00703fa000c007948b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41448 : (runProg 6 (evenMask 217) (s41448,get4 s41448 0) p41448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h44 h52 h64 h72 h76 h84 h90 h94 h106 h108 h123 h127 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7293,(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),Z4982,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1945,Z5474,Z1945,Z1945⟩,⟨Z2719,Z5858,Z2719,Z2719⟩⟩,⟨⟨(R u72 Z287 72),Z4413,Z7506,(R u72 Z287 72)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5067 u22 22) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5561,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2905,Z6780,Z2905,Z2905⟩⟩,⟨⟨(R u44 Z553 44),(R Z4807 u76 76),(R (R Z7766 u28 28) u52 52),(R u44 Z553 44)⟩,⟨(R u127 Z1592 127),(R Z5160 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2332,Z5659,Z2332,Z2332⟩,⟨Z3326,Z6912,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u8 8),(R Z4878 u76 76),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1779,(R (R Z5268 u22 22) u106 106),Z1779,Z1779⟩,⟨(R u121 Z2542 121),Z5745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z7084,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7326,(R u65 Z32 65)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨Z1973,Z5500,Z1973,Z1973⟩,⟨Z2761,Z6307,Z2761,Z2761⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4739 u76 76),Z7583,(R u72 (R u71 Z367 71) 72)⟩,⟨Z1379,(R (R Z5105 u84 84) u106 106),Z1379,Z1379⟩,⟨Z2200,Z5587,Z2200,Z2200⟩,⟨(R u57 Z2942 57),Z6813,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z624,(R Z4824 u76 76),(R Z7815 u52 52),Z624⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5185 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u62 Z2364 62),Z5677,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R Z4898 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R Z5293 u22 22),Z1819,Z1819⟩,⟨Z2593,(R Z5769 u106 106),Z2593,Z2593⟩,⟨Z3595,(R Z7161 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7413 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5018 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2031,(R Z5522 u106 106),Z2031,Z2031⟩,⟨(R u126 Z2806 126),Z6715,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4757 u76 76) u84 84),(R Z7625 u52 52),(R u65 Z430 65)⟩,⟨Z1461,(R Z5124 u84 84),Z1461,Z1461⟩,⟨(R u44 Z2246 44),(R Z5610 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z3022 57),Z6856,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R Z4842 u76 76),Z663,Z663⟩,⟨(R u65 Z1701 65),(R Z5226 u22 22),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2424 u63 63),Z5696,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3430,(R Z7020 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z899 90),(R Z4922 u22 22),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1856,Z5424,Z1856,Z1856⟩,⟨(R Z2637 u52 52),Z5799,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,Z7201,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,Z7461,(R Z163 u8 8)⟩,⟨(R u57 Z1253 57),Z5044,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2070,(R Z5543 u106 106),Z2070,Z2070⟩,⟨Z2848,Z6742,Z2848,Z2848⟩⟩,⟨⟨Z512,(R (R Z4775 u22 22) u76 76),Z7705,Z512⟩,⟨(R u62 Z1510 62),(R Z5142 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u44 Z2262 44),Z5634,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 Z3191 62),Z6888,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4860 u76 76) u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1741,(R (R Z5248 u22 22) u106 106),Z1741,Z1741⟩,⟨Z2484,Z5722,Z2484,Z2484⟩,⟨Z3489,(R Z7058 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z4959,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1897,Z5449,Z1897,Z1897⟩,⟨Z2693,Z5832,Z2693,Z2693⟩,⟨Z3694,(R Z7251 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3761,Z7298,(R u1 Z7 1)⟩,⟨Z1056,Z4986,Z1056,Z1056⟩,⟨Z1952,Z5478,Z1952,Z1952⟩,⟨Z2740,Z5869,Z2740,Z2740⟩⟩,⟨⟨(R Z298 u69 69),(R Z4475 u106 106),Z7517,(R Z298 u69 69)⟩,⟨Z1358,(R Z5091 u84 84),Z1358,Z1358⟩,⟨(R Z2131 u106 106),Z5566,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2914,Z6786,Z2914,Z2914⟩⟩,⟨⟨(R u44 Z561 44),(R Z4811 u76 76),(R Z7774 u52 52),(R u44 Z561 44)⟩,⟨Z1614,(R Z5165 u84 84),Z1614,Z1614⟩,⟨(R Z2342 u125 125),(R Z5664 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3335,(R Z6922 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u72 Z798 72),(R Z4883 u76 76),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1790,(R (R Z5272 u22 22) u106 106),Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R Z5753 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z7112,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7356 u28 28),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),Z5005,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),Z5506,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z6407,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4743 u76 76),(R (R Z7595 u28 28) u52 52),(R u72 Z386 72)⟩,⟨(R Z1391 u123 123),(R Z5110 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2226,Z5591,Z2226,Z2226⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R Z4829 u76 76),(R Z7825 u52 52),Z635⟩,⟨Z1659,(R Z5210 u22 22),Z1659,Z1659⟩,⟨(R u126 Z2377 126),Z5682,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3384,Z6965,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R Z4906 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5299 u22 22),Z1825,Z1825⟩,⟨Z2602,(R Z5776 u106 106),Z2602,Z2602⟩,⟨Z3609,Z7173,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,Z7418,(R u65 Z70 65)⟩,⟨Z1200,Z5024,Z1200,Z1200⟩,⟨Z2038,Z5526,Z2038,Z2038⟩,⟨(R u126 Z2813 126),Z6720,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z441,(R (R Z4761 u76 76) u84 84),Z7661,Z441⟩,⟨Z1471,(R Z5129 u84 84),Z1471,Z1471⟩,⟨(R u44 Z2250 44),(R Z5614 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨Z679,(R Z4846 u76 76),Z679,Z679⟩,⟨Z1712,(R Z5232 u22 22),Z1712,Z1712⟩,⟨(R u127 Z2430 127),Z5702,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3446,Z7026,Z3446,Z3446⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4927 u22 22) u106 106),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1866 u108 108),Z5431,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2645,Z5805,Z2645,Z2645⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3876,Z7468,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5051,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u72 Z2074 72),(R Z5547 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨Z518,(R (R Z4779 u22 22) u76 76),(R Z7716 u52 52),Z518⟩,⟨Z1555,(R Z5146 u84 84),Z1555,Z1555⟩,⟨Z2295,Z5640,Z2295,Z2295⟩,⟨(R u126 Z3207 126),Z6892,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4864 u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u106 106),(R Z5252 u22 22),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5729,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3501,Z7063,Z3501,Z3501⟩⟩,⟨⟨Z971,Z4967,Z971,Z971⟩,⟨Z1914,(R Z5454 u106 106),Z1914,Z1914⟩,⟨Z2698,Z5839,Z2698,Z2698⟩,⟨Z3708,Z7259,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7302,(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z4992 u106 106),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1962,Z5488,Z1962,Z1962⟩,⟨Z2746,Z6007,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z316 7),Z4491,Z7539,(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),(R Z5095 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2149 44),Z5570,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2926 u128 128),Z6798,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z605,(R (R Z4816 u76 76) u106 106),(R Z7785 u52 52),Z605⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5173 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),(R Z5668 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z6927,Z3352,Z3352⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4887 u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1799,(R Z5278 u22 22),Z1799,Z1799⟩,⟨(R Z2581 u52 52),(R Z5757 u106 106),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3574,Z7139,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7381 u52 52),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5009,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5512,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2774 62),(R Z6443 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4747 u76 76),Z7607,(R u1 Z398 1)⟩,⟨Z1427,(R Z5115 u84 84),Z1427,Z1427⟩,⟨(R (R Z2236 u108 108) u123 123),Z5595,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u121 Z2962 121),Z6834,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4833 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5214 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z5687,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z6986,Z3390,Z3390⟩⟩,⟨⟨Z859,(R Z4910 u84 84),Z859,Z859⟩,⟨(R u44 Z1833 44),(R Z5305 u22 22),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2610 u122 122),(R Z5781 u106 106),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3614,(R Z7186 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,Z7437,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1207 u8 8),Z5030,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2047,Z5530,Z2047,Z2047⟩,⟨Z2821,(R Z6729 u52 52),Z2821,Z2821⟩⟩,⟨⟨Z462,(R (R Z4765 u76 76) u84 84),Z7673,Z462⟩,⟨Z1487,(R Z5133 u84 84),Z1487,Z1487⟩,⟨(R u44 Z2254 44),Z5621,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z6869,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z685,(R Z4851 u76 76),Z685,Z685⟩,⟨Z1723,(R (R Z5237 u22 22) u106 106),Z1723,Z1723⟩,⟨Z2454,(R Z5709 u106 106),Z2454,Z2454⟩,⟨Z3452,Z7040,Z3452,Z3452⟩⟩,⟨⟨Z926,(R Z4933 u22 22),Z926,Z926⟩,⟨(R Z1870 u108 108),Z5440,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2652,Z5812,Z2652,Z2652⟩,⟨Z3671,Z7232,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7476,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5059 u22 22) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6762 u52 52),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4799 u76 76),Z7722,(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1564,(R (R Z5151 u84 84) u106 106),Z1564,Z1564⟩,⟨Z2316,Z5648,Z2316,Z2316⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6896,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4869 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),(R Z5256 u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2507,Z5734,Z2507,Z2507⟩,⟨Z3508,(R Z7072 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z4971,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1922 u69 69),Z5462,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2706,Z5844,Z2706,Z2706⟩,⟨Z3733,(R Z7270 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,Z7309,(R u65 Z21 65)⟩,⟨Z1103,Z4996,Z1103,Z1103⟩,⟨Z1968,Z5492,Z1968,Z1968⟩,⟨Z2752,Z6179,Z2752,Z2752⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R Z4734 u22 22) u76 76),(R Z7578 u28 28),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1372,(R Z5100 u84 84),Z1372,Z1372⟩,⟨(R u44 Z2193 44),Z5579,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u57 Z2938 57),Z6807,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,(R Z4820 u76 76),Z7803,Z615⟩,⟨Z1637,(R Z5178 u84 84),Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z5673,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3359,(R Z6936 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z825 1),(R Z4892 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u67 67),(R Z5285 u22 22),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2586 u52 52),(R Z5762 u106 106),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3589,(R Z7150 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7398,(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5014 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5516,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2786 62),(R (R Z6561 u28 28) u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4753 u76 76) u84 84),Z7618,(R u65 Z422 65)⟩,⟨Z1450,(R Z5120 u84 84),Z1450,Z1450⟩,⟨(R Z2241 u123 123),Z5602,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6848,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,(R Z4838 u76 76),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5220 u22 22),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,Z5691,Z2402,Z2402⟩,⟨Z3422,Z7003,Z3422,Z3422⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4916 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1848,Z5418,Z1848,Z1848⟩,⟨Z2630,Z5793,Z2630,Z2630⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z155,Z3861,(R Z7447 u28 28),Z155⟩,⟨(R u72 Z1228 72),Z5037,(R u72 Z1228 72),(R u72 Z1228 72)⟩,⟨(R Z2055 u8 8),Z5536,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2829,Z6734,Z2829,Z2829⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4771 u22 22) u76 76),(R Z7680 u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5138 u84 84) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2258 44),Z5629,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6884,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4855 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1730,(R Z5242 u22 22),Z1730,Z1730⟩,⟨(R u44 Z2465 44),(R Z5713 u106 106),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3469,Z7053,Z3469,Z3469⟩⟩,⟨⟨Z942,Z4953,Z942,Z942⟩,⟨Z1877,Z5445,Z1877,Z1877⟩,⟨(R Z2661 u123 123),Z5821,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3684,Z7242,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4009 u76 76) u106 106),(R Z7488 u52 52),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1317 90),(R (R (R Z5063 u22 22) u84 84) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2100 57),Z5556,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6768,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4803 u76 76) u106 106),(R Z7748 u28 28),Z547⟩,⟨(R Z1579 u63 63),(R (R Z5155 u84 84) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2321,Z5655,Z2321,Z2321⟩,⟨Z3317,Z6906,Z3317,Z3317⟩⟩,⟨⟨Z770,(R Z4873 u76 76),Z770,Z770⟩,⟨Z1768,(R Z5262 u22 22),Z1768,Z1768⟩,⟨(R u57 Z2524 57),Z5739,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3515,Z7077,Z3515,Z3515⟩⟩,⟨⟨Z1023,Z4977,Z1023,Z1023⟩,⟨Z1928,(R Z5468 u106 106),Z1928,Z1928⟩,⟨(R Z2715 u84 84),Z5850,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3739,(R Z7281 u52 52),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7294,(R u1 Z4 1)⟩,⟨(R Z1047 u22 22),Z4983,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1948,Z5475,Z1948,Z1948⟩,⟨Z2729,Z5860,Z2729,Z2729⟩⟩,⟨⟨(R u72 Z288 72),Z4469,Z7514,(R u72 Z288 72)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5071 u22 22) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2907,Z6782,Z2907,Z2907⟩⟩,⟨⟨(R u44 Z555 44),(R Z4808 u76 76),(R (R Z7768 u28 28) u52 52),(R u44 Z555 44)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5161 u84 84),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2334,Z5660,Z2334,Z2334⟩,⟨Z3327,(R Z6915 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z780 u8 8),(R Z4879 u76 76),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1787,(R (R Z5269 u22 22) u106 106),Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z5747,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R Z7330 u52 52),(R u65 Z33 65)⟩,⟨Z1115,(R Z5002 u106 106),Z1115,Z1115⟩,⟨Z1974,Z5501,Z1974,Z1974⟩,⟨Z2764,Z6319,Z2764,Z2764⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4740 u76 76),(R Z7586 u52 52),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1381,(R Z5106 u84 84),Z1381,Z1381⟩,⟨Z2206,(R Z5588 u106 106),Z2206,Z2206⟩,⟨(R u57 Z2943 57),(R Z6816 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,(R Z4826 u76 76),(R Z7817 u52 52),Z625⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5188 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 Z2365 62),Z5678,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3378,(R Z6944 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4899 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1820 44),(R Z5294 u22 22),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2596,(R Z5770 u106 106),Z2596,Z2596⟩,⟨Z3596,Z7164,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,Z7415,(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5019 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,Z5523,Z2032,Z2032⟩,⟨(R u126 Z2807 126),Z6716,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4758 u76 76) u84 84) u106 106),Z7637,(R u65 Z431 65)⟩,⟨Z1464,(R Z5125 u84 84),Z1464,Z1464⟩,⟨(R u44 Z2247 44),(R Z5611 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 Z3032 57),Z6857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z675,(R Z4843 u76 76),Z675,Z675⟩,⟨(R u65 Z1703 65),(R Z5228 u22 22),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u63 63),Z5698,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3441,Z7022,Z3441,Z3441⟩⟩,⟨⟨(R u90 Z907 90),(R Z4923 u22 22),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1860,Z5426,Z1860,Z1860⟩,⟨Z2640,Z5800,Z2640,Z2640⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3873,Z7463,(R Z164 u8 8)⟩,⟨(R u57 Z1254 57),Z5045,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u72 Z2071 72),(R Z5544 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2849 u63 63),(R Z6746 u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z514,(R (R Z4776 u22 22) u76 76),Z7706,Z514⟩,⟨(R u62 Z1516 62),(R Z5143 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 Z2264 44),Z5635,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u62 Z3192 62),Z6889,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4861 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1750,(R Z5249 u22 22),Z1750,Z1750⟩,⟨Z2489,Z5723,Z2489,Z2489⟩,⟨Z3491,Z7060,Z3491,Z3491⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4960,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,Z5450,Z1902,Z1902⟩,⟨Z2694,Z5833,Z2694,Z2694⟩,⟨Z3696,(R Z7252 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7299,(R u1 Z12 1)⟩,⟨Z1058,Z4988,Z1058,Z1058⟩,⟨Z1953,Z5479,Z1953,Z1953⟩,⟨Z2741,Z5963,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z308 7),Z4481,(R Z7520 u52 52),(R u7 Z308 7)⟩,⟨(R Z1362 u28 28),(R (R Z5092 u84 84) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2138 44),Z5567,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2916,Z6787,Z2916,Z2916⟩⟩,⟨⟨(R u44 Z564 44),(R Z4813 u76 76),Z7776,(R u44 Z564 44)⟩,⟨Z1620,(R Z5169 u84 84),Z1620,Z1620⟩,⟨(R Z2344 u125 125),(R Z5665 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,Z6924,Z3339,Z3339⟩⟩,⟨⟨(R u72 Z799 72),(R Z4884 u76 76),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1791,(R (R Z5273 u22 22) u106 106),Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z5754 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z7122,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7364,(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5006,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z5509,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z6419,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,(R Z4744 u76 76),Z7599,Z387⟩,⟨(R Z1393 u123 123),(R Z5111 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2228,Z5592,Z2228,Z2228⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4830 u76 76),(R Z7835 u52 52),Z644⟩,⟨(R u1 Z1663 1),(R Z5211 u22 22),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2382 126),Z5683,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R Z6969 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),(R Z4907 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1827 44),(R Z5300 u22 22),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2605,(R Z5777 u106 106),Z2605,Z2605⟩,⟨Z3610,Z7177,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R Z7421 u52 52),(R u65 Z71 65)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5026,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2041,Z5527,Z2041,Z2041⟩,⟨(R u126 Z2815 126),Z6723,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z453,(R (R Z4762 u76 76) u84 84),(R Z7665 u52 52),Z453⟩,⟨Z1472,(R Z5130 u84 84),Z1472,Z1472⟩,⟨(R u44 Z2251 44),(R Z5615 u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6863,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z680,(R Z4847 u76 76),Z680,Z680⟩,⟨Z1713,(R Z5233 u22 22),Z1713,Z1713⟩,⟨(R u127 Z2433 127),Z5703,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3447,(R Z7029 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z913 u84 84),(R Z4928 u22 22),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1867,(R Z5433 u106 106),Z1867,Z1867⟩,⟨Z2646,Z5808,Z2646,Z2646⟩,⟨Z3651,Z7219,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,Z7469,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5052,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u72 Z2075 72),(R Z5548 u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u127 Z2853 127),Z6753,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z519,(R (R Z4780 u22 22) u76 76),Z7718,Z519⟩,⟨Z1556,(R (R Z5148 u84 84) u106 106),Z1556,Z1556⟩,⟨Z2308,Z5641,Z2308,Z2308⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6893,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4865 u76 76) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),(R Z5253 u22 22),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u128 128),Z5730,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,Z7068,Z3503,Z3503⟩⟩,⟨⟨Z973,Z4968,Z973,Z973⟩,⟨(R (R Z1919 u69 69) u103 103),Z5457,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2700,Z5840,Z2700,Z2700⟩,⟨Z3712,(R Z7263 u52 52),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7305 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z4993,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1963,Z5489,Z1963,Z1963⟩,⟨Z2748,Z6029,Z2748,Z2748⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4637,Z7552,(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1366 u28 28),(R Z5096 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2151 44),Z5574,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2928 u128 128),Z6799,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z606,(R Z4817 u76 76),(R Z7789 u52 52),Z606⟩,⟨(R Z1630 u64 64),(R Z5174 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2348,(R Z5669 u106 106),Z2348,Z2348⟩,⟨Z3353,Z6932,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4889 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5281 u22 22),Z1805,Z1805⟩,⟨(R Z2582 u52 52),(R Z5758 u106 106),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3575,(R Z7143 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7383,(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5513,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),Z6503,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4748 u76 76),Z7612,(R u65 Z415 65)⟩,⟨(R u90 Z1433 90),(R Z5116 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2238 u108 108) u123 123),Z5596,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u121 Z2963 121),(R Z6837 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4834 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1675 1),(R Z5215 u22 22),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2394 126),Z5688,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3412,(R Z6990 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R Z4911 u84 84) u106 106),Z864,Z864⟩,⟨(R u44 Z1836 44),(R Z5307 u22 22),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2611 u122 122),(R Z5783 u106 106),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,Z7187,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7438,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u72 Z1222 72),Z5033,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R Z2052 u8 8),(R Z5532 u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2825,Z6731,Z2825,Z2825⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4766 u76 76) u84 84),Z7675,(R Z464 u26 26)⟩,⟨Z1490,(R Z5134 u84 84),Z1490,Z1490⟩,⟨(R u44 Z2255 44),Z5622,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6871,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z687,(R Z4852 u76 76),Z687,Z687⟩,⟨Z1724,(R Z5238 u22 22),Z1724,Z1724⟩,⟨(R u44 Z2459 44),(R Z5710 u106 106),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3455,Z7042,Z3455,Z3455⟩⟩,⟨⟨Z935,(R Z4934 u22 22),Z935,Z935⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2655,Z5814,Z2655,Z2655⟩,⟨Z3672,(R Z7238 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,(R (R Z3977 u76 76) u84 84),(R Z7477 u52 52),Z247⟩,⟨(R u121 Z1279 121),(R (R Z5060 u22 22) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5553,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6764,Z2878,Z2878⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4800 u76 76),(R Z7735 u28 28),(R (R Z543 u67 67) u76 76)⟩,⟨Z1574,(R (R Z5152 u84 84) u106 106),Z1574,Z1574⟩,⟨Z2318,Z5650,Z2318,Z2318⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6898,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4870 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u106 106),(R (R Z5258 u22 22) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2509 57),Z5735,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z7074,Z3509,Z3509⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z4972,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5464 u106 106),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2709,Z5845,Z2709,Z2709⟩,⟨Z3735,(R Z7276 u52 52),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,Z7312,(R u65 Z22 65)⟩,⟨Z1108,Z4997,Z1108,Z1108⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨Z2755,Z6191,Z2755,Z2755⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4736 u76 76),Z7580,(R u72 (R u71 Z364 71) 72)⟩,⟨Z1373,(R Z5102 u84 84),Z1373,Z1373⟩,⟨(R u44 Z2194 44),Z5581,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z2939 57),Z6810,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z618,(R Z4821 u76 76),(R Z7806 u52 52),Z618⟩,⟨Z1638,(R Z5180 u84 84),Z1638,Z1638⟩,⟨(R u62 Z2358 62),Z5674,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,Z6938,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),(R Z4894 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5289 u22 22),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2587,(R Z5765 u106 106),Z2587,Z2587⟩,⟨Z3591,Z7152,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,Z7400,(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5015 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),Z6653,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4754 u76 76) u84 84),Z7620,(R u65 Z424 65)⟩,⟨Z1453,(R Z5121 u84 84),Z1453,Z1453⟩,⟨(R u44 Z2243 44),Z5605,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6849,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R (R Z4839 u76 76) u106 106),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5222 u22 22),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2403,Z5693,Z2403,Z2403⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨(R Z887 u22 22),(R Z4917 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1850,(R Z5421 u106 106),Z1850,Z1850⟩,⟨Z2632,Z5794,Z2632,Z2632⟩,⟨Z3620,Z7193,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z156,Z3862,(R (R Z7451 u28 28) u52 52),Z156⟩,⟨(R (R Z1230 u84 84) u87 87),Z5039,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2067,Z5539,Z2067,Z2067⟩,⟨Z2831,Z6735,Z2831,Z2831⟩⟩,⟨⟨Z493,(R (R Z4772 u22 22) u76 76),(R Z7691 u28 28),Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5139 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2259 44),Z5630,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u62 Z3181 62),Z6885,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4856 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1731,(R Z5244 u22 22),Z1731,Z1731⟩,⟨(R u44 Z2472 44),(R Z5714 u106 106),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3470,Z7054,Z3470,Z3470⟩⟩,⟨⟨Z943,Z4954,Z943,Z943⟩,⟨Z1879,Z5446,Z1879,Z1879⟩,⟨(R Z2663 u123 123),Z5826,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3689,Z7243,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z4011 u76 76) u106 106),Z7494,(R (R Z271 u8 8) u22 22)⟩,⟨(R u90 Z1322 90),(R (R Z5064 u22 22) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2102 57),Z5557,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6771,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z548,(R Z4804 u76 76),(R (R Z7752 u28 28) u52 52),Z548⟩,⟨Z1580,(R Z5157 u84 84),Z1580,Z1580⟩,⟨Z2323,Z5656,Z2323,Z2323⟩,⟨Z3318,(R Z6907 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z771,(R Z4874 u76 76),Z771,Z771⟩,⟨Z1771,(R Z5264 u22 22),Z1771,Z1771⟩,⟨(R u121 Z2535 121),Z5740,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,Z7079,Z3517,Z3517⟩⟩,⟨⟨Z1038,Z4979,Z1038,Z1038⟩,⟨Z1931,(R Z5469 u106 106),Z1931,Z1931⟩,⟨(R Z2716 u84 84),Z5854,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3750,Z7282,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7296,(R u1 Z5 1)⟩,⟨Z1049,Z4984,Z1049,Z1049⟩,⟨Z1949,Z5476,Z1949,Z1949⟩,⟨Z2735,Z5864,Z2735,Z2735⟩⟩,⟨⟨(R u72 Z289 72),Z4471,Z7515,(R u72 Z289 72)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5088 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z5563,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,(R Z6783 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z557,(R Z4809 u76 76),Z7769,Z557⟩,⟨Z1606,(R Z5162 u84 84),Z1606,Z1606⟩,⟨Z2336,Z5661,Z2336,Z2336⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩,⟨⟨(R Z782 u8 8),(R Z4880 u76 76),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1788,(R (R Z5270 u22 22) u106 106),Z1788,Z1788⟩,⟨(R u121 Z2547 121),Z5748,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z7101,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3801,Z7337,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1121,Z5003,Z1121,Z1121⟩,⟨Z1975,Z5503,Z1975,Z1975⟩,⟨(R Z2766 u125 125),Z6325,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4741 u76 76) u106 106),Z7587,(R u72 (R u71 Z369 71) 72)⟩,⟨(R Z1389 u123 123),(R Z5107 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2207,Z5589,Z2207,Z2207⟩,⟨(R u57 Z2944 57),Z6821,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z631,(R Z4827 u76 76),Z7818,Z631⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5190 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 Z2367 62),Z5680,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3380,Z6953,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),(R Z4901 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5295 u22 22),Z1822,Z1822⟩,⟨Z2598,(R Z5771 u106 106),Z2598,Z2598⟩,⟨Z3606,(R Z7165 u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,Z7416,(R u65 Z68 65)⟩,⟨Z1182,Z5021,Z1182,Z1182⟩,⟨Z2035,Z5524,Z2035,Z2035⟩,⟨(R u126 Z2809 126),Z6717,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,(R (R Z4759 u76 76) u84 84),(R Z7646 u28 28),Z436⟩,⟨Z1469,(R Z5127 u84 84),Z1469,Z1469⟩,⟨(R u44 Z2248 44),(R Z5612 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 Z3033 57),Z6858,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z676,(R Z4844 u76 76),Z676,Z676⟩,⟨(R u65 Z1704 65),(R Z5230 u22 22),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u63 63),Z5699,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3443,Z7024,Z3443,Z3443⟩⟩,⟨⟨(R u90 Z908 90),(R Z4924 u22 22),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1863,Z5428,Z1863,Z1863⟩,⟨Z2642,Z5802,Z2642,Z2642⟩,⟨Z3645,Z7204,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3874,Z7465,(R Z166 u8 8)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5048,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u72 Z2072 72),(R Z5545 u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2850 u63 63),Z6749,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z515,(R (R Z4777 u22 22) u76 76),Z7707,Z515⟩,⟨Z1553,(R Z5144 u84 84),Z1553,Z1553⟩,⟨(R u44 Z2267 44),Z5636,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u62 Z3193 62),Z6890,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4862 u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,(R Z5250 u22 22),Z1751,Z1751⟩,⟨Z2495,Z5725,Z2495,Z2495⟩,⟨Z3498,Z7061,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z4963,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1903,Z5451,Z1903,Z1903⟩,⟨Z2695,Z5835,Z2695,Z2695⟩,⟨Z3699,(R (R Z7255 u28 28) u52 52),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7300,(R u1 Z13 1)⟩,⟨Z1067,Z4989,Z1067,Z1067⟩,⟨Z1955,Z5485,Z1955,Z1955⟩,⟨Z2743,Z5985,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z314 7),Z4483,(R (R Z7529 u28 28) u52 52),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R Z5093 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2140 44),Z5568,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2923,Z6788,Z2923,Z2923⟩⟩,⟨⟨Z599,(R Z4814 u76 76),(R Z7780 u52 52),Z599⟩,⟨(R Z1627 u28 28),(R Z5170 u84 84),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2345 u125 125),(R Z5666 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩,⟨⟨Z800,(R Z4885 u76 76),Z800,Z800⟩,⟨Z1793,(R (R Z5274 u22 22) u106 106),Z1793,Z1793⟩,⟨Z2556,(R Z5755 u106 106),Z2556,Z2556⟩,⟨Z3550,Z7123,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R Z7375 u52 52),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5007,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5510,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z6425,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4745 u76 76),Z7605,(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),(R Z5112 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2230,Z5593,Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z6832,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4831 u76 76),(R Z7848 u52 52),(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5212 u22 22) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2384 126),Z5684,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R Z4908 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 Z1829 44),(R Z5301 u22 22),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2607 u122 122),(R Z5779 u106 106),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3611,Z7179,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3840,Z7428,Z87⟩,⟨(R (R Z1205 u8 8) u22 22),Z5027,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2042,Z5528,Z2042,Z2042⟩,⟨(R u126 Z2816 126),Z6725,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z458,(R (R Z4763 u76 76) u84 84),Z7667,Z458⟩,⟨Z1484,(R Z5131 u84 84),Z1484,Z1484⟩,⟨(R u44 Z2252 44),Z5618,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6864,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z682,(R (R Z4849 u76 76) u106 106),Z682,Z682⟩,⟨Z1718,(R Z5235 u22 22),Z1718,Z1718⟩,⟨(R u127 Z2439 127),Z5705,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3449,(R Z7036 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z917,(R Z4930 u22 22),Z917,Z917⟩,⟨(R Z1868 u108 108),Z5436,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2649,Z5809,Z2649,Z2649⟩,⟨Z3663,Z7221,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R Z7472 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z5054,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u72 Z2076 72),(R Z5549 u106 106),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2856 127),(R Z6754 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z535,(R (R Z4781 u22 22) u76 76),Z7720,Z535⟩,⟨Z1558,(R (R Z5149 u84 84) u106 106),Z1558,Z1558⟩,⟨Z2310,Z5644,Z2310,Z2310⟩,⟨(R u127 Z3257 127),Z6894,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4866 u76 76) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1761,(R Z5254 u22 22),Z1761,Z1761⟩,⟨(R (R Z2505 u108 108) u128 128),Z5732,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3505,Z7069,Z3505,Z3505⟩⟩,⟨⟨Z976,(R Z4969 u106 106),Z976,Z976⟩,⟨(R (R Z1920 u69 69) u103 103),Z5458,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2703,Z5841,Z2703,Z2703⟩,⟨Z3713,Z7266,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7306,(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),Z4994,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1965,Z5490,Z1965,Z1965⟩,⟨Z2749,Z6031,Z2749,Z2749⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z4639,Z7570,(R u72 (R u71 Z361 71) 72)⟩,⟨Z1369,(R Z5097 u84 84),Z1369,Z1369⟩,⟨Z2161,Z5575,Z2161,Z2161⟩,⟨(R Z2929 u128 128),Z6800,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z609,(R Z4818 u76 76),Z7798,Z609⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5175 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5670 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,Z6933,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5282 u22 22),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2584 u52 52),(R Z5759 u106 106),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3577,Z7146,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7386 u52 52),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5012 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5514,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2780 62),Z6513,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4749 u76 76),Z7613,(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5117 u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z5598 u106 106),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z6842 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z652,(R Z4835 u76 76),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5218 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u106 106),Z5689,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z868,(R Z4914 u84 84),Z868,Z868⟩,⟨Z1845,(R Z5308 u22 22),Z1845,Z1845⟩,⟨(R Z2612 u122 122),(R Z5784 u106 106),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3616,Z7189,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,Z7439,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1223,Z5034,Z1223,Z1223⟩,⟨(R Z2053 u8 8),Z5534,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2826,Z6732,Z2826,Z2826⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4769 u22 22) u76 76),(R Z7676 u52 52),(R u90 Z472 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5135 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2256 44),Z5623,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6873,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z691,(R Z4853 u76 76),Z691,Z691⟩,⟨Z1726,(R Z5240 u22 22),Z1726,Z1726⟩,⟨(R u44 Z2461 44),(R Z5711 u106 106),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3456,(R Z7043 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z938,(R Z4935 u22 22),Z938,Z938⟩,⟨Z1873,Z5443,Z1873,Z1873⟩,⟨Z2658,Z5818,Z2658,Z2658⟩,⟨Z3675,Z7240,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R Z3993 u76 76),Z7478,(R (R Z268 u8 8) u22 22)⟩,⟨(R u121 Z1280 121),(R (R Z5061 u22 22) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5554,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,Z6765,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4801 u76 76),(R Z7742 u28 28),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R Z1577 u63 63),(R (R Z5153 u84 84) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2319,(R Z5653 u106 106),Z2319,Z2319⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6899 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4871 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5259 u22 22),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z5736,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3510,Z7075,Z3510,Z3510⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z4973,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨Z2713,Z5847,Z2713,Z2713⟩,⟨Z3737,Z7278,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,Z7314,(R u65 Z23 65)⟩,⟨Z1109,Z4998,Z1109,Z1109⟩,⟨Z1971,Z5496,Z1971,Z1971⟩,⟨Z2757,Z6209,Z2757,Z2757⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R Z4737 u76 76),Z7581,(R u72 (R u71 Z365 71) 72)⟩,⟨Z1375,(R Z5103 u84 84),Z1375,Z1375⟩,⟨(R u44 Z2196 44),Z5582,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z2940 57),Z6811,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R Z4822 u76 76),Z7809,Z620⟩,⟨Z1640,(R Z5181 u84 84),Z1640,Z1640⟩,⟨(R u62 Z2360 62),Z5675,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z830 1),(R Z4895 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5290 u22 22),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2589,(R Z5766 u106 106),Z2589,Z2589⟩,⟨Z3593,(R Z7156 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,Z7405,(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5016 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1998,Z5519,Z1998,Z1998⟩,⟨(R u126 Z2800 126),Z6655,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4755 u76 76) u84 84),(R Z7621 u52 52),(R u65 Z427 65)⟩,⟨Z1455,(R Z5122 u84 84),Z1455,Z1455⟩,⟨(R u44 Z2244 44),Z5606,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u57 Z3020 57),Z6850,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z660,(R Z4840 u76 76),Z660,Z660⟩,⟨(R u65 Z1698 65),(R Z5223 u22 22),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2412,Z5694,Z2412,Z2412⟩,⟨Z3427,(R Z7014 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z895 90),(R Z4918 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1851,Z5422,Z1851,Z1851⟩,⟨(R Z2634 u52 52),Z5796,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,Z7196,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,Z3864,Z7455,Z161⟩,⟨(R u57 Z1248 57),Z5040,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z5540,Z2068,Z2068⟩,⟨Z2832,Z6737,Z2832,Z2832⟩⟩,⟨⟨Z499,(R (R Z4773 u22 22) u76 76),(R (R Z7695 u28 28) u52 52),Z499⟩,⟨(R Z1499 u125 125),(R Z5140 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2260 44),Z5632,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 Z3182 62),Z6886,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4857 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1732,(R Z5245 u22 22),Z1732,Z1732⟩,⟨(R Z2478 u64 64),(R Z5715 u106 106),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3471,Z7055,Z3471,Z3471⟩⟩,⟨⟨Z958,Z4955,Z958,Z958⟩,⟨Z1893,Z5447,Z1893,Z1893⟩,⟨(R Z2664 u123 123),Z5829,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3690,Z7245,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4131 u84 84),Z7495,(R u72 Z285 72)⟩,⟨(R u90 Z1328 90),(R (R Z5065 u22 22) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2105,Z5559,Z2105,Z2105⟩,⟨(R Z2902 u64 64),Z6773,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4805 u76 76),(R Z7754 u28 28),(R u44 Z550 44)⟩,⟨(R u127 Z1583 127),(R Z5158 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2325,Z5657,Z2325,Z2325⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩,⟨⟨Z774,(R Z4876 u76 76),Z774,Z774⟩,⟨Z1773,(R Z5265 u22 22),Z1773,Z1773⟩,⟨(R u121 Z2538 121),Z5741,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3519,(R Z7080 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z1041,Z4980,Z1041,Z1041⟩,⟨Z1934,(R Z5470 u106 106),Z1934,Z1934⟩,⟨(R Z2717 u84 84),Z5855,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3752,(R Z7285 u52 52),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7297 u28 28),(R u1 Z6 1)⟩,⟨Z1054,Z4985,Z1054,Z1054⟩,⟨Z1950,Z5477,Z1950,Z1950⟩,⟨Z2738,Z5866,Z2738,Z2738⟩⟩,⟨⟨Z293,(R Z4473 u106 106),Z7516,Z293⟩,⟨Z1341,(R Z5090 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z6785,Z2911,Z2911⟩⟩,⟨⟨(R u44 Z559 44),(R Z4810 u76 76),Z7770,(R u44 Z559 44)⟩,⟨Z1608,(R Z5163 u84 84),Z1608,Z1608⟩,⟨Z2339,(R Z5663 u106 106),Z2339,Z2339⟩,⟨Z3333,Z6919,Z3333,Z3333⟩⟩,⟨⟨(R Z783 u8 8),(R Z4881 u76 76),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1789,(R (R Z5271 u22 22) u106 106),Z1789,Z1789⟩,⟨(R u121 Z2548 121),Z5750,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7105 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7347,Z35⟩,⟨(R Z1123 u94 94),Z5004,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,Z5504,Z1976,Z1976⟩,⟨(R Z2767 u125 125),Z6327,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4742 u76 76),(R Z7591 u28 28),(R u72 (R u71 Z370 71) 72)⟩,⟨(R Z1390 u123 123),(R Z5108 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2209,Z5590,Z2209,Z2209⟩,⟨(R u57 Z2945 57),Z6823,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R (R Z4828 u76 76) u106 106),(R Z7821 u52 52),Z632⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5208 u22 22),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 Z2368 62),Z5681,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,Z6960,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4904 u22 22) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1823 44),(R Z5296 u22 22),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2599,(R Z5772 u106 106),Z2599,Z2599⟩,⟨Z3608,(R Z7172 u52 52),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,Z7417,(R u65 Z69 65)⟩,⟨Z1191,Z5022,Z1191,Z1191⟩,⟨Z2036,Z5525,Z2036,Z2036⟩,⟨(R u126 Z2812 126),Z6718,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,(R (R Z4760 u76 76) u84 84),Z7654,Z440⟩,⟨Z1470,(R (R Z5128 u84 84) u106 106),Z1470,Z1470⟩,⟨(R u44 Z2249 44),(R Z5613 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z3034 57),(R Z6861 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z678,(R Z4845 u76 76),Z678,Z678⟩,⟨Z1706,(R Z5231 u22 22),Z1706,Z1706⟩,⟨Z2428,Z5700,Z2428,Z2428⟩,⟨Z3445,(R Z7025 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z909,(R Z4925 u22 22),Z909,Z909⟩,⟨(R Z1865 u108 108),Z5429,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2643,Z5804,Z2643,Z2643⟩,⟨Z3647,Z7209,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3875,(R Z7466 u52 52),(R u72 Z180 72)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5049,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2073,(R Z5546 u106 106),Z2073,Z2073⟩,⟨(R Z2851 u63 63),Z6750,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z517,(R (R Z4778 u22 22) u76 76),Z7712,Z517⟩,⟨Z1554,(R Z5145 u84 84),Z1554,Z1554⟩,⟨(R u44 Z2268 44),Z5638,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6891 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4863 u76 76) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,(R Z5251 u22 22),Z1754,Z1754⟩,⟨(R (R Z2501 u108 108) u128 128),Z5726,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3500,Z7062,Z3500,Z3500⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z4964,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1905,Z5452,Z1905,Z1905⟩,⟨Z2697,Z5838,Z2697,Z2697⟩,⟨Z3707,(R Z7256 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7301,(R u1 Z14 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z4991,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1957,Z5486,Z1957,Z1957⟩,⟨Z2744,Z6005,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),Z4489,Z7533,(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R Z5094 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2147 44),Z5569,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2925 u128 128),(R Z6791 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z602,(R Z4815 u76 76),Z7782,Z602⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5172 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),(R Z5667 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩,⟨⟨(R u72 Z804 72),(R Z4886 u76 76),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1794,(R (R Z5275 u22 22) u106 106),Z1794,Z1794⟩,⟨Z2560,(R Z5756 u106 106),Z2560,Z2560⟩,⟨Z3572,(R Z7126 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7377,(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),Z5008,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5511 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,Z6427,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),(R Z4746 u76 76),Z7606,(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),(R Z5113 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2233,Z5594,Z2233,Z2233⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4832 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u1 Z1668 1),(R Z5213 u22 22),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2388 126),Z5685,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6983,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),(R Z4909 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5304 u22 22),Z1831,Z1831⟩,⟨(R Z2608 u122 122),(R Z5780 u106 106),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3613,Z7182,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,Z7436,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1206 u8 8) u22 22),Z5029,(R (R Z1206 u8 8) u22 22),(R (R Z1206 u8 8) u22 22)⟩,⟨Z2044,Z5529,Z2044,Z2044⟩,⟨(R u126 Z2818 126),Z6726,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4764 u76 76) u84 84),(R Z7671 u52 52),(R Z461 u26 26)⟩,⟨Z1485,(R Z5132 u84 84),Z1485,Z1485⟩,⟨(R u44 Z2253 44),Z5619,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z6867 u52 52),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z683,(R Z4850 u76 76),Z683,Z683⟩,⟨Z1720,(R Z5236 u22 22),Z1720,Z1720⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5708 u106 106),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z4932 u22 22),Z922,Z922⟩,⟨(R Z1869 u108 108),Z5438,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2651,Z5811,Z2651,Z2651⟩,⟨Z3670,Z7222,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,Z7474,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5058 u22 22) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u103 103),Z5551,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u127 Z2862 127),Z6758,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4782 u22 22) u76 76),(R Z7721 u52 52),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1559,(R (R Z5150 u84 84) u106 106),Z1559,Z1559⟩,⟨Z2313,Z5645,Z2313,Z2313⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6895,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4868 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),(R Z5255 u22 22),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2506 u108 108) u128 128),Z5733,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3506,Z7071,Z3506,Z3506⟩⟩,⟨⟨Z982,Z4970,Z982,Z982⟩,⟨(R (R Z1921 u69 69) u103 103),Z5461,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2704,Z5843,Z2704,Z2704⟩,⟨Z3729,Z7267,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7307,(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z4995,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1966,Z5491,Z1966,Z1966⟩,⟨Z2751,Z6103,Z2751,Z2751⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z4733 u76 76) u84 84),Z7572,(R u72 (R u71 Z362 71) 72)⟩,⟨Z1370,(R Z5099 u84 84),Z1370,Z1370⟩,⟨Z2189,Z5578,Z2189,Z2189⟩,⟨(R Z2930 u128 128),(R Z6804 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z611,(R Z4819 u76 76),(R Z7801 u52 52),Z611⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5176 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z5672,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,Z6935,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),(R Z4891 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5283 u22 22),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2585,(R Z5761 u106 106),Z2585,Z2585⟩,⟨Z3579,Z7147,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7390 u52 52),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z5013 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5515,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2783 62),Z6515,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z7616 u52 52),(R u65 Z421 65)⟩,⟨Z1447,(R Z5119 u84 84),Z1447,Z1447⟩,⟨(R (R Z2240 u108 108) u123 123),Z5601,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6846 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,(R Z4836 u76 76),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5219 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z5690,Z2401,Z2401⟩,⟨Z3415,(R (R Z6999 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z880,(R Z4915 u84 84),Z880,Z880⟩,⟨Z1847,(R Z5310 u22 22),Z1847,Z1847⟩,⟨Z2613,(R Z5786 u106 106),Z2613,Z2613⟩,⟨Z3617,Z7191,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7442 u52 52),Z141⟩,⟨(R u72 Z1224 72),Z5036,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨(R Z2054 u8 8),Z5535,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2828,Z6733,Z2828,Z2828⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4770 u22 22) u76 76),Z7677,(R u90 Z483 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5136 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 Z2257 44),Z5625,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6876 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z696,(R Z4854 u76 76),Z696,Z696⟩,⟨Z1729,(R Z5241 u22 22),Z1729,Z1729⟩,⟨Z2463,(R Z5712 u106 106),Z2463,Z2463⟩,⟨Z3458,(R Z7051 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z940,Z4952,Z940,Z940⟩,⟨Z1874,(R Z5444 u106 106),Z1874,Z1874⟩,⟨(R Z2660 u123 123),Z5820,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3677,Z7241,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z3995 u76 76),(R Z7481 u52 52),(R Z269 u8 8)⟩,⟨(R u90 Z1316 90),(R (R Z5062 u22 22) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2095 57),Z5555,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4802 u76 76),(R (R Z7746 u28 28) u52 52),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1578 u63 63),(R (R Z5154 u84 84) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2320,Z5654,Z2320,Z2320⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6900,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z758,(R Z4872 u76 76),Z758,Z758⟩,⟨Z1766,(R Z5261 u22 22),Z1766,Z1766⟩,⟨(R u57 Z2518 57),Z5738,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,Z7076,Z3512,Z3512⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z4976,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1925,(R Z5467 u106 106),Z1925,Z1925⟩,⟨(R Z2714 u84 84),Z5848,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3738,Z7280,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,Z7324,(R u65 Z31 65)⟩,⟨Z1112,Z4999,Z1112,Z1112⟩,⟨Z1972,Z5497,Z1972,Z1972⟩,⟨Z2758,Z6299,Z2758,Z2758⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4738 u76 76),Z7582,(R u72 (R u71 Z366 71) 72)⟩,⟨Z1378,(R Z5104 u84 84),Z1378,Z1378⟩,⟨(R u44 Z2198 44),Z5584,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z2941 57),Z6812,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4823 u76 76),(R Z7810 u52 52),Z621⟩,⟨Z1649,(R Z5184 u84 84),Z1649,Z1649⟩,⟨(R u62 Z2362 62),Z5676,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z4896 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5292 u22 22),Z1818,Z1818⟩,⟨Z2590,(R Z5768 u106 106),Z2590,Z2590⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7412,(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5017 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨(R u126 Z2803 126),Z6713,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4756 u76 76) u84 84),Z7622,(R u65 Z428 65)⟩,⟨Z1459,(R Z5123 u84 84),Z1459,Z1459⟩,⟨(R u44 Z2245 44),(R Z5608 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z3021 57),(R Z6854 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z661,(R Z4841 u76 76),Z661,Z661⟩,⟨(R u65 Z1700 65),(R (R Z5225 u22 22) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,Z5695,Z2423,Z2423⟩,⟨Z3428,Z7016,Z3428,Z3428⟩⟩,⟨⟨Z897,(R Z4919 u84 84),Z897,Z897⟩,⟨Z1854,Z5423,Z1854,Z1854⟩,⟨(R Z2635 u52 52),Z5798,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,(R Z7200 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3866,(R Z7459 u52 52),(R Z162 u8 8)⟩,⟨(R u57 Z1251 57),Z5042,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u72 Z2069 72),(R Z5542 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2847 u63 63),(R Z6738 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z503,(R (R (R Z4774 u22 22) u76 76) u106 106),Z7699,Z503⟩,⟨(R u62 Z1504 62),(R Z5141 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2261 44),Z5633,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 Z3183 62),Z6887,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4859 u76 76) u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1734,(R Z5247 u22 22),Z1734,Z1734⟩,⟨Z2482,Z5719,Z2482,Z2482⟩,⟨Z3472,Z7057,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z4956 u106 106),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1894,Z5448,Z1894,Z1894⟩,⟨(R Z2665 u123 123),Z5830,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3691,(R Z7246 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),Z4361,(R Z7499 u52 52),(R u72 Z286 72)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5066 u22 22) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5560,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6779,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z551,(R Z4806 u76 76),(R (R Z7761 u28 28) u52 52),Z551⟩,⟨(R u127 Z1586 127),(R Z5159 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2330,Z5658,Z2330,Z2330⟩,⟨Z3321,Z6911,Z3321,Z3321⟩⟩,⟨⟨Z777,(R Z4877 u76 76),Z777,Z777⟩,⟨Z1777,(R Z5266 u22 22),Z1777,Z1777⟩,⟨(R u121 Z2541 121),Z5744,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,Z7082,Z3521,Z3521⟩⟩,⟨⟨(R Z1044 u22 22),(R Z4981 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1937,(R Z5471 u106 106),Z1937,Z1937⟩,⟨(R Z2718 u84 84),Z5857,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3754,(R Z7292 u52 52),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41448 ok41448)
