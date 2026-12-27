import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 8633977040986658373676) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 9150639022727563657306) (lf 15235326147) (lf 15235326147)) (lf 1008928926708908190)) (node (node (lf 1187977) (lf 1053936880133685292) (lf 1187977) (lf 1187977)) (node (lf 96768164659336) (lf 1026919677798563892) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333810761) (lf 134703462809670) (lf 57730333810761) (lf 57730333810761)) (lf 130857387475110)) (node (node (lf 14026940553) (lf 1080969473014235200) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 9150485886046581620800) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 7969786150348663422988) (lf 14966972615) (lf 14966972615)) (lf 16040943823)) (node (node (lf 1269787) (lf 136347495612427) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1080980466318344268) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 104464745218086) (lf 1777753) (lf 1777753)) (lf 15973728446))) (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1035922479141011500) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 9150639029324633423974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123709890896033)) (node (node (lf 9887797105876965343236) (lf 981883680853491723) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102815948431523) (lf 8634103146174271488052) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 6272586614173472079880) (lf 936859236700815496) (lf 936859236700815496)) (lf 61030076604459)) (node (node (lf 12013756563) (lf 1035937874786959432) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 109956934762568) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298487312) (lf 9932963860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507191877809)) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 12685107381) (lf 981901273039814740) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930389) (lf 111062083518506) (lf 136904298930389) (lf 136904298930389)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 837768492509249588) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 16442933274) (lf 1630279) (lf 1630279)) (lf 15772475619)) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309580) (lf 8265042167208377647162) (lf 26391299309580) (lf 26391299309580)) (node (lf 129207314768067) (lf 114358336749576) (lf 129207314768067) (lf 129207314768067)) (lf 1071985919098699946)) (node (node (lf 1745045) (lf 136347495530503) (lf 1745045) (lf 1745045)) (node (lf 3959840787) (lf 981894675970048072) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 7674611231267590848538) (lf 1728595) (lf 1728595)) (lf 2007219)) (node (node (lf 990895282450497676) (lf 1117018059967332363) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953575611) (lf 9150611997831264501844) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350219) (lf 111063828348996) (lf 122610379350219) (lf 122610379350219)) (lf 3227927))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 8633977045384704884788) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 16443228222) (lf 44535120453701) (lf 44535120453701)) (lf 1099008066820260004)) (node (node (lf 1140957193) (lf 1116994971229945914) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 8412697184591615311930) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 6125012663782550487052) (lf 5436465223) (lf 5436465223)) (lf 110620845065368920025317422)) (node (node (lf 10805764245) (lf 1080980468130512980) (lf 10805764245) (lf 10805764245)) (node (lf 1098981675319574692) (lf 8855446071655795523656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 46734747664404) (lf 7305676355290286866468) (lf 46734747664404) (lf 46734747664404)) (lf 8121139288)) (node (node (lf 14966595743) (lf 8043591158634331406380) (lf 14966595743) (lf 14966595743)) (node (lf 4362469408) (lf 1053967664244621398) (lf 4362469408) (lf 4362469408)) (node (lf 1810645) (lf 7674737355146901635140) (lf 1810645) (lf 1810645)) (lf 3211559)))) (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 94563771973676) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 8855464099248444571744) (lf 14161633475) (lf 14161633475)) (lf 53332689952801)) (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1116991671688151092) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1103503968455868496) (lf 114912455614661) (lf 114912455614661)) (lf 57731273498697)) (node (node (lf 7674638256168252833928) (lf 1116998270033264704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 981890277923536960) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 111060070252556) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462)) (node (node (lf 10404368998033136959498) (lf 1026940570868416602) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 32438948806682) (lf 131948912230476) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287348809) (lf 114360350015526) (lf 53332287348809) (lf 53332287348809)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 8486484153190006341676) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 16442785800) (lf 125907571876035) (lf 125907571876035)) (lf 1013431976714698912)) (node (node (lf 11610988677) (lf 1026919677798285323) (lf 11610988677) (lf 11610988677)) (node (lf 129205167022243) (lf 8855473082258443518004) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 6272640657369000624136) (lf 1663051) (lf 1663051)) (lf 58830449360938)) (node (node (lf 46732801122323) (lf 1117002667811340360) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686381) (lf 1035937872303718472) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 10067181590) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896)) (node (node (lf 14832328845) (lf 1053965467436007520) (lf 14832328845) (lf 14832328845)) (node (lf 12953559213) (lf 1053958868151484500) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930377) (lf 891806191687614506) (lf 136904298930377) (lf 136904298930377)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 9150422829054728552500) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 1103500666699710496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15772442787)) (node (node (lf 1433745) (lf 954865381221548043) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 8855337977568157040698) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173196812426) (lf 130851011411976) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16175177957)) (node (node (lf 12147925125) (lf 116557561380948) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 1053952271081717832) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 7453340374375221149722) (lf 5839151123) (lf 5839151123)) (lf 134155586912434)) (node (node (lf 2214846487) (lf 1080990361923141643) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 9150666041026793046100) (lf 12953575583) (lf 12953575583)) (node (lf 122610245001371) (lf 118760544075846) (lf 122610245001371) (lf 122610245001371)) (lf 3195163))) (node (node (node (lf 1122439) (lf 94567328743468) (lf 1122439) (lf 1122439)) (node (lf 1368227) (lf 1035926877187440692) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 16443375696) (lf 48933703852103) (lf 48933703852103)) (lf 1892455)) (node (node (lf 2214731785) (lf 900825483422728203) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8486511182484352008250) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8781343810401557757964) (lf 6375989323) (lf 6375989323)) (lf 132507192090855)) (node (node (lf 14563942551) (lf 119852807929867) (lf 14563942551) (lf 14563942551)) (node (lf 12819259559) (lf 8855464086054305038408) (lf 12819259559) (lf 12819259559)) (node (lf 119311307415701) (lf 765702103586127908) (lf 119311307415701) (lf 119311307415701)) (lf 2007277)) (node (node (lf 12819095703) (lf 9150395803058917769260) (lf 12819095703) (lf 12819095703)) (node (lf 106115624304816) (lf 1080990361923141718) (lf 106115624304816) (lf 106115624304816)) (node (lf 53332690001999) (lf 7969930296323065118788) (lf 53332690001999) (lf 53332690001999)) (lf 3195179)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 12953329809) (lf 1053936877918847020) (lf 12953329809) (lf 12953329809)) (node (lf 55530505150531) (lf 9150639026026098540640) (lf 55530505150531) (lf 55530505150531)) (lf 53332622835744)) (node (node (lf 614411) (lf 900818890849321012) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 8855419039062914973748) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614601) (lf 134705073422430) (lf 114912455614601) (lf 114912455614601)) (lf 66528037642341)) (node (node (lf 1812127763) (lf 954873077803057163) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 8412697187890150195264) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 7453340366678639755276) (lf 62127843418185) (lf 62127843418185)) (lf 62129856716849)) (node (node (lf 14698143899) (lf 1035947770391609434) (lf 14698143899) (lf 14698143899)) (node (lf 105015911211163) (lf 1117015860944044108) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 130853024677926) (lf 66526963769429) (lf 66526963769429)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 134699302060040) (lf 125907571875973) (lf 125907571875973)) (lf 6913040483)) (node (node (lf 385041) (lf 1053941277911760948) (lf 385041) (lf 385041)) (node (lf 8633913990596238000266) (lf 9150666023434607001652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829040083011) (lf 7305676339897124077576) (lf 58829040083011) (lf 58829040083011)) (lf 130307900137643)) (node (node (lf 10182981059645083369476) (lf 9328836684) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460881) (lf 954873077937373256) (lf 12953460881) (lf 12953460881)) (node (lf 132505178546321) (lf 6272631660065350516762) (lf 132505178546321) (lf 132505178546321)) (lf 974931)) (node (node (lf 12684894349) (lf 1117015860944044043) (lf 12684894349) (lf 12684894349)) (node (lf 1548461) (lf 9150566961834990714964) (lf 1548461) (lf 1548461)) (node (lf 1117015867454554312) (lf 972870984980430890) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 98965375057927) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 9150449850652492824628) (lf 12148121765) (lf 12148121765)) (node (lf 127007486189767) (lf 134701181108260) (lf 127007486189767) (lf 127007486189767)) (lf 57181383442500)) (node (node (lf 1695883) (lf 981886982677020730) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8486457139288823463994) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 882780300735184904) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 1237015) (lf 1008922871206674443) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 8412697192288196706376) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 6272631663363885400096) (lf 14698569923) (lf 14698569923)) (lf 2007221)) (node (node (lf 4228112411) (lf 1080992560946429963) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1080983764853276758) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 13556842570) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785))) (node (node (node (lf 1122313) (lf 981879282806915083) (lf 1122313) (lf 1122313)) (node (lf 1892519) (lf 954862082821095476) (lf 1892519) (lf 1892519)) (node (lf 48933166964745) (lf 16443621486) (lf 48933166964745) (lf 48933166964745)) (lf 57731273252903)) (node (node (lf 5436088337) (lf 1026926277217255488) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 9150639005135377612858) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 738667311682322444) (lf 7449862223) (lf 7449862223)) (lf 16175194343)) (node (node (lf 14563844233) (lf 123154631229526) (lf 14563844233) (lf 14563844233)) (node (lf 12752142502) (lf 9150620998433449492552) (lf 12752142502) (lf 12752142502)) (node (lf 9003002017000365523092) (lf 11006705700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1941693)) (node (node (lf 53330676293663) (lf 9150449846254446313516) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115489988768) (lf 1117024657037197398) (lf 106115489988768) (lf 106115489988768)) (node (lf 12913153249393488019486) (lf 1071964470836527172) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9150539918246993887276) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (lf 123710025179345)) (node (node (lf 1663115) (lf 954862086377865268) (lf 1663115) (lf 1663115)) (node (lf 58827831861283) (lf 8634085131775761973300) (lf 58827831861283) (lf 58827831861283)) (node (lf 119310502109321) (lf 81372987424776) (lf 119310502109321) (lf 119310502109321)) (lf 13282196222757368004680)) (node (node (lf 14161191059) (lf 981894679258415176) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 9150620994035402981440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750363153) (lf 909804097522712588) (lf 53331750363153) (lf 53331750363153)) (lf 62129789599792)) (node (node (lf 102815008776339) (lf 1117012562409111563) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844155546) (lf 1080990361923141708) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691900403601495457864) (lf 7969786166841337839658) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3293449))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 55528357404707) (lf 9150620983040286703660) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 1103496267310956556) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15504023779)) (node (node (lf 647179) (lf 1080962875944468532) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 900822185156345914) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 8781415865796572561416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071986469458690250)) (node (node (lf 12147925139) (lf 126450682920971) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 8486457146985404858440) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 93468823470106) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 679987)) (node (node (lf 846764701211852940) (lf 1053967664244621323) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1432179320012783646) (lf 8855446078252865290324) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 51683154083866) (lf 8781560002974881234992) (lf 51683154083866) (lf 51683154083866)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 8043681235024925491252) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 16443064362) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 130307497681093)) (node (node (lf 1695903) (lf 1035930178205564986) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 1026922976333447226) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336164282380) (lf 7969930263337716285448) (lf 42336164282380) (lf 42336164282380)) (lf 62129856897071)) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557179428) (lf 9150566955237920948296) (lf 3557179428) (lf 3557179428)) (node (lf 46734814781461) (lf 108862389141536) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 6375858207) (lf 1117024657037197323) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 1053965465221333078) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 14899019870) (lf 14832853205) (lf 14832853205)) (lf 3326241))) (node (node (node (lf 1188989884648439812) (lf 1026915279751708683) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879637129) (lf 8855392017465150701620) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 1103496271069052996) (lf 44535120437257) (lf 44535120437257)) (lf 131407143297191)) (node (node (lf 11879456909) (lf 1035933476740448320) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 8043681241621995257920) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 7453250294686092181516) (lf 16040730831) (lf 16040730831)) (lf 16175194287)) (node (node (lf 118757994446996) (lf 128652189450326) (lf 118757994446996) (lf 118757994446996)) (node (lf 104465551376534) (lf 116554004594764) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 7453250308979743342630) (lf 48934106488855) (lf 48934106488855)) (lf 1949918)) (node (node (lf 1297089473536073758) (lf 8043681230626878980140) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 5033746499) (lf 8486529214475047567450) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 936857581124190278) (lf 15101321423) (lf 15101321423)) (lf 3244351))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 8855337969871575646252) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 9150666044325327929434) (lf 13624729795) (lf 13624729795)) (lf 1843297)) (node (node (lf 13490069641) (lf 1080958476085461003) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 1035926877187522612) (lf 11141415048) (lf 11141415048)) (node (lf 48933703852041) (lf 1103512763877933126) (lf 48933703852041) (lf 48933703852041)) (lf 1071983720075411622)) (node (node (lf 11879587985) (lf 1116998268757737479) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1116998268757835840) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 792710507210866700) (lf 16040714439) (lf 16040714439)) (lf 16040943791)) (node (node (lf 50031738740763) (lf 136348770959446) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820293674) (lf 1117009263874179148) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287348821) (lf 107763280150566) (lf 53332287348821) (lf 53332287348821)) (lf 3162371))) (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 1080958476085805100) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 9150666050922397696102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709622460577)) (node (node (lf 81000834017446539126980612) (lf 981883684142137396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 8855464075059188760628) (lf 129204227498147) (lf 129204227498147)) (node (lf 972888033719779464) (lf 84671522357256) (lf 972888033719779464) (lf 972888033719779464)) (lf 60480320979018)) (node (node (lf 14161240211) (lf 1053952271081603083) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 981894675969966152) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 91269531746326) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507057660081)) (node (node (lf 10403094669) (lf 1035951066443415563) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 1008922871206690900) (lf 12685107373) (lf 12685107373)) (node (lf 15101272277) (lf 11409358890) (lf 15101272277) (lf 15101272277)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 8043618184630142189620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 134700510019610) (lf 56630687899719) (lf 56630687899719)) (lf 15504007363)) (node (node (lf 1187979) (lf 864793392096739386) (lf 1187979) (lf 1187979)) (node (lf 24741830492172) (lf 8412616119798322495546) (lf 24741830492172) (lf 24741830492172)) (node (lf 981897982089117834) (lf 118756383326216) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175177963)) (node (node (lf 12147925125) (lf 136348770959436) (lf 12147925125) (lf 12147925125)) (node (lf 11289668610479358230546) (lf 1008916274136924232) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5839167571) (lf 7453277323980437848090) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 990895282853150860) (lf 1117018061242564708) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953575583) (lf 8855473099850629562452) (lf 12953575583) (lf 12953575583)) (node (lf 121510733373595) (lf 118760409858116) (lf 121510733373595) (lf 121510733373595)) (lf 3277079))) (node (node (node (lf 188423) (lf 900814492802809900) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 8855337974269622157364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 16443277380) (lf 48933166964805) (lf 48933166964805)) (lf 1099004218327990436)) (node (node (lf 2214731789) (lf 1116994970222805003) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8486484160886587736122) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (lf 13503521126143666798638)) (node (node (lf 10134659209) (lf 1117009264881107028) (lf 10134659209) (lf 10134659209)) (node (lf 1098981675319574676) (lf 9150593976835685220424) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48384216432660) (lf 7674611236765148987428) (lf 48384216432660) (lf 48384216432660)) (lf 8121024600)) (node (node (lf 10671579287) (lf 8486313016404165951532) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 1080989262411497558) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826911) (lf 7969885260326791331908) (lf 1826911) (lf 1826911)) (lf 3260711)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 1319057) (lf 1008900880974053420) (lf 1319057) (lf 1319057)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (lf 53332287299617)) (node (node (lf 106507) (lf 864790088797028363) (lf 106507) (lf 106507)) (node (lf 25841543503907) (lf 8412697181293080428596) (lf 25841543503907) (lf 25841543503907)) (node (lf 119310502125765) (lf 134704133898320) (lf 119310502125765) (lf 119310502125765)) (lf 66528037642343)) (node (node (lf 1204243) (lf 109960491532360) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1008911876090413120) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 114358605185036) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 10404369013426501148682) (lf 1026940568519524363) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105016045559979) (lf 136347495612492) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769431) (lf 118758396592166) (lf 66526963769431) (lf 66526963769431)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8855419034664868462636) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (lf 1013431976446263456)) (node (node (lf 774698310208405636) (lf 1026919680415924276) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6862972516324592599178) (lf 9150620987438333214772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 91268592222216) (lf 50033081294923) (lf 50033081294923)) (lf 131407546245323)) (node (node (lf 46732801122309) (lf 1117002666804314123) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 1053952271081635912) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353743) (lf 8191246163922941165590) (lf 132506252353743) (lf 132506252353743)) (lf 132507124760752)) (node (node (lf 10805747853) (lf 1080987065200279648) (lf 10805747853) (lf 10805747853)) (node (lf 1581245) (lf 1080980466318360660) (lf 1581245) (lf 1581245)) (node (lf 15101272265) (lf 8781541985277836836906) (lf 15101272265) (lf 15101272265)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 7822284277342989189172) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 1103503965234642976) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1876069)) (node (node (lf 1695889) (lf 954865384912748602) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 9150485882748046737466) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478159274122) (lf 7305793433487435923464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175177901)) (node (node (lf 14295408773) (lf 981901273039798283) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 1080973869248593992) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 882790196339834906) (lf 14698586323) (lf 14698586323)) (lf 2040053)) (node (node (lf 4228128799) (lf 1080990363735162982) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 1008926169741606998) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 13288407110) (lf 120410684874907) (lf 120410684874907)) (lf 3244315))) (node (node (node (lf 1237127) (lf 954857684640038923) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 1053941275965358132) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874311) (lf 16443441240) (lf 57729796874311) (lf 57729796874311)) (lf 65428391796839)) (node (node (lf 3288473609) (lf 900825487919087680) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150593969139103825978) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7453205258689818394636) (lf 7449731147) (lf 7449731147)) (lf 16175194347)) (node (node (lf 14563860617) (lf 119856096297046) (lf 14563860617) (lf 14563860617)) (node (lf 12819259543) (lf 9150611991234194735176) (lf 12819259543) (lf 12819259543)) (node (lf 9003002018649834406084) (lf 7969786163542802956324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007261)) (node (node (lf 14966579351) (lf 7379535393577343860780) (lf 14966579351) (lf 14966579351)) (node (lf 106115624304800) (lf 1117019159478976598) (lf 106115624304800) (lf 106115624304800)) (node (lf 53332690001951) (lf 936856481612562500) (lf 53332690001951) (lf 53332690001951)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 1080958476085723180) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 9150666047623862812768) (lf 55531042021443) (lf 55531042021443)) (lf 53332220182560)) (node (node (lf 1155211) (lf 98961147199499) (lf 1155211) (lf 1155211)) (node (lf 58826892337187) (lf 9150566944242804670516) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502125705) (lf 5682227753418909384712) (lf 119310502125705) (lf 119310502125705)) (lf 62129454227529)) (node (node (lf 10134659219) (lf 954873081494143048) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 9150566950839874437184) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 7453367388276404027404) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 12550627475) (lf 1053962166686400523) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1035953265466703948) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 882796793409601574) (lf 66526426865737) (lf 66526426865737)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 16442818572) (lf 125908377182341) (lf 125908377182341)) (lf 7181475939)) (node (node (lf 647185) (lf 1053941275965161483) (lf 647185) (lf 647185)) (node (lf 8633913991695749628042) (lf 8412580091001303466042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 7453250292487068925960) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962059)) (node (node (lf 1220755) (lf 119852807847947) (lf 1220755) (lf 1220755)) (node (lf 16174817457) (lf 8043735289215570313288) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353681) (lf 7453223280784909303834) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 14832377997) (lf 1117015862219309152) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 108863462883376) (lf 1794139) (lf 1794139)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 98965106622475) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 900818886621462580) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 16443031590) (lf 127007486173379) (lf 127007486173379)) (lf 57181383442468)) (node (node (lf 1433735) (lf 1008908580441292858) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 8855392020763685584954) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 7674737322161552801800) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895)) (node (node (lf 1252017190627065862) (lf 1008922874092453972) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550824099) (lf 8486484168583169130568) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 91270202834976) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 6375596059) (lf 1080992562758418538) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 1117012562409111638) (lf 12819325087) (lf 12819325087)) (node (lf 990912328639266970) (lf 118761215164496) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553))) (node (node (node (lf 1188959098322862084) (lf 981879286095626284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 8265096207105371308084) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 1103489673596534846) (lf 57729259986953) (lf 57729259986953)) (lf 65428391780423)) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 9150666026733141884986) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 91268860657676) (lf 14027448523) (lf 14027448523)) (lf 132507192058063)) (node (node (lf 14563942537) (lf 125353654517846) (lf 14563942537) (lf 14563942537)) (node (lf 12752142486) (lf 8855491107652069310536) (lf 12752142486) (lf 12752142486)) (node (lf 9003002018649834291348) (lf 7674755351953225105444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1810621)) (node (node (lf 53330676293649) (lf 900814488574951468) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 7674755370644922777670) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 981879282807259180) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 8855491123045232099428) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179297)) (node (node (lf 1155085) (lf 98965106901044) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8855446060660679245876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013001) (lf 6272568599774962565128) (lf 119311039013001) (lf 119311039013001)) (lf 13282196226605860044872)) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 9150639008433912496192) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192721) (lf 8781559983183671934988) (lf 62128917192721) (lf 62128917192721)) (lf 62129386946608)) (node (node (lf 120407194820755) (lf 1117012563684425818) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 1117019159478976588) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12691900407449987498056) (lf 792726999885283370) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 9150638997438796218412) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 134699570495500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772459235)) (node (node (lf 385031) (lf 1116991671687872519) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 7822320309438543102010) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 107761266884616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1071986469458690218)) (node (node (lf 14295408787) (lf 126453166161996) (lf 14295408787) (lf 14295408787)) (node (lf 3959857203) (lf 8634031099575349706824) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898670224) (lf 7231889373497756303386) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 64877763379250)) (node (node (lf 990879889287708812) (lf 1080989262411497483) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953575611) (lf 9150593983432754987092) (lf 12953575611) (lf 12953575611)) (node (lf 51683154018330) (lf 108864402407486) (lf 51683154018330) (lf 51683154018330)) (lf 3326229))) (node (node (node (lf 11074183301) (lf 810742500255236140) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8265042163909842763828) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177416278150) (lf 1103489672254357546) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 125909316706469)) (node (node (lf 1695919) (lf 1053944576715079738) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 1035930175722405946) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 43985633050636) (lf 936823496263729160) (lf 43985633050636) (lf 43985633050636)) (lf 61030076833871)) (node (node (lf 1237139) (lf 1035944471856726100) (lf 1237139) (lf 1237139)) (node (lf 3557179412) (lf 8412724213885960978504) (lf 3557179412) (lf 3557179412)) (node (lf 48933972254741) (lf 10738270240) (lf 48933972254741) (lf 48933972254741)) (lf 66528440295513)) (node (node (lf 10805829787) (lf 1117024658312331376) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1080987063388209238) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810651) (lf 15972810856) (lf 1810651) (lf 1810651)) (lf 3227941))) (node (node (node (lf 1188989885118226438) (lf 1026915282369413164) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745221) (lf 1103500669115629636) (lf 57730333745221) (lf 57730333745221)) (lf 130857387704518)) (node (node (lf 14026940557) (lf 1053947874981527616) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 8265042170506912530496) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7969759128750899150860) (lf 13893198023) (lf 13893198023)) (lf 16040943847)) (node (node (lf 118757323341960) (lf 131950724382806) (lf 118757323341960) (lf 118757323341960)) (node (lf 1531963) (lf 981901273039798348) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 8781415882289246978086) (lf 47834326425623) (lf 47834326425623)) (lf 1949886)) (node (node (lf 10625756967207516225552) (lf 8265042159511796252716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 972886378143219782) (lf 15101321375) (lf 15101321375)) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 12953329823) (lf 9150485875051465343020) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (lf 53332690018385)) (node (node (lf 13490069641) (lf 1080958477897957420) (lf 13490069641) (lf 13490069641)) (node (lf 11812520072) (lf 1053941275965440052) (lf 11812520072) (lf 11812520072)) (node (lf 57729796874249) (lf 134703731245130) (lf 57729796874249) (lf 57729796874249)) (lf 62129454243941)) (node (node (lf 14027071633) (lf 1116998269764829248) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 954868679890862144) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 8781442889593360089100) (lf 16040845519) (lf 16040845519)) (lf 16040911055)) (node (node (lf 50031738707987) (lf 1008926169741606923) (lf 50031738707987) (lf 50031738707987)) (node (lf 34088820293658) (lf 123151745466444) (lf 34088820293658) (lf 34088820293658)) (node (lf 48934106603593) (lf 108862791794726) (lf 48934106603593) (lf 48934106603593)) (lf 3187075))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 1116987273641639980) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 9150666053121420951658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1013431976714764496)) (node (node (lf 9887797121270329483274) (lf 1008905279020367883) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 129205167038635) (lf 9150611980239078457396) (lf 129205167038635) (lf 129205167038635)) (node (lf 972891882211819656) (lf 7231817306008113594376) (lf 972891882211819656) (lf 972891882211819656)) (lf 60480320978986)) (node (node (lf 7748434236364146507923) (lf 1053952273296474184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1008916274136842312) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461164236816) (lf 8781442895090918227990) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507124990160)) (node (node (lf 12684845205) (lf 1035951068926492768) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 1026937269984608340) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 882798992432857130) (lf 14564368585) (lf 14564368585)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 8486340042399976734772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 16442982432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504007331)) (node (node (lf 1187975) (lf 900822189384204346) (lf 1187975) (lf 1187975)) (node (lf 26391299260428) (lf 8486403096093294919738) (lf 26391299260428) (lf 26391299260428)) (node (lf 1053955576127045770) (lf 122054918258696) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 15906726117)) (node (node (lf 14295408773) (lf 116557292945492) (lf 14295408773) (lf 14295408773)) (node (lf 1482931) (lf 1026930672914841672) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 8781442897289941483546) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 1302559) (lf 1053968763756265483) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 9150621005030519259220) (lf 1581247) (lf 1581247)) (node (lf 122610245066955) (lf 13154189380) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 319495) (lf 94567060308012) (lf 319495) (lf 319495)) (node (lf 1324083581831888902) (lf 9150485879449511854132) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729259987013) (lf 16443293766) (lf 57729259987013) (lf 57729259987013)) (lf 9003074083391570215076)) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 7305604284502109274124) (lf 7449747535) (lf 7449747535)) (lf 13503521126143398363182)) (node (node (lf 14563860629) (lf 1117009265149542484) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 8486529204579442917448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530437) (lf 7969759141945038684196) (lf 119311307530437) (lf 119311307530437)) (lf 2040052)) (node (node (lf 12819095707) (lf 8633886968994110799916) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 1117018059967332438) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 891820485338775620) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 1581217) (lf 1026915279751970860) (lf 1581217) (lf 1581217)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332622901328)) (node (node (lf 221195) (lf 864790093830291508) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 8486484157588052852788) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 1103503968992739416) (lf 110514274869385) (lf 110514274869385)) (lf 62129454243913)) (node (node (lf 1543675923) (lf 954873077803057159) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 1026926274868330560) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 118756651761676) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913489)) (node (node (lf 10671579283) (lf 1026940571136852058) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 1026940568519524428) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882121) (lf 122056931524646) (lf 66526426882121) (lf 66526426882121)) (lf 3293443))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (lf 1013430876934635680)) (node (node (lf 139275) (lf 1035926877187244043) (lf 139275) (lf 139275)) (node (lf 8633859947400709554314) (lf 8855491096656953032756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174317131) (lf 93467615510536) (lf 58829174317131) (lf 58829174317131)) (lf 131407546245291)) (node (node (lf 1243022085866012676) (lf 1117002668079775816) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 132504104607917) (lf 1080973869248512072) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 891795196571336726) (lf 132506252353737) (lf 132506252353737)) (lf 132506990543024)) (node (node (lf 12684894357) (lf 1117015860944044039) (lf 12684894357) (lf 12684894357)) (node (lf 12685058221) (lf 1117009263874195540) (lf 12685058221) (lf 12685058221)) (node (lf 16711950553) (lf 7674755355251759988778) (lf 16711950553) (lf 16711950553)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 8412580087702768582708) (lf 99517413499043) (lf 99517413499043)) (node (lf 113812943986883) (lf 134700912672800) (lf 113812943986883) (lf 113812943986883)) (lf 55531981545509)) (node (node (lf 1302667) (lf 102263910219834) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1116994970222952506) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 7674728314962298044424) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909)) (node (node (lf 14295670933) (lf 981901276328181844) (lf 14295670933) (lf 14295670933)) (node (lf 1532083) (lf 1117002666804428872) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 7453376403172240179226) (lf 14295916739) (lf 14295916739)) (lf 2007269)) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 1026940568519524438) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 130855172161606) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 1368199) (lf 1368199)) (node (lf 1433767) (lf 1080962874132234292) (lf 1433767) (lf 1433767)) (node (lf 44535120453641) (lf 16443490398) (lf 44535120453641) (lf 44535120453641)) (lf 61029942616135)) (node (node (lf 5435957257) (lf 105558217064459) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9150611983537613340730) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7453223273088327909388) (lf 6375989319) (lf 6375989319)) (lf 132507192090831)) (node (node (lf 10805747849) (lf 123154362794070) (lf 10805747849) (lf 10805747849)) (node (lf 12013854871) (lf 8634112164368642523208) (lf 12013854871) (lf 12013854871)) (node (lf 9003002018649834406036) (lf 792723701350400036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007229)) (node (node (lf 14966841503) (lf 8043618180232095678508) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305052832) (lf 1080992560946430038) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 105784551419033653416149022) (lf 972885278631592004) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 1116987273641558060) (lf 15101075617) (lf 15101075617)) (node (lf 46734412161093) (lf 8634112179761805312100) (lf 46734412161093) (lf 46734412161093)) (lf 123710025212121)) (node (node (lf 1269899) (lf 98965375254580) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8412724202890844700724) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013061) (lf 6272523563778688778248) (lf 119311039013061) (lf 119311039013061)) (lf 66527500738633)) (node (node (lf 10403094675) (lf 109956934729739) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 9150593972437638709312) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418129) (lf 7453376395475658784780) (lf 62127843418129) (lf 62127843418129)) (lf 62129789796432)) (node (node (lf 14698111123) (lf 1080983766665396314) (lf 14698111123) (lf 14698111123)) (node (lf 855787295844221098) (lf 1080989262411497548) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769417) (lf 96768432144426) (lf 66526963769417) (lf 66526963769417)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 1103489670241091596) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 6778806307)) (node (node (lf 253963) (lf 1053941278180196404) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 8486367067296275890234) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 7674611221371986198536) (lf 58829979639883) (lf 58829979639883)) (lf 131407411962027)) (node (node (lf 12147925139) (lf 123154631229516) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 8265096218100487585864) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898670280) (lf 91269800181786) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 811091)) (node (node (lf 12684796045) (lf 1035953265466703883) (lf 12684796045) (lf 12684796045)) (node (lf 35738356244527) (lf 8486511196778003169364) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 11812012080) (lf 52232909840411) (lf 52232909840411)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 7822320306140008218676) (lf 15369347237) (lf 15369347237)) (node (lf 927851487757353094) (lf 1103490771497566246) (lf 927851487757353094) (lf 927851487757353094)) (lf 55531914428452)) (node (node (lf 1695879) (lf 1026922978950807610) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 9150539925943575281722) (lf 130303739076749) (lf 130303739076749)) (node (lf 43985633099844) (lf 7969885227341442498568) (lf 43985633099844) (lf 43985633099844)) (lf 62129856929839)) (node (node (lf 10256777031044682629126) (lf 1026937269984591883) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 8634058121173113978952) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 7674593220167616217120) (lf 981901281160872082) (lf 981901281160872082)) (lf 8121147479)) (node (node (lf 4228112407) (lf 1117021358502264843) (lf 4228112407) (lf 4228112407)) (node (lf 1564847) (lf 1026943867054456918) (lf 1564847) (lf 1564847)) (node (lf 999919527894007962) (lf 13959495760) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321))) (node (node (node (lf 9740205138888510980100) (lf 1008900880973791243) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 8486457135990288580660) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 134702925938750) (lf 48933703852101) (lf 48933703852101)) (lf 61029808136231)) (node (node (lf 9731940489) (lf 1026926277485690944) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 7822320312737077985344) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 7453232280287582666764) (lf 14027448519) (lf 14027448519)) (lf 132507192058031)) (node (node (lf 87970997764232) (lf 126450683002891) (lf 87970997764232) (lf 87970997764232)) (node (lf 11946737814) (lf 9150639012831959007304) (lf 11946737814) (lf 11946737814)) (node (lf 52232775721031) (lf 6494019617145101828134) (lf 52232775721031) (lf 52232775721031)) (lf 134156258083004)) (node (node (lf 1297071879269629968) (lf 7822320301741961707564) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4765294659) (lf 8855446081551400173658) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 7969903275824812474438) (lf 15101321435) (lf 15101321435)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1008900880974135340) (lf 1335331) (lf 1335331)) (node (lf 55530505150469) (lf 9150639028225121796196) (lf 55530505150469) (lf 55530505150469)) (lf 123710025113761)) (node (node (lf 42334217707533) (lf 98961818288139) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816082665643) (lf 9150593965840568942644) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211819716) (lf 82472499068936) (lf 972891882211819716) (lf 972891882211819716)) (lf 13282196226605860028488)) (node (node (lf 12013723795) (lf 1026930672914726923) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 9150666030031676768320) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 91269397528596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507192107217)) (node (node (lf 8043618172539877081226) (lf 1026943869403299936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1117021358502264908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987481672) (lf 8781442906086034505770) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 9150666019036560490540) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 16442884116) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15369789635)) (node (node (lf 385055) (lf 1116991672695062580) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 900822185827434554) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 108860778528776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071986469458493610)) (node (node (lf 1220741) (lf 128649974611979) (lf 1220741) (lf 1220741)) (node (lf 3557187619) (lf 8855392028460266979400) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906933904) (lf 7305676349792728727578) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007267)) (node (node (lf 990895282853200020) (lf 1080989264223535204) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691405487) (lf 8486529211176512684116) (lf 106115691405487) (lf 106115691405487)) (node (lf 50033282596890) (lf 12751536190) (lf 50033282596890) (lf 50033282596890)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 8412616116499787612212) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 134701583761450) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130307497435301)) (node (node (lf 7600842271574581133446) (lf 1080966174479351866) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 1080966172667199546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 972852293282758664) (lf 1695823) (lf 1695823)) (lf 61030076833839)) (node (node (lf 1302679) (lf 1053958868151468043) (lf 1302679) (lf 1302679)) (node (lf 29140413874196) (lf 8486511190180933402696) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547396) (lf 91270471270436) (lf 48384216547396) (lf 48384216547396)) (lf 66528373178456)) (node (node (lf 10805829783) (lf 7822230229749414133804) (lf 10805829783) (lf 10805829783)) (node (lf 4362584112) (lf 1117015860944044118) (lf 4362584112) (lf 4362584112)) (node (lf 15101305045) (lf 882809987549134910) (lf 15101305045) (lf 15101305045)) (lf 3309861))) (node (node (node (lf 1122437) (lf 1035922481624170540) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 981883680853770292) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 134703328591940) (lf 48933166948361) (lf 48933166948361)) (lf 130857387704486)) (node (node (lf 10805715081) (lf 1053947873035026443) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8486403099391829803072) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 765688909446594572) (lf 14966972619) (lf 14966972619)) (lf 131407411994831)) (node (node (lf 118757994446984) (lf 136347495612423) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638576115739) (lf 1008922871206674508) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641372183) (lf 96768163708966) (lf 52232641372183) (lf 52232641372183)) (lf 1818814)) (node (node (lf 1297089473536073744) (lf 8412616112101741101100) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 8191291228506517274698) (lf 14967070927) (lf 14967070927)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 954857684640301100) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 8634103170363527299168) (lf 15235342531) (lf 15235342531)) (lf 53332690018337)) (node (node (lf 1646729) (lf 1116987273641295883) (lf 1646729) (lf 1646729)) (node (lf 11812503688) (lf 1080962874132316212) (lf 11812503688) (lf 11812503688)) (node (lf 57730333745161) (lf 1103500669920936016) (lf 57730333745161) (lf 57730333745161)) (lf 66527500755045)) (node (node (lf 14027202705) (lf 1116998268757737483) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 9150539929242110165056) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 107761535320076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911023)) (node (node (lf 10404224882845061103626) (lf 1008926172627337306) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34088820228122) (lf 125351037157452) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526426882133) (lf 111061815083046) (lf 66526426882133) (lf 66526426882133)) (lf 3195139))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 1103458883646619656) (lf 117111478853827) (lf 117111478853827)) (lf 1013431976714764448)) (node (node (lf 11611021453) (lf 1008905281906409524) (lf 11611021453) (lf 11611021453)) (node (lf 129205167055019) (lf 8634112153373526245428) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211803272) (lf 7453178234893030866952) (lf 972891882211803272) (lf 972891882211803272)) (lf 60480320782378)) (node (node (lf 1220629) (lf 1080973871060746312) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 1026930672914759752) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 108861718052886) (lf 123709085573321) (lf 123709085573321)) (lf 132507124990128)) (node (node (lf 12684845197) (lf 1053965465221333003) (lf 12684845197) (lf 12684845197)) (node (lf 12953559221) (lf 1035944469373567060) (lf 12953559221) (lf 12953559221)) (node (lf 16711885013) (lf 7453376411968333201450) (lf 16711885013) (lf 16711885013)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 8855274923874838855732) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1103496268653133856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772442819)) (node (node (lf 1302673) (lf 102259682131979) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8633977048683239768122) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173398212746) (lf 9127657480) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 15906726061)) (node (node (lf 14295670933) (lf 116554004594699) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 1035937872303800392) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 10335617050) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 2214846491) (lf 1053968765970890854) (lf 2214846491) (lf 2214846491)) (node (lf 12953575599) (lf 9150639019429028773972) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066907) (lf 114362497499206) (lf 122610245066907) (lf 122610245066907)) (lf 3162395))) (node (node (node (lf 581639) (lf 94563100622859) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 1026919677798481972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 16443326538) (lf 40136939708425) (lf 40136939708425)) (lf 1099008066820014244)) (node (node (lf 5435957261) (lf 900825487650652224) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8412724206189379584058) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 7453178237092054122508) (lf 5302214727) (lf 5302214727)) (lf 13503516619794991923246)) (node (node (lf 10805764233) (lf 119855827861590) (lf 10805764233) (lf 10805764233)) (node (lf 9002857884217955877012) (lf 8634103157169387765832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 8191120070829955956772) (lf 117112149942421) (lf 117112149942421)) (lf 16712106200)) (node (node (lf 14966579355) (lf 8855247897879028072492) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 1053968763756265558) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690034767) (lf 909834883848290372) (lf 53332690034767) (lf 53332690034767)) (lf 3162411)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 1843361) (lf 1035922479140929580) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 9150621011627589025888) (lf 1613893) (lf 1613893)) (lf 53332622901280)) (node (node (lf 352267) (lf 900818886352863243) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 8634058110177997701172) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311039013063) (lf 134704670769240) (lf 119311039013063) (lf 119311039013063)) (lf 66527500755017)) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 1116998268757917760) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 9396092940) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457)) (node (node (lf 12550660251) (lf 1035947767908483083) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 1117012562409111628) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 11140923430) (lf 53332287332425) (lf 53332287332425)) (lf 3318163))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 1103496267042521096) (lf 117111478853765) (lf 117111478853765)) (lf 1859683)) (node (node (lf 253969) (lf 1035926879670681652) (lf 253969) (lf 253969)) (node (lf 8633913991695816810634) (lf 9150639001836842729524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 7010528434717234380808) (lf 50032947060803) (lf 50032947060803)) (lf 130307900334283)) (node (node (lf 1243039678052057092) (lf 116557561364556) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 132503030833297) (lf 1117002666804346952) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085524113) (lf 7453205266386399789082) (lf 123709085524113) (lf 123709085524113)) (lf 974947)) (node (node (lf 14832378005) (lf 1117015861950873696) (lf 14832378005) (lf 14832378005)) (node (lf 1548469) (lf 8412697198885266473044) (lf 1548469) (lf 1548469)) (node (lf 16711885001) (lf 8191264189316566958122) (lf 16711885001) (lf 16711885001)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 8633941016587685855284) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 1103489671851704356) (lf 127007083520195) (lf 127007083520195)) (lf 57731139018789)) (node (node (lf 1433739) (lf 981886979388424203) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 8043735281518988918842) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 7969876220142187741192) (lf 44535388921869) (lf 44535388921869)) (lf 1080994218402152620)) (node (node (lf 117110136283269) (lf 1008922873824018516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466531) (lf 8265123239698251857992) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 909811794104107034) (lf 14295916691) (lf 14295916691)) (lf 2007253)) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 1564859) (lf 1035947767908483158) (lf 1564859) (lf 1564859)) (node (lf 999920078253867162) (lf 118760812511306) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326235))) (node (node (node (lf 1630343) (lf 94567328825388) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 1116991671688069172) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 2007144) (lf 57730333745223) (lf 57730333745223)) (lf 61029942616103)) (node (node (lf 3288604689) (lf 1008911876090232843) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 9150620990736868098106) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7969732107153134878732) (lf 7449731143) (lf 7449731143)) (lf 132507192090799)) (node (node (lf 14563942549) (lf 123151745466379) (lf 14563942549) (lf 14563942549)) (node (lf 12819161239) (lf 8855473093253559795784) (lf 12819161239) (lf 12819161239)) (node (lf 9002984002601856041108) (lf 111061680865316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1941725)) (node (node (lf 1318945) (lf 9150422824656682041388) (lf 1318945) (lf 1318945)) (node (lf 106115624206496) (lf 1117021358502264918) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913153249393756454942) (lf 999906876395864132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 954857684774584364) (lf 12953329809) (lf 12953329809)) (node (lf 55530505183301) (lf 8855473108646722584676) (lf 55530505183301) (lf 55530505183301)) (lf 123710025212113)) (node (node (lf 1400971) (lf 954862082686615563) (lf 1400971) (lf 1400971)) (node (lf 32438747488291) (lf 8486511179185817124916) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912455598217) (lf 7453115184498247565320) (lf 114912455598217) (lf 114912455598217)) (lf 66528037642313)) (node (node (lf 12013707411) (lf 981894675969933323) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 9150611986836148224064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 7674755338759085572108) (lf 62128917192777) (lf 62128917192777)) (lf 62129789796400)) (node (node (lf 14698373275) (lf 1117012562409111559) (lf 14698373275) (lf 14698373275)) (node (lf 855787295844221082) (lf 1117018059967332428) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691792317210438565960) (lf 7453277332776530870314) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260681))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 29140078338083) (lf 8634112148975479734316) (lf 29140078338083) (lf 29140078338083)) (node (lf 954873085387358340) (lf 1103490769752735756) (lf 954873085387358340) (lf 954873085387358340)) (lf 7181492323)) (node (node (lf 385035) (lf 1080962874132037643) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 9150449853951027707962) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 8191120055436793167880) (lf 58829979607107) (lf 58829979607107)) (lf 131407411765419)) (node (node (lf 14295408787) (lf 125351037075467) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 8412670170690432434248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322158224) (lf 7453232287984164061210) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 811059)) (node (node (lf 14832279693) (lf 1035953267949748324) (lf 14832279693) (lf 14832279693)) (node (lf 35738356244511) (lf 8634085149367948017748) (lf 35738356244511) (lf 35738356244511)) (node (lf 51683154083914) (lf 8781541988576371720240) (lf 51683154083914) (lf 51683154083914)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 136348770959367) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 900818887292551220) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 1103512761730449446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57181383196708)) (node (node (lf 1433759) (lf 1035930175722176523) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 1008908577555529786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 43985633099788) (lf 891787499989942280) (lf 43985633099788) (lf 43985633099788)) (lf 62129856897103)) (node (node (lf 1252047977422446598) (lf 1026937272601968724) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1482805) (lf 8855419050058031251528) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7453250305681208459296) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 6375596055) (lf 1117021359777448042) (lf 6375596055) (lf 6375596055)) (node (lf 1564831) (lf 1035951066443415638) (lf 1564831) (lf 1564831)) (node (lf 15101305051) (lf 14496366680) (lf 15101305051) (lf 15101305051)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 1008900883859898412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 8634031088580233429044) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 1103490773510832196) (lf 57729796874309) (lf 57729796874309)) (lf 131407143526599)) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 900825484362317888) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 93467883945996) (lf 14966989007) (lf 14966989007)) (lf 16175194319)) (node (node (lf 972865490509791368) (lf 126453166162006) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12752044182) (lf 9150666034429723279432) (lf 12752044182) (lf 12752044182)) (node (lf 52232775720983) (lf 93469628776486) (lf 52232775720983) (lf 52232775720983)) (lf 16040845503)) (node (node (lf 1297089471455674384) (lf 900814489246040108) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 7969930297422576746566) (lf 123710025195679) (lf 123710025195679)) (lf 3195187)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1026915279752052780) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 9150666049822886068324) (lf 55531042021381) (lf 55531042021381)) (lf 123709890961617)) (node (node (lf 9887652990688889487364) (lf 98965375336500) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 8486529193584326639668) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 7305586267904576503816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227)) (node (node (lf 14161207443) (lf 1026930675532202056) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 954873077803089992) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 108861583835156) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192107185)) (node (node (lf 10805797013) (lf 1026943867054456843) (lf 10805797013) (lf 10805797013)) (node (lf 12953559227) (lf 1117024657037197388) (lf 12953559227) (lf 12953559227)) (node (lf 123709622493385) (lf 108863060230186) (lf 123709622493385) (lf 123709622493385)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 7379535397975390371892) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696404100) (lf 16442900502) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15369789603)) (node (node (lf 647199) (lf 1116991671687872523) (lf 647199) (lf 647199)) (node (lf 26391299309604) (lf 8043681238323460374586) (lf 26391299309604) (lf 26391299309604)) (node (lf 129207314800843) (lf 111059801817096) (lf 129207314800843) (lf 129207314800843)) (lf 1062978719843958954)) (node (node (lf 1482901) (lf 131948912148491) (lf 1482901) (lf 1482901)) (node (lf 3557187603) (lf 9150539933640156676168) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069898621072) (lf 7453250302382673575962) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007251)) (node (node (lf 990895282853200012) (lf 1117018059967332359) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691405471) (lf 8855464092651374805076) (lf 106115691405471) (lf 106115691405471)) (node (lf 423388398255423514) (lf 108864805060676) (lf 423388398255423514) (lf 423388398255423514)) (lf 3211543))) (node (node (node (lf 13221798021) (lf 864785695515344940) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 8486403092794760036404) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 16443113520) (lf 1646665) (lf 1646665)) (lf 1099008066820260036)) (node (node (lf 1187857) (lf 1116994970222804999) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1116994970223034426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 81373255860236) (lf 5436465227) (lf 5436465227)) (lf 13503521126143666995278)) (node (node (lf 10671546515) (lf 1053958870366240852) (lf 10671546515) (lf 10671546515)) (node (lf 3557064724) (lf 8634085142770878251080) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547348) (lf 93469494558756) (lf 48384216547348) (lf 48384216547348)) (lf 8121139304)) (node (node (lf 12819112095) (lf 810742496698466348) (lf 12819112095) (lf 12819112095)) (node (lf 4362584096) (lf 1035953265466703958) (lf 4362584096) (lf 4362584096)) (node (lf 1843421) (lf 7453376426261984362564) (lf 1843421) (lf 1843421)) (lf 3162407))) (node (node (node (lf 13490004101) (lf 1053936877918584843) (lf 13490004101) (lf 13490004101)) (node (lf 11812520100) (lf 1008905279020646452) (lf 11812520100) (lf 11812520100)) (node (lf 57729259970569) (lf 1103496271203270726) (lf 57729259970569) (lf 57729259970569)) (lf 127008761233574)) (node (node (lf 11879456905) (lf 1080969472745799744) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 8855337980866691924032) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 7453277316283856453644) (lf 16040714443) (lf 16040714443)) (lf 131407411994799)) (node (node (lf 118757994430600) (lf 136348502523990) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638576050203) (lf 1035944469373550668) (lf 34638576050203) (lf 34638576050203)) (node (lf 4353854988144777773078) (lf 8781442903887011250214) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 15973728446)) (node (node (lf 1319071) (lf 8486403088396713525292) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 9150621008329054142554) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 972891875701358672) (lf 14967070879) (lf 14967070879)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p33563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21360378ee890970724765484989c23b42423c08b1da5210e2418e4280f3018403c407580c201d20c3c08d030d028e04580a28537023c14d4189811a0622224c0670891111e0338446813f022c04f44bb812212ea222c0670889112e033844a831702340c5415580c605520abc06302ad054e03181528973024425c40a181160282052c08b0149210628984d4897b024425e478990961e2241ec84b107920ae425882a8fb7212c3ed47b790961eda41fc84d1d891e0e4268782907721344214815909a20523fec7fd108120e63fe883a905f1ff441748258ffa2092403c7fd100d20de41c8848905b20e441f47dd90721f72400c847106d1fde423882c8faf211c3eb4343909e0d0a3c3c84f0f0d1e36427880086871fdc1a140198f1a00623c5c78b00311e263c480188f0f1e1c00c47838f060062748c11100c63a42733c5e11ccd3bde0e38ef69cbf025c72f453f812e14fa72dc0971cb50b2e04b82ca9c3f01bc70f44c38132130a055c093015519863a6866086cb1d441b243678ea20d9a262c0990989132604c84c88567025c15942ab812e0aaa156c09705590abe04b82ae9c2f025c70b42b1812e0ac22b6c74f0ad9386e04b8e1a88af01bc22b465f8e9a197a333c74d0ccd198e3a686628ccb1d3433245738e9e15ca2b7c74f0add15ae3a7856a8ae31d3c2b843638ea20d8a1b0c75106c11166037845888b701bc22d4e39880638e277cc3091d511f9e3f3829a9def023408781868377191c01a41b983761dcc0dc431585ce03bc1ed83149c631874718445d80de117277ac6eb0efd1f1e42687c69de70cec39d4ef183ba0372777c03308793bb60ad81249c33025c70c47ad8a021a0a133c06504cd03063d680c09dd716ac3164ee9820e13d406e4ee78a8e3872772c1071dc713dc06e432186420372770c32301b91ee642387b89dbf1c4428f4edd87b607d276dc0dd01f2040c0e14ed990121e42039c06100e53b363c8807a902f213c40b480d812e0bdc06e44c78132131a197c32f01b91eae0308ecc8f4f03043d387ab109a212c3c8880d1d9b3b3422244cb8132132a76bc4790a393b5608881589da700e40514ed180c211b42234ecf9036147a132c26501813b3600480748f631ec40604ecb80c205521bec37d0e7538a63048e289d931e5440f4ec787021cea762c7a701813afe0308ebe9d871e543f84ec181d201ee030807a9d7f00f40394e9980c23a6203bc06100ed0c6e1ed831a9d7b182429147fb908e1fea75dc7c10f953a3600c80c11d1a1e1a401c84b1005204e3fe88128f531ea40604e8f86fe030474781869c5303042918e290f4d3ae617e87249d6f0184070809f00ea3ad63ca87a09d67151c2f285b89d632fe42598b929d5f20943fe87a49cf3030473c80749d5b05841f54e4d86760d6a3f3c7e71c9a0c5203bc47f007e01da3dac7b5109e1e4a755c33b07093aa627c80dc9d3b0c2c1424e9b86760d6273dc84d0fcd1fa63ea879590961e520acc06301823a740ac479f909e1e7a3f2ce7b062d1f7e42787e88f1f071c06080a10f4e21343ce404f809a013c0e047858fbe1f943c2878f0f22204474d4ea78f56030274dce9b00ed3a9606084470f563a8e425880c9d431f9441c881086330c6406047ef8f3e213c3f74e9f813213cc06e47af8f5e03023e0c84b0f813a763e0884b0f551ebe3d687c302a50c663d783190feb1e3c3fa4e9b8012111a3dec84d0f793a660398e97818239e673c87908f9b211c3e64e95891210e2749c8090fa13a1e74387de9d23073c0a947c9909e1f22404c84d10113a3e3e48e8d909e1ea2745c7d103ed099613287ae9d131ef4743c84d0f213a163e98e83909e1ed273ec0971cf909961328e818f1e1f9273fc6330d4539f618082ae833b025408d819c9cf703043f68e79909a1e9a73bc095033939d6378877a9ce71a5c3ae4e6b8ea239aa738c30b07b939be2c587609cdb150c2af4e6b868a0d8a3b2c74b0ec939a671d80349ccf082c0a081bc9ccb151c2dc4e63810e1292730c39707320d4c1564e5f84620c0c1564e5d87561dd272dc301055514fe17f82ac8a6b14d4065853e9cb31d3432f876f0ad5395e2c28e558a861572729c01f006210da165c22705960aaa728c5011c5d389e1e083969733100c7134b95972a2e64342869117352e665cf868717312e565cb8b950d162e4a727ce4f19b211ac66a4e4f9c86336c2378cd29c9b21343f64e4b87460e6a724c0c701961802723c50103d61802722c3a90ee9390e240846919ad115603784549c830024002800109c211a42bc844502aa38fe40787c3908e1f0a71ec0d101aa00d271dc22904561d2271cc06f09f6115271bc7250e5a0bf471ac50501b938ce08c85549c6313dc717c1e10c0120c642688308ecf1d2c3b343e787ce38b608183369c5714744048e29909a206a713c09909f6130a310c6210ee9389630b87749c4302641fe8e209c4713d4037848907f6115a710c4f30985387e27a849108a9387625985b69c371ab470cc303055d385e11682aa9c2b12cc3534e13896616f2708c5270a5e03725dcce111772161c5ed4e118b1616445d54e0f8a9a153c01a4e0d8ec2382e39983589c130c4c38d4e078bca2c2e2a385b695f72c2c2c5858d15f52c2e57b8595161538165878b150b122c02701c313057d380628885171721) (ReplayFast.packedGroup 6 0x3e9c222504d8072133c050504b8b6a12e2824c1cf0222061a823cec90a3d41162a28e1ca0873ad404f50418c3a14da78ec0491e3940fe04b830101b940f62ad85968f6b11f42ad80750f6a04ba81dc0ab0d9614ea81cc1211ced40de3c38792a06b017c01a50338c861d22818c2e504420adc14d502f89de19b422347ef8fde0c5a806c4fb20190d8e1a283af06c50eee1dd902d869a0e52815c6270c5216ac29c5025a04a0fc2814c4cd0c19409e2d68766a04b3d8431650238a86160c2af50218c621cea80fc6310ca5407619283f0a03704fc1b1436184a20d8280cc5dd0ee9405e2ee856aa02b1d0c32f50138a9615aa808c6c30ee9403e07d853aa01b100c22b500b8116023c804c23f0585401e364872c887f024404584d8886b10d4011843ea00b0ff421b50038bb2152c2b65001868e0e6a7ffc54b0ae13ff6045808f12e93fee0cb81c09ff30ccc3934ff7885a15ca7fac1030c4a078471b4ff3810e05fa7f8c52d0c593fbe3a186610cbe017c1ff84369fdb0d141b24feb854a392a7f4c5870abd3f9e31d86b89fcb08541f54fc58bb6065c2e749b5810e129a4d1c08d01223f024c7c33307e125662af87310ec124e6397865090ab18fc31e80348b7f152c2e6432f863e0cba1c4c3a30ee90e1e0468091070e15041c485bd131d0e264da8389134616fc1c387790dd61bdc7e288550112154449c84c50ba124e63bc877d03ca3f821c3c9b50712268c2df8fc510aa02240468091127225647e0898f0b9e0e1c0c88fe10efd0e1e1d98389134616fc7e2808d011e173c0cb83869fc31be437b80dd04063f7629986289faf1be406e4fd58eaa1d82101c2130406037249cc389134616fc7e289390b4618924e6c5810ec124e6048808b0a12135c49c49c9829a0d9a4e2c1410ad925d618982c08b7f023404885e30bea263c4ba85470b7d26d61c489a31f8a02440478fd5131e17d44da85d10b9a1cfc3be87790da23f5c0f283090712268c42a80890122022c047870101ba3f843568cf901f63ef431449b5939224e41c489a30bea27143be877907661b4435986ab136a27343a58fdd0ee926d64da87150a1218942c0875d0eaa25d24dac09101161a444da865f1fb3103c26c49c58122023c4e28fd90ef13f8e2c387609fb31b443534fd78d4e27127eac08d012216f42a389749f8b023404885d70bba3f5a46bc3b307bd22b615286ba87133f140468fd91fc6263c1c488d7074a1dd40cb8c4087133f543ba808d011e0e2419d83af11593f56046808f0ea23f527f1cfd91f8a02340488fc10b7625642f1874f0efa3f863ba83b31fb93f7e15283949fbb023404783a5070f0e1c46b4fd9811a02447ec4fdb8dd61c927ecc5e10bb63f5e4ac8fc1131d3f564568fd186760e227e2cfd11f8a27227e9c22705593f4649c8fcf8122022c7e44fcd8122023c7e14fcb864a0fa27e4c51309ad3f1e27b853301b93f16048808f0d921b0c4da89c51f8718cc3544fc18a8a16f2740c06510223a8c7408ea7001e099a7dfc09109d620fa7dec09301ee03727ddc3fb091611527dcc79f10153ede1fc84731f513ed60f081051dc53ece01f80eb08fe01d27d8c6410d713ebe07284d1008a028a7d6c5df03853eae01f84671f53111c7d3ced900e93e9668d86751a293e8e17e87211f4313e43844f9f8b5618aa7cec09f1ea607da7cdc0e7008a134c0514f4b8d8a3d2a132c08d00ca0bc40e88264807b00f403a41bb8c9206ea7ccc5b30c0119de33b87489f2f17843ba4f9588ba12827c9c2fb066d101e20384050e913a3e04782ed1d1d3e461d783609d0f3a1c1334f8f9df610da7c6c1b303621dd27c5c4f7093614f2169c2d301553e261d882de9f0f1bdc3bc4f858a8a16da7c1c34506c13e06271883e9eff01ac0f480dc9efb01540554f7b807211e42698f7980ea3dde75a80a09eeb1c043bc4e8b8f7a3a2a7b9c63b0cbd3dc63618f6f8dd61af2778c06b1de13db639187749ed70bbc7534f6981b614da7b3c1b50ee93d9607c805705a202aa7b1c3b10d960b7a1dfc3bf01b93d8617d81ed1dc93d7e0f68e349da3088414d8ed104893d76305851c9eb70fd42224f598dda037277cc1e900d63be27abc66908ad3d560fb80a11ea71e7c3e94f5186d61d227a7c50108b938d61848e349e9b140422d4f4b8c761afa7a4c7b70f413d1e241860b00f63d163f481f69e870fec7a0c50108a93cfe15a8f3d809a03d40554f3b8f8e062279cc4f51e513cde26980a09e6b19c468c4f3389ea1152798c60b03ed3cbe0aa87c30f153cb627a85369e570cec1c14f2987f61152793c3fb086d3c9601984389e4715f40aa4f21907e3a2a767c83f1d9d3c7e32782449e3b156c0974ebb82aa3aec0c44f1b87f6117278cc37b030d38ee71d82629e2f1e5403a4ed381d6120c7694f1587ea111a789c4f508b93c4636382d89e1f14b439642db8a06037216bc2db0ee20b5a786c0f701553c2e04f8f099e0a1e82783c79500f53c163ca80729e0703ec0554f0187f610ea77fc6c705b93bf604782b704421f9a77dc40107fe1d22774c1d3107d3b5e7448e909da71c44272851e9da31f6c3f54ecb820a14da762c51109a93af62a28eb7882a1572750cea1088d1f9e17287e68f1f038c3c7478580ce1e12721c0ed1dad38162718ebc86370b9c18d4afb81163ada427cafb1c09)) (q (ReplayFast.packedGroup 6 0xfdc26684b88a7f08b429f4f0b81c23c2a8a4c1cf1d163a4289ec04b08ee193c211512f8bbe0ec48a44f55841a0eac1f54f05811a04440e78e8c9b931d4c3af494f9b92253c2c589449b9316442c3896c85e719d417947e180823d52133c7e104cd33d630f877485970e2c1654177839203bc0ac40d58116024467a401b87661df200bc06902ee006c00b8cc08037006c093845f01aa031403580690a6e3c14311817a82ef05dc239846d08be0354062806f1b9237548af8f049e47075c7914177a25e44f4037817708be03540628dcb090a371c8afc6230a6d44be897913ca2bb38848add003086d456615e809ea2830c4c1f0511da28211e423f8df89e8b11fc63b417780de05dc6ac4d2d8aae10da28cc557025d05de0bb8519227a121400d80e900763d1469645198c061462696c06f00d634b20bbc17700de371a7a2c1c91e893c1600d81271a5701ac034817482ef3c140e4806b00de0734695801b00d2049c88e861902ed3c1622f80d5018a14dc89e801b01d200ec8ac8f050fa94566301913d22af03a40fb4223811e088c3c3515581c602827a4c041025d347e3db87ca997701040718f488037347c00d806f00d232ec65e513788d644da7a2cf4500e5453e15e80a2a28345046f04dbf8d92435a68fc01b1b7d326641c87c48be3203c40085f08037117c013801b086e01a48a7806f0ad2347c64c511d88be44728a9c46f08f6332a8a7c06f1b9201bc0348cbd198611bc6635139a29e44e289fd13f1bc6121c6f2513f88fa44fa8a8c46708e611c46f6514f88e211cc2368dfea29b18740be514b99ae118c66851498d961dd28a3ccd5199e119466e514587520b828a1c197069a0e5a8a0c4851bc932ee6638465197544fe23f8dfa9b7f01bc6df513d80de01a465e513b8e660d6a89cd139090612146fd51399bee121c6fc513788ca333289ac6390cc11e3e046878e9a3f347c2398d20a25f01bc6e4cdc9090e11c46e54dc99b9211cc6eb4dbf9b7e11fc2338dca9b7f36fc2398dc49a4f3db4142451988be1d940378069225e32f424191231b92146468f85690b611466037912f00d232f42418dc900d6349c28c845f0eca00ec08691350f263a0c09785570b6144d6034806f197a00ec03951338c5e1942898c7650b6144be236846b00d2331a896c3f909713b560e78ed4a25715142ae4f4981423d2409751298d8613127d4d03700e9005e0378069197a11ac6634007802e001c7d4511b874a446a893c6c90cbd449601f807508461e343c9512388da11e46df4fb99f720282890c6cd1c89447e36687749f570fd47d54ec39d860c5a88ec0d5018a14da88dc5db032e06f288cc06f00da1bc434051178bb61dd288ac06d00d60f3c1a68378a22701b4035834506e94446037806d221f18e433f510d8eae4082885c06d00d60f141bb47ab8f2e203c23687aa8f0b1e1413351098e861d1c119510787460e5a882c3f508c61112881c21f05e70bcc13351018a3a3c5e78b881e8adf008c013802d0066383c2b750ff89be133425c842121fb200c40c44579c7a115a87dc6410d8143e61fe84c2a1ef043c0c450f58b8e39da879c2f5077143be0e7811102a943b6205874897db17245cc4b89876206fc7d681151ced1ace27f86b30816131256ec7530eaa2fa45c48bd10bea1df43bc83b3079e1b4437d8add17da175c399872f070a1a8c0c084a90ba12e263a9875517d21ccc39890ef07660f3c56e8b890bc61ddc8768641070616dc14484a90d812e263bc86d10df62e22878c20321c52e265f68b890e5e4252877c7550e621d4c5f4877d0ef6178c37d90ed97da38745c443bb873e0eea875c6f10ef143a63a9875c9e27128c78984a6a1cf1064872c6330ca1438e2ef8628a1c30f143be50df8d22437632990db8e5e1d7a86cc1df207d3df63b8876f037e3df40de50d78c72197a86ac6310ca14016330865f00be4012869c63b053e1aea868c6d30c6e1a8a867c429086200d2866ccab1b06119c6c250cb9aee361c3508d9084bf024c04b86cd04be0b7a864c093012a08340dc50c7810e0a1a862cda31a1e0ae46da50c3847e0afa860c3b30ef542fe7b789d6a17b0af467b50bb8a221c5285cc099012a176c2e850b78a26183285ac21b07e142ce20d8650a16312cc6d050af88361572856c6c90ee942ae2598e06a1530eac04980950bc208340df50a78c821bec3604f6f8d863dba84dc5d72135429636186bca147167c2b550a184aa0b5a196c3a90126025c1969086a1330eac04980952131427e11f8e9aa13b18cc329509b813202542fa85d0a133177c10a81bea12f16444ac509589661a8a849c099012a176484650918c660a54847c4b30d5142362a585d2a117178c2dc50898a121c52843c6cb05b93ede2738fb69edf026404b8f6e9d6b00e403a8eb5108d42162c8855ea10724d42c8892ea10325342c88986a0ff024c04a85df041e06fa80ec3a9203941f62c8907b8a8a157a83cc0771d12054a83bc059015541d614a8382a0e708bc1188748a0e30ec4781506f820e14ea836c09109d220fa835c0f9059202aa834c10320cf077c06e50658206418e0f080dca0c3140c22d505f85ee0b1c82ec2270555416e68780411a41416634a869116dd415e345868f0d0e2da282ac5450b71414e3198654a0a340fc06e80950735413e18983dc9f4f) (ReplayFast.packedGroup 6 0x1a041c3471f8d921b2c046808b0122339c0478cf90ee2022438f8e1b06060e4406e81db118d001e05680b9016e0244045846d1e6a001a459c4c7098a152c1fe857090d721ac21f88758116023c67b486b90a6168449b853f0b7621d406d8303098a100c43548758a7e0ab401984c509fe13ec435c091011e1a044528386887f214c2d080250b76216421f886b10ea22cc07d876f01ee18a407c85bb10d6024404786c911fa36bc6d68d570c123f344cf48fd819214fc15682af044e23f2491c7350b7922ce2dd886b10b202ac02680ad000602d404680910116023c4598daf1a7e32cc0d08d5700e61e5c3eb81f70c12135a43fc1970ba110fe42985a1004a16ec42c876f1246032c07d80f5098e1314019802307fa102420185cf10d621fc0d1857110ea214c3648263087d248e2dd88590ede24dc83b80ab0042008c02680571246131406d84f309f60ab421f8874923b065c358c5cf0e8e0e6a21fc8590ede023404786c9087e1ac46988d671ac606843148d510c12267c20d89508d631284358891d082a2552358c23f0d6124de43585bb8116023c2dd492b811a023c7e84923804601547ff84c8913b1dbc447487f8192032c1568033098900962d088530116023c01285bb93a216ec36490091371009644e8025011e02446d04025913a214c2d0887f10d614fc01280c9055a0abc113833511fb1b243b8808d0122022c47e8ce719da0e44488c8c701fa0a0247ec0f50501009642985a110d614fc44e887f0d92003c05b8091011622cc06a802519fe23f41138263055a3464028805f0606325c6898d1b1f6619bc7434025811a022c0488ce703ce14fc06a871f05ee346468d82ad0cde009411883870f5a203247ec08b012233b40468ce703ce0354364877101123464140806911da346c395866f09ee0e1c340903f0922410446348ed8a0a0c0c06e48c78122022c6888cff19d60fb41ed88ed10c122ce29f80ab0042013402b82ad05ee0a0244ec5a110d602b4008800301720234048808b011e13f426284c70066008c1fe840b0806172444e8ce31a7634f40558f0301ea3504650846100ea1e444048447114b18dc354489d811a022c29f82ad01920c0c0558ce919ca338433a8683070d21fe42c887990d621d644186cf0122022c04782c309b21aa411a840f0c5e198a438c5011f7521ae36686cb1f9a26ea433c1410ae116ee4e886cb10fd1686429889d0b42219c04885bb10b21dbc0458fcf09ae21d428488a5042a18b2358c41b10d516863b7885310b222742dd86c50116024426c88671f9e21d426b85090a22168410d862d118e16ac48845a18122022c42c84d70a12136420788671f9e21d43b7808d011e168431685730356067c67386b119c516ee43385e310b20234048808b10e21b1c4598fcf09b216ec43a840f0836264c452901712b921c647e88670bc62164046809101163ff443c8fcf09b216ec43a840f083621c443585a1202d23f643388fc913b214c44e8867125623f647e86c70d8a248a495c86710b21dbc048808b1f9e135c43a85090c4a229436386c510ce21643b7809101163f3c26c84d710ea142431285a1118e3ff443549238116023c430900911e5245628484d6914b219c4528858918f106c46348ed847e23ca44ec85310ce216444e8fcf10e92276429876f113a22de10d8626913b219c42c85a1113a22dc46386c5114b22942d58922918f024404585ab118d21e645988790d8a21fa45bc8590122022c20d84d8913b022c047895d0d8e1b14435900912a916862c0886710b20244045859f0b4222dc36288ed113a24dc4958915127f1d543ae49378d261a4449548ed8122022c463c89d123922de048808b113a248a459c6cd0d8e26e243ac08b011e269c36386c510ea40244cf48a9824e0d7a447c59f0c49219e42c88670122023c7e686a70d521b4439a8779111e178c70e898b1f9e17d44cf488f8ef2178c3668e1d10e23f3c2fa887490cf024404786a70122022c047918305812166048808b011e223c36286cd0d9224f449f88670d4e1aa436887370ef60b041d9831311da41d442c488f926e402c43386c7111d224e1a68370911f3f3449e48598782231a429c8930122022c429888f10b2227445b48a58122022c44ec51109ad214e44980910116135c42988a9113a216445b80910116224c28988a509b2103c20d9181112d214e36288b31126216445b88530122022c04786a723071c4426b489d9142023404885bd0a8e22728c0c59f202d214e42988b710b31b0c36488b31f9a22a2429c85301120244045808f230222cc42c9183070e1a9c7e686a90da222a431787790d9a19f433d877b04de14fc28081ed01ba366c07c8cfca3074604459809121a12166045808f230622a43668858a3071a443b288bea303022c04786c710b30b0442c50178a96405a8bfc3c50ef51e9e3d3800300223e9a8bec37522f71d1433f51798c761b1433051778e8e0dd28bac3f508911e1627f83030d6e1c22003c0070f0945ce6e88ddb0d42368a8b8c41b20a545be2ee856ca2db1a4c3468697183145ae07c82d1066d44e631c867a9c9f44e47274843a272336c4218cdca2d32f1420d8b9aa2cf1a14349869116e1415e5b5905716c93c2e01c8f0aa1eb048c87a4e3580d203d471a51658a96173a8b1c645006945862c8875ca2bf))) (q (q (ReplayFast.packedGroup 6 0x16145ee5251975a162459f4e678bc2050473390770381493e2c58a56a49b131c8dec4fd2379492e31b86d30d49492634b8a5ea48f2ab434b8a60a48b0e5c1cc80972481490e04a8097073149061a98355006948fe04a8093038148f631f8232a34f0e941a691a6a4771cdc3524e618732025c730523987820faa91bc2f7055948d612d86629cc30f04730839924670c0c3bd52318c0214143bd51a7879e469c1ca522f825e3a140fb522d8e8e0f3c1b950ad8e9a42b2915c3fd098948a62f081410b4a15ca913c2710c7219f28dbc755236d489619c8358a38347041ac5223824e358a910c273243f19fc33e921d8a06115290dc09b058148660c09217869a0f3c1cb5215869a0f3c1ca521386261c62908c6390cc5483e15e835ea41b0ff42644c1b98361a4434b8b669837306c34a8b72a417092c70750df847e437a904c5810ec5481e3aa875ea40b169c3b343898d960e228c0c4f32301480e191827ca4031dbc39251ff8c6e30628fec2790d0147ee3228748a3f3381c5f251f78d0e1d72433c5e110cd47d6093913aa3e7120423d846f1bc147c63a28394a3df16345ea51ed881e15c244ec52d113947ae31f824b0cc144ee89d8760a3d318fc1278660a3cf103c82951e589fe1dfa1e5c34d07960e528c9d19307b9478e2d2856ca3c317642a591df80be016c2b851dd8b162ea28edc6c91f3947663648724a3af0d341ce51d58a8e2eb28e9c4170ca147462a291cf8a862f4a408c837102147362c0855ca397083c87151c989e6131a8e3c05f0875471620a858f2255224e1388892a38708fc70651c186720e528dfc73d0cf5466e3a2867a858b0b1426b919b0d4546f627f87789fc33f843bc51bb8a5a3e7a8dcc41b19ed46de2c68760a36b16bc3b351b387a61df28d8c591152d46be1d98e70a35b41645d94eb99d721cb28d5c2350cc12d0e2c385931685463631c918ca3530cd406e51a78a7e224a8d2c35f06b61ce439985610c9e1d7a770c3351dc1468e34a90e6a343161c53f519f847e0d622d4c5a90ecd467636886a2a3371b44284830b0e55466620d8fc309b20aec8b8491d8bb60e9448e50ed881243b28cbc52d0e49389e1cf834d1c4d4656093895885ff0bfc156519386160b628c8c591231f1d4c3b050e98d0e43a28c6c2710cfd462e1949136a313142431251878da246161d9877ea3070ecc1ee51819f3a13128afc4f309fe1ca28acc4f309894556284872ca2a30f3c3be4cf799ee15828a7c41b0ac541068208c0aa293150c857513f880613ec262513784aa0b626abc3fd1aad264e3688e7e92bb264c7e0895ca20716343ae4e178752385a880c6910d262dd287fc5a30c4d24a62ca858d17b1005e00b892891cf005c47350f5824e3932879c5870b222f52869c5090e35428e1388370a0d307bc1ef50598b162e92820c58317c940ee0ff80dca03f09c4340501b879e1e02265c4ff0606132a491c9230d513e762058f9c85ff0bdc17f4e058462381280bc6d12181132e15980330995402e2c3859316913ff62c38bd89fcf161c2c98b4a9f4b16442c98b609f3b0ff432f4f7b87821df27a4c5911e8f1a443b14f37a2761d7a79ac6310d0a1942747c5450ac1393e2c585951661210e72788429d0f1d2c3ba4e818a863fa272fc7551cdd38d63ab873a9c2f0c941704e05844e19826d7c5871fa9368613086648e6b1cd42ae4d6783b603726b1c23506bd355e12a86649aa309543334d418b1e16445b54d3d8832414a69dc2550cc134c612a82e09a2f05e424c81749a2716040bc490f802e243a17fc3030e4d08b611682ff0565344619283a907d133fe2c785910b062d32626c3290e59312e6268c910c12322a624cc490c0a182c6254cf78e720d6a646c5910b062a22624cc490c123232676c58f0b222992675c0ed22012e262ef8b8899d3038c7ce4ce583a23a3a670c0ed1e8d1f9e04787e6992f03a48a44afb8d0e37224e8c0ef22b11f8607187e08f5703b43d549bb87ee43fa4cfc0931c6925560878f488447010c8a7406580ca088a4a8c473226d24de8a8913e922b03ec81d49118d0e416247ec0e71e6d231e17d90689107010404f487f81ce3dea43cc0f11c090c6e077831a90d700e457d48598bba428a429c5db10fd212626f915e908f0ebc80d47e38082455238fc6c721a516ee342901e85a703ec16945a181c2211a21fc39f1c4d0b2e3628fe68587079c87a425f86020b2a06ac3ad04bd02e609f8362816b1ad472f401185fe385a003c0070d86168436289bb10a61b1c441823f0021009602b82628023022c04782c31105001e2d0885310b216ec43c843f011a022c048886b19ce023c67c80250d9614fc06a800701b60abc1c8877f0122022c37985031a320e1c3388d14800f10fc435808b0122214c42c8011122a001a008c08b087e023c048886b19f21b2c29f86c9011a339c429877101920ab41578227072233b419a8910800f022c0488d17000e3454365808f19f2214c0088ced044e0ab418182f70e550046037808b011e024467c86cb0a7e03540468ce7016a1c7c68d8d190e5619bc17b880d22060abc0f287e306f634443fd90f2800f022c047809119f21b2c29f80d50d92214c0568011017202d405b8441000e33b411382ad04c60c0c0288fa5192e3a04424400788820354048808b000e325c034871f1f4a) (ReplayFast.packedGroup 6 0x17844e251e38d6e13124d7c389234d26862f0814123c5267607481f50fd201d24b6c4671bd5009e4b6802722fa26824a7cd85123715f46c640278eca26bc3aa875f0eca26bc347891b0d0e26743348fd500d2009c2c0894f085a3c4a8bec06f00da01ac8be53ab8dd60b2a7efc3a31fbd47c645682a523e122b636388aca75310b486b5385929e258c2c189ae93a301044e84d998d863662985c3af1f05263e1d3898ea603176c98044cb8d6e132a6a8c6cd1aa1267e0f6899e84470394111488381c6220a8f4c5db2615404e36691e89d43176480947af80c61eba179c6751d420bca7d3c1c9268d212e23c803f00e91eae3d5846d0f86212c00a80051f4d3b560468ed4a41f483c1f04e618bae4e12195c3c107da0cac73053a78ef24e96184877ca747095489a4361875a0d829d0c7070ef54e7e137867ca73b1b249cdd2bf1ce94e6632f91eb219d4e5e1d68774a72b017421b53938bf618a29c8c1051d514e3e21684a6a71b168c8b74fd78dee3f5a9c5c3e927130bf4832538787920f1c06e53858bea18a291cc39f247148d61a8834f222218e422790cf246a4c929c1c05900ba06e29c0c6bb00221a0a9bfc0950132174a8a3c937228d4df60ad8374a6f70d7c9bcc56311314dde19186f50e554dd6138921ea6e718f4215865ea6e305cc0e1536f8cce198431e8436a6db1b242198cfea6d70ddc13a866126d31d141b9536784d208ca9b2c7c90f254d8e1d582151f594d860b88284a6bf0204142535d8a96153c73b535b8bc2050491f535983be06e257bc141041e168c31381b9058615b257acaf50b0e164c57b53579ae2343c15d8da2a6930e9498d50bd856e0f726ccc6e90d75365604a8097073535ae36486609acb365485e8d5e9a0302649a44cfb83da0e5a677ccef1b32340415d8d6a99df33bc15b82bd19f533be67782b91ac94c2e0ca930aa6ab0bdc17e86baa6a70bdc155535180be197a47ec04511f90ac611382b0a69f0a5415f534d83ca39da9a5c2951fa14d261fe8034a68f04340aa534586020aca997d32f13d14d0e350829a8813102426153419d362b9299fc1a1034605fa99dc5db0aa6065499d933da4d6174a99dc5db261e173c26281951c79473e8ea91cf17614ce60c885cea2bf457c26353278e5a4c9c3935337a64a1d2299ac03b00e94cce19d9074a6630dd408f8748a65f292414a8aaea65b11ac2428cbca6570d241a58034a64b0d3c992532980b23c0a993c4f90a6d4c961a88034a64713dc29b53219c0a0aca98fc18d026607fc0dc531d8bc2383c01a813b0ad94c6e2ef8774a633070c0e081ff1ced4c5e3a38370a62b083c31547a780ce1e9a989c77703d60dda08bc11702321d2281dc20b20754c460df816f03814c3e2ed85cc9a7718ec3638d3aa61b080c06e80a717114c2e2a985ce877f0ec431d86c7054a1aec1df81970bb61ac43bb83989aaf39ec3e843bf854a18ec36386bf0d7613fc6ab84c2877b0ef41df4e458d8e177c72253098762029c19582dca60f154426253058a021292805d00b0b26161c4fb500b942e16344fa4b05a0162cec2c68ba895eb2bd42c68b0497432e842c9858716812e865d0858d16654c0e343869115514c060cb85d2a5ff28e411f8aaaa5fb09a41ba52fb841e18b297cc6250c5a17e410152f787f6116297ac68918454bce3a392eca5e303a403a52e388364b8a977c5ab1fe14bb62fa8fc4a5d7021c974c5ab094d4b9e1d292e587a6063c1cb52e388322cba96ec41b25b94b861e892df8df21dea96ec41916453f862ef8fe0a3ab15148ea523387a248cc1ca52db8bc215b296cc6370d4941668799058a5af049c2b652d5881e13528b1c64322c54b4e11f8652a5a3065c1cb52cfa5423aca966c7650b16323453852cb8b1616445d05299847e0d7c1ac81270e6e4a642b852c9881e48a2963c24904ae00d2227c2710c86113c33f52c586120c143404bb3976636bc5ea52c39d5e1472960c5911c1a44ac3278762a57f1bc487587271ec21c9295ec8150f39141e3828506a577178c95cc6d10f014ade14492b58da21a92959c3cf1ce94ac620d8a6ea55f0cd4298872aa55b45245c752ab8836106459652a98836106459252a7881e18bc32a52a585120afa400c0c1100217b2918d2310ef94a8e11f85baa54306040de529f8b0645228ccc4b323314a762898612a5370ecc8275299881e195294bc6330d494a563bd92938a0a1df2948c4fd0c010b6e03782daa51f00cc2aa508d8bc2065c846528d8c0a1352945c72d04f61282944c41b21c94a1e2218dfaa50b141430052838da2484a940c4fd098d49fe12c8662a4fb3a0c405527b89320a0a93ccf0d24ef01640e051a98e5a3ae437b91a8a4eb144c38c5273a19e197a938c4b321a149be189871686230c4418680c0a4db46ac7014e6187823982935c4fd098949a60cb83a5242d395e20a8e56a4cf1bdc2948724a4cb089c91b5263a42e06042dc85e322a149863649134970b161c5c2525f8d92199a5bcc58b16f149762f185b6a4b7163c75b4f0d837a3c340e052598a8a384a92bc021006610da928c7610e621572727c4b309a933fe12d866699db33b45328a9d0b1e29ea676ccff19da165452a4cff94b6164c5394b43968633fc7279250a4a749041ca4b43a4ae2d0c929525797462eec2c68b34a4ab1154340525396c6)) (q (ReplayFast.packedGroup 6 0x2546498ca7291a523c652549786fe4a5aa49c765139d32b604b8cac9947328c800c2710cfe33163a28370997f0e7c1cc4361868a033c061827106c20cdc1424ca39e4a1d944eb8099012e32b465f8ca30d423322651c099197e0254651876513861ddc37889db0d2624b4a498cc513350e8604b809507424002a4ac88513a60a5446e549381320254a4985d09e4b1904792549381a2030c016801d0bae424c29d843d094152462598942a91f13444a1548d805a00744a1843d0966424c4cd425184a24c2aa45c09701323d2a6d0c6cd08663682900d2010c492a8e6188aa319154ac69588a7aa60711b423c9302a8f71da43965303a8f63202551c46d19012a7e9818a9f0d162a8aa44c5c91c5d521e39b8358a90b202441354839dde112aa40c0791db33b649e7547f81f651f62798538a8f731f402f9464a8f311f463e54778e9e1d3421a4c89886a31da624ced900f1311e2c08c491912311aa3ac6030a7551ce40487fe9913181c3058c889f73039c9e784cf1f7151c60ea9346909703b4425546f805a1172a36c61d094951ae2678cea84df09bc63754698a66517aa33c0531e0151963a6874f1e0138de06c876909ee38daa17cb370d222cf29cfc74d0e961d3c9cdcbc117921a145e25391846a3a6a37ac74d0e9e1bd45edc68b0d222ef237ac74d0e9e1bce5df8687178509be2c081270e9a1cf43a586f313062f944bf86f5010e05fc0ff8bdb17e21a145f5826f2076114425293910cf509be39e874104de19f4184837097b71d2c043817f12fe260c3b48bdb20763ae619186f90e4d2f6e3b485290e4a140c25246f58e9625fc3a68be5130616043b5873d0e9e2d0c5a6820f0d121a4c313862d285e2fac5f881e71f8e09bc37a867c8de71604093876b0eda1d2c3a7939b0ab6164c3798b43041e070c316809b0a12136c59046f3824e1604379808702fe1d349cd859117b61a4410790f297b7083c5ed46f3a7361644a32820f0e9a1cf45ea8971004e1a1c0ff820b17ae1bcc2948eb9273e0372a32c581024e3fca9cdc74d0e9e2e94348868717562e9c3a78949128a1da49cd4ff58ed61da42968f0f1fea3fc2a31c5310e593b6e3b5876d1db53ae637a93908de71da475c87250de640eaa30c76b0a5e517e10c862ca78f01249e34b5fa6fe1802494cb5f12523042a2ed0e1271245fa9c5c6c923b250e4393523987824a543be877b073e4e2c91c53eb8da64fac868545b8c821bec35d54598da24a5aa2bc0a705c151563a783b11f2d514e14a8e02a8a31714300544f84e24f9637d93e49f970ea41e28fcaa89b0f041f44893879e224aa25c23f21b9512636887149e4b1bec33d402180423c9275fc0eb1d7d451612a86cd2289511e12a94458d9a19829c4c505271133ee0f38cfa993f018464f544393c6291414a8aa6a8830bbc17582e51afd327e0318067193d50fe30481faa87b018407582e5018150ee3b78771037d50e63bc8f610ef550de2d18572a45f04340e4922ea7c717849f150fd87ee12ec87e8422a86b015c78153a38d9a4e8a6ccc6411b31046608a81190b9d50ce2f08570a8631ba47d8542f8eda1dac0de542d8ea21d22a15c0e100e94a4e9498708a8530c0c159542789ea116aa12c27104fd508e9c3877ca84318940828626a83f1a44872541d9386222411f88c09ea7038c3f18f5303f91fce0fd87d70fe5506e01c809e9dcb18ec3628ee4a83304440c44ee5a6aa3b92a0bc3ab037d505683982aaa82713f42e490f8998b16d4662541189fa43e24cec1c91339503e8398e5aa81b041c29c4f3989123ce2a05c3f909ce111aa04c03900e9501e06380d90a715016279922aa80717742d1862ca803023c0468ce2a7ff1f243e953fd8cb64fe29dfc1631a39201e40387a49e6303c4798520b89f6100c22e4f5d88d23d727fcc3fd24d53bbe40886e09d8713c4272860c94271b247fc42678d8a4efa032c06504cd283e2eb85f50b9d28260758ec300e921963b28a1510ca3f545044a0b8de219ea434c05f1dde098a432ca090eca28542c38a070b16282c2ee858d13e61604432886927fa284c348868b141a283c31c842d1fee198c72c814524154ff6043852d1fe24ba431284a5040e086428080dd26ee3c6a9fdc4df0a3d4fe602f8262a7ef1244142488f8bba14b44474ead868a0e9c73583c51d5a0dca974c52d25d14fd60a68362a7e71d0c2e785d3081649aa9f8c4fd09854fbe0a69002a7db17b40c487c910654fae2668714a7d316047a353e784e24f96320867ca7c7383c2b553e185123caa9efc3c307dd08f611e8e9aa7bb017c680401b80360f7a9edc5b51a694f6633a866f1b953b7e0798edea7af0fdc025878a9cf3018473c53658076043c074818926ca01d289ec4cd22794f560eb8577268d4f4e2769104a7a313842bc910482631efc74181309dc7040403481ed1dc54f3e27383f908894f362448f42a797043c0e381889ef311f42688f7884630abc15582310d714f2630381cd22ad1ed601d87b4a78f0fd423193c58ab610829e1c49b02024f0630c9322a77f18ec35d53bd8dd61c9a9ddc5e52773144c30853b78dd61aea8b2c5d922c94ed6036806905054ece1318280a7630ed41ee53af8c8222b2482c765120915fe07983e08a9304342a4857e872f065c179c3a5072d087e277821f05e54eb625486b8938b) (q (ReplayFast.packedGroup 6 0x26404a820f035e05044a685d30a82035495a81ef28de4ecc72f8fe912a535864b881ef024e035410781af041a05040d6948d129a42e42f192b51ede42b48d3860f1ac221da4a6d08112b22532a46cd65193242b44ed49879c9a23424b8d11d130e426c84981ef01aa42e42f192b50c1e3f544b8546f9356397c4bd53b392e24a7449852b5a56a161c2c88970a56b25242c58952a31b035434a86971379453e06a89270d22247a505c7431415261e88e80d5041e261a8a2c5a5085a35e429d84a6a23b024c04a81b8930f261c72f896aa1f71a3c48c50bf8b0e227a65bc329196d42862c38978a10f0074015832d0666098ca12501581aa25cc3438976a00321b46d7886e9f23026404b809507320e743b987470ba53d8e216921092af03544b0869112ad284e06a8a13137a1a2c4db4a1394260352782ce27116a424444a4e2781aa025ca458d9911561a1c45743a7874e39aa6fec0d50d0e26444e3893b11b2424443e4db98b3e3fc26dbcca3119536ae216901510b1367e3b7842d01a2030c016853b21ae117424e4d9da27603526bdc0d5132a1a444c64d798bba167c7fb4d658126025c7b149db803a00ac4ed4d6181aa351444688ab07be1a1c1d98e75115d35161ad833b06be08fc46a4cb981aa23d434889009943035446a869111b9284e343869113950eee06a86950d0e248206ac0d5142626cc1dd90931336250c65089d70966381c4c149db8652098a1ddca1301aa0eec4b28ca11972276a692c5e50c19276e4eb80d1005a11744a189b301a2030c04c809521d6276c29d85131a4a266c2ea85d1130615043b785830aba103c20d90d71385349604c84b31bfa17944c14cb987760344016845d0bc6284c4b280d513660eec65c8d450de234926a2c5e313663414692c9db1306250c2c190b69a0b36fc36493cd0e4932e6509896501aa26cc4e189830b06150c2ae841b12853286509948b1ede270c4ed86851942273a509c3bb01a200b48da84548b53226444a914f115503561dd80d1005a03542d4845481ab284c06a8943012e36644eb909b133643ac2f18cb59dce260a658c6cb195f0ca43934cad81a200b437887250a5a115206ad099195a0ecc5098ca113ae24244ed80cf0186026404b8ca311ca32c4657909b1336250c4c1854701aa32ce3bc8ca58bc6387206ac6d101aa39fc4e140d581aa3292658d09b1336284c650949113ad32b65098ca113ae1df42f18cac995f222419b8313052a365a656c9832136266c2a38e1d1285328637d868894270eec068946e8ffb0d1412c8f90877702e41dd46898132025c87d43bb8eca1ff448483bb078a40021ddc6890eca328444480970ffa24241dd88e500e2007401589cf195a0ccc14382632916284c4eb86d1194f18dc6534cad8eca273c6508889012e1ff448483bb11ca276c34289c32916275c654c6370da6329e14a86a499431a243b287fd121201c40498325065a451414289db138609c434289ce8ffb1d944608093012e329c3fe8d7f0652328447247fd8d1201c400e802b0ffa09c4887826305051ff63b289cf0ffa1d94653801d0056270ca0e8263217e1d9444480971946239414a8d610cda4a5a3fec7651112192ca4589d719520c2c6598ca70e161a2404b82c10ffa11cc6cf47fd80721a74a1587fd0f3532a63b289cf2916275c31b8ca70d92328c4728295256a1c9a653c3d90d121d94030807101a2033c06180990126025c04a89db194e222419b83131952273c34289c32916275c38486d31b7236dc6ce8d451a0a32bc27383f9052a0a3c14980e100723c144728d2506de475a654c01d005609c488793b2994f1d944ed83d9194e270c34289cf04e245ec65483b306e132a63b28d7f194a2392653d0a1196d32964608093012e0f7474d830b046a0b5a650d39105ad32660498097210d3256239911c8d131d943444857869a3652344c68910ae32dc6b2948b012e275c4e78889192a328c47282951af132563448857196e2224a4589d71946239414a8cad0126025c65348579aca1a24a4580d1019e025c04a88570eca389c199832513ae273c472870913b6222414a86d3197236ac13c86711af5215e6b286892916025c04a876510ae275c4e7890921421c2c364832911125234330918d0e8a0e6c4728295194a325413c8d78992b024c0448097012a32a46508c95196219b42738cb91f4632d464c846b01ce133c1db83b51d9d523634487651aca42841948889139e522c4eb809704ea09ec6548295194623928c6c7730d121d946b290a106522224a4589d70d92273c330874326fe266c4a184b3194a32ce14a91a711c9329604c8097196609e465250a1819e030c0498097066e369e36682551f1135fe04b8095069a392a6bccd770ce2367a6b2d18d0d1132a66588671195132f63648726996f024c04b90a0995f35fc3388db69927175c2e946898d12324a653c2771ac91a263b289c30d12273c13886810de2276c3498ca68d13270c3448ca7810e24b2652c099012e369c3388d789947025c04a8ca29927025c04a8c9319470f3c8eb4c93994632f404b94930ce219b43b289c311ca1a144ed8f6f13ae324ca4b8ca5193232a2652c093012e0a5444486cb19370ca41d882dc9933026404b8cb3195e32e4273836f0eee326c65b8111039e15f42da85f319323c8a649c0990126) (ReplayFast.packedGroup 6 0x115e07d93228777193c59b435d8d864d54377872686871e843e08e90867f11b42308cd0858b11dc6fb40cfa00a10d204ec5c128210196067833f013a14b4032836101a200b42d5808708ba129206ac63721290276067806506ba522c196809d138e269449d84b31c0e25da04ec0cf00ca0cb406a8cb7067e027443b83bb232221b204ec0d5019e01941ae948b08ae02744d48953126a18dc25985450d521a8c70e82950da2178c80d88d2813b1ff404e840f231e522c841859112be18dc25986a309aa1b4428491d8813b1b24a4591270cce18bc11a809d231e3a6c2c88db6813b1d4c04488b510a2225444c84b3114a15142c892590d460b1414a8293051e38742af873b021e074c36d809d06861ea222bc0cf00ca0cfc19683bb810e00b421685a51e250cfe0678065196e522c1ae80d101860cfc431892507760cb44908637121614dc259919d23b10eee1ae80cf00ca522c492890b09660d8449088a5052a328c46243618d920eea19fc0cf00ca1b2419f8361077718e43788cad0cf50d8619f80d50d1e0194a45835d013200b4014801d0056115c4e3893b09660eec26a848108d644ac1b043bb86ba035434780652916271c259809908f6119420a83619bea168c4ad433f81aa1a3c067806529160d7406880c3013200b4014801d005614dc1968457138e269449d84b30a1e13542328df2865b18e437890eb1a0a19ea032c01d0056221419f835704c60d8403280d50d2a1a1c19688f911d60e9e0438d60867f019406a83610d2a033c19f83bb11d622441d3898f066609c40b68284867f019444280cf003a00ac04380b904c62234199828680cb03540678361110a0d74455806510de0cfc436885b258221dc1afc5df041e4bba19fc06510de021c45580d506ba033c1b0833f1c4e22d444c919911290cfe8e1823f06b21cdc32a840f25d24ad2032c01d00562214455826301aa0d7406783610d2a1a1c04c80970776218c4488d99047e24941ac835f20a609c419e833f009235746af8d6f05d612dc032486f915603541b088850126007404a85e102823c340dc83a5041e229c43788d51cbe2332437ce5f10dd23561ae80cf06c2427c78248a7914e21dc84f88d29197151c84548ab868a0e84067835d1ede22ac043888506c216cc6fe827106e222e68d7828491570e8406a888506c21a5406780d1005a025c1dd8863118a36644928295252e1b441389254910b033c3658093012e326a2d4c14d0b51215e74d88d886c3033c0498097017222ac1b0832919320b5c1d182351d3623521b0c87b003a00ac05c826311560cb447a80d506c2021c141828704e20c2c4db8097012a0f841ee918f03de0ecc2c091d702fe049c6a2436181aa247c8db8972865b02e4067801d00560cb41998263050e021c84383ba819f215c509918d229e021c067836110ae033c06a88b90d220e9c0a389571b5e25ca067c857231a453c0438a13019e32e4138801d00562212067c85701aa22e434888ab231a453c0438a13019e030c00e802b07b2232c131833704e20a02465c857231a453c0438a131fd2215c04b80951d3632841ac83391c9522e646580b91171232e42b89bd01aa024c04a88cb0372083ca3748cb90ae03540938141234a255a442c28505060c94131485786ba035406780c30132024c04b948b120225c4497885712c2274c44285450966469ca4a8cf9017222e446582bd1b2e0cdc8649099024e42144d548cb92e2215ca4591a71d36237242bcca306ba03544b8892f10ae12cc48088cb124e236c185897b052a4d3c70a86a9046a1c3431792d50cc525ee436854524ba438246dc0d50d161a5c46d829510c621f4043893184e20a12493c0d5120225c449788571196033c061833711b60a544ca48db86ba12cc04c80971c2a1c3c6cb48cb919636bc4664857a916249c1ae890112be035442b840f214244aa42bd48b0c7249fc86b9211116a1dc411a8e9b10ae236a497c0d5120224bc6d7893092e3024c04b8da6924f03544e9868b138d24064808927215223ac4a6c42d2451240649380d50d2e42a448049278282024c04a8971130e25340dc81ef12f64504493497b92f603524c3c0d5130e249c34593a31241261e06a868f0d2e4e8c4e5497b8d2e46dc4bd49718b4a35e46cf8ff6929b035406880c3110a1a5c4318087228916a61d785e1247d0d7605c8099012602544b88127129a0d74a1d89870bb606fc2e983a50e8616a406a89911ac6393446585871199358e85f8898932303546ce88b926f21a44207865f115516a604a80990bb6174c3a18093037e0e94a1d812701aa26442d486f104e219f24cad00101a9264600e8093012a176c04c85d30e8650ec093802d081e10f49ca8661046a4dec2c08ff1256916a606a865f202a0eec04392e9256a16a47268e5f11a50eee06a83bb123e1a3c4db498792e2049c4518d63114625c4093835f012a2534049943b130e03546bd8995226a1a2c4c84987914625c40938d6510e608fc4c6948b234e261a1aec971024e035484988a306ba263434a868712322644043835f1fd308d46b0c27105050d768498971024e228c1ae8d630d92424c06a92610cce264421690fa86bb424c06a8097012a35ec4ca86970d1624644c885a5085a18e472c865f24221d1c3b8823507360d7419d88d0929b35844b8812701aa))))) (q (q (q (ReplayFast.packedGroup 6 0x22d406e8a850eaa38440428fe30ec229dc2c0938e9bef151483d85b9154f049c950489d955a38a4348889c916f177c45b45ad8e9a447a00dc01b0b5a2a1400d8755040e2ab42c085ab1ce62982535c4f91b31006e00d862b0ece2abc3be8207155a142445888b507aa0f5c3bc8e110da2491c38a489da7462a8200dc1ef0436006c527420794d6081c3b38aae840f29ac6fb90eb154e081c530889d0d1e189454294270b1a4a1a535ca6b040e29842d18a851cae29da547c5431d6d16b62d68aae913b081c53085dd0bae29dc5358a8f0b263af2103cdf70a5a081c3b786c9113a18945508a6b14ee2a142c09148840f16ac2968df7116222d43158f0f0e4a040c1038fd68a5f1dbc2d5862d0c4e14bc2f185f5151e2a142a385b903023df280cc74f203137de2fd8df70a6622c445a8fc71fae440e1ea877a9bef37dc3928df7116222d42fd91a88fe703bc3f94df79bee2a143648aa10ede409c557875525de298434a91029bef17ec3b788b1116a186c6fb86f91c9537de10d81ef0ef60ecc1ef8a4e99ab33546fb51078d9a0ea41929136a1f7508429c8624938f13e44e350c98df63ec436086c7002119163208645056542fe3118ecaa15335dc1bf8d80a14318c4859509587d21df2845c3c107d23dea844c5130e350fc610b83f0996f1b1465b49678766259a843c39f28994216270851ea1071d945124807808a108440380a08ca7521c3295081998a19f2836c5e1038606e41d2935c8fe71fcc18d4b81a5562cf420b8b8087e30cc41f847ab89c21eaa833c1c903ed418e3a28351069e433c89343eb8bf21c143bc43e987d60fa49c4877a94bb101c22a414994ba294c20d8a548273052409c9162a0af1bac8bf482781fa4362059c597104e20ac40487d5088a02fc05981f6a09713b43038575088a52142cb503590161e4c22280b300e9405627984c2a00b11f43f4d3c90fd24bc2742cf311d0a3c72800c10f0f693fc6274904a9fd306fc02a81bc9fcb101c22c4c1789fe43e2488c91122da3f9434a868f182d3f968b68fe5183d17de2fb88d89fcb192c8b692f49f071b2c7be4f5987220b0a6dec1ed1ce933fe36382a507460b7a5e7c5130e29132620584c897971bac3bd4b098a9a4dd24c4d39923d621548678cfe86cb1bbc7ac4143868a050c1b2496b91721d545e5496785120e0a45cc75513121dec3a98bcf0ef217ec1e28b0904e225ac4b385f907aa037404088b89ad30c9c1404d03876206f25bdc6610ee23e0a4fccdbd1b460dfc6a349898eaa26244fc86f11a062f2c36887070e0a2dec3aa896712d62d047f2877707ae03747088d689fcb1df42fd875512ce25ac06e80830e2e0c2c4984d6984323e7a5bdcd690bba1b4438a851116f6164c3b14395874a0e526b4c6d121121c1438387551ad217ec4b3896b01ba1d8c2c0945e9ad3482431249f98eaa1d4c5e749898eaa1d4c4c48d030de22f3a4c4cd690eaa1d4c5e78bcb0d2226244fc8f978bf60f5c3be4989a22226224fcc7050e0e1a5c34880650eaa27e43bb8bcd168248d485149f98efa0ecc399915121e238445aa8abf16a24e8c83a89f89ad31d543a986fb179d340e56e8bf499fb026427e906299e335a46818cf1056e33f27c0c1e725213c561a690389e0b1d1c1b94ebb87563f9266ac8db08f2335275ac08b05ca0ae43f24ea98d9614e2725c8c528d20372714caa70d162ab26b0c06d1ac1389e3a893969bfb1b3433249c9875e27226fac7b7025d37ce2c089c49b6f1b1415490cf1ee5369e0888eba9b3f161c8a4425d8d8e0a9435f414f84ba053c1b34d9d874a1d3c7cb4d9b89c6076441f4d998612419a6a2c0ef1a8935b61d583ec9ad335a46cd82bb1ad935a615e82b91ad1365e0f293589af70bf439083369af303c47c04911a0ae24448b38b769adf01646804c9b8c36326a6b0c2251269357e22f8e3891ab00fc23c88d485b70bf416d4d4585d23a9a682c4ff05fa256a65cc4e108c23c5265bc63b0cc932b6239902e994307348364a13820e284a64dc4fd2911326627e85c90985320e35b9428873b441c29f839c98af1ad43a4495f839a257a62ac675088d284e17e8ea893b70bbc9a149d3892638e24e5c4611eb5271e390853c937b41cc15945f18aea17c49e949b78bba15c24d5c48f1c7126a633684731892112a4d2c0ed1cf12656281845c9323040c778455580da0db43a48efb023e383c2aa498f89be261e1fb84ba92f70c1c281870892e31c4c446496187ee44f24afc4e31c51256e03480ff01b9255e0e582e7107d254e04782ed1d4d24ee2018e1e926b3bec81a492f81da01d2493c0f30e26148a2e1c30309fe1adc3c284c5098e00cc2e182b307120ab2490c15d06e5240641b8822862b0c543f9c3db03961fca1c5c38b0762396a47cc2d1265123d61d880a7038523ae06e8fd71f0e13dc39448dd866a1cb4080828691b7236c667846d1bd1236e230846719b123662ed933891ab03b478b888c91a70fd48174157839215e40ab48cd89c2182c2348522918b17e47c348ab80be10f2453c0e11d69225602c874d0e9e225244cc4cd111a1a8440e8817097522561fe843c911b13349fd488593b60b7a43bc0ed09063c5c291486f90de19bc3388c8290df315c3368c5490b73abc28f485180b2519236dcaa308d6121461645c1802a111225bc2070c4d) (ReplayFast.packedGroup 6 0x393447040d380de1d9437480d3117a226c0358069027e41a40ba489b80da01ac1d983768dd3005c44d80270b561ba244dc59101a6444c7ea889a81a701bc069806b00d2049c0ba81ef00da031242fc1cd03ed034e00b876501a6217c84b80270dd301ac03486e890bf01bc3b2801701a6155c22f806b00d225fc0be817b03de06ac107938519863434907886a8dd3083c0be40d38b0225644bf85ab2046009a062c8d706ed005e3b2801700d601b41bb83b303de0f7c0374017802e01ac0348d2b02fa03140a0890e818b16048ca406f80de23fc8be88f701a603140368069276a0a1411a833704aa16ec478406fa76a08d4473885f11ee4ed4036806f0d021ba447d8069120a0a1412c872111e2479c250490591ce217c47b93b500da01bc3408069050a1c8419484a1045619fa461c6cb1c4d217e653890500da01a4a00868705060a14478823506160ca4461885ea803329c037806d0d5d230e15f828904ce469c47d934f1185329e0368069050a0ca442f86d1222a1bac4618ca711f54ff63698714a7f710b47b94db98bba36e2154c2a9073549de02e9276a4871b1c7f587410ee90e4e3a483932829422e1cf83c12486422a9eccb630d26304a9e9c5fd22c925b69c39094867f0cfc66d896d1bf1448e034806b02f5287650e858d13f5335e35c86bf060650520a2c30102890cfe891833f19ad3bf62f085729cd33bf438a45678e9e045c2b38e68a2030f3c5e545a1899e168260dcc1b183a44046124d67812a359a312c76b0c494ede2d88b431bad4ece1fd848d01961152162c465058937ee6f68dfb08c237fa2aac36d26ce1552673c08b0122339a9cfc5c509fa1022480d35312021b929ccc4ef08951b9627282e90e221b92757c4df099e147475780a2a72f1b2c787538f9c1e15c29bdc41b09b53a9603384ef1d494de62ad904a884b156c0248424a6cf1d249acc55326b14d9610785df1a054d662a8803486330f6c18c535389ca1c44291534382060f9419b533b8efa189c5358624a56f1dc41e79215256e1dea949d2930ef54ce612e84ff11591ca62998728a66317d43bc4bb99772304c5f8858317914bee363864905461aea66fc075232200ec66f52f587460a9477f52ef802239f41b851e389fe478a4b8c0f308ee25c2476c09711d93ba60468ee8a5d315dc87752d58192036c8154b7f96522dfc20c8b929dfb1334351482780a610f2357cddb27b2363a2e7c0e51df9013e07e80690302176c41392d525d202646cc86af0b9e1d0c02746af8302209c97480990982171497787450e7a1abc32485db00d206043ba8167035a049403e8034a5df060403480fd104e4ba42ed92d501323664027c04f0d754ba62ed85d10ba61d0c3bb86c0a5ab034425f85d10ba63d7c3a186c0904f176c07e8069012e209c25f85d10ba63d7c3a186b9009f1dc4363804f02da3c32960c77b27121df295fc03b01d201ca955c4ed250f119c94352a1811e0b9475352978ede4bea943cf5b007e31221f4d0e1078a0fa2569c6cd15a6404c867527f8e8e15342a792c7139149ce9c89134a48f0a8c3249366a41317d43be4cb38da232ca8c4c5e3231213528fdc08104f947661ea93a0a3af1d4c54651b3895246be37d8fb0a34b18bc8d251a98c7237f28d2c40f1bf9467627f84c295a72b4c32f496b92d61d7a569c85504c2199a129c24704a600d2568cad30d162b428ccc74506a249ca176c2f105da35da0a2c7410e8e26f209bc137028a00d27f2c1c71fc9432632090c894d70414535513d838e4d92802c03f2009233607888cc867f11ac19f512d811e50f203dc0eb00f53b7e2728edea23300bc89e5025a23239d275bc4e72259272e2479024931f13344c749c78e7a3ada4bdc107138d209e0348826917313844e546178c0622e222bc67912f50eb630b8456829f0eb40a74d05813234126bdc1071af508ae11593fc8deb1bd49cf5191807250aa8c6c5ab28c1403e279900ea31715d49e9516d8d864eda2dfc5d90b7d3dce3628f72a2cf1b0ca18514f811650020cec1e3033945161a89330a27b007c99d4af78bbe2bda88cd119257d3ede0758fb6a23f17fc8d951118d9a462a83dc34f23f540a61fd84050ae1409627a90be9fef12247964f818b923e02734c05b1cd13f9607181f69fc70ae4a0d4f7d874a0ec49a94f7b80b20ff421c4ebd80a6125c9948255087210d41ff89c49bc3079481f4cd586061adc7e947ef81ca1fbc04f48d388ca234a46dccd511b611c423484631999335666a8de108fa11d46694de19bc2120c6654cd599aa378a75bc7451fc93a560a5813b22c539ce2c38e549c530fec74a4dab8d0e2db2557c545225640a42db401b8eca006c5574aad8b4a3fda54cc15b02e92a1618786d90e2d26be2ed89ae8b8f1b2ca2a443f8e8e3dec2e3843e8037006c54c8e5f15090cae1cf832a95430eac1f84a778d92518a530c5fd1f0d293e04180a7021127962538f1b094922d62a589a091631404731401b80361d94557489d8bbe0eac8128eba8a5f05040bf421b8b462712103c26d04e21c2200dc89d13ca006c5278207155a2a143aa87611b5e163453b875f14c21a4410d852f1b562a8244eca850eaa081c44e875e8037081c556904f0766006c1038a850eaa38a43af401b950a1d541038aad27421d7c92386911542006c2fd85f91162)) (q (ReplayFast.packedGroup 6 0x1df41eb8fe093f727ec72f89f6965b3ffc20d92a91cbe2c82595c751075e4042593c6eb26612b1e00b80d9280e43c2529c76514a52b0e2eb8e2694a7294c09c8ac7167a2cfc3488ac316861d8a561cb3d15862cfa563ca53158e2c165828b7717023e949284b05960a2c8e5978b63253e2d32582cb431e8d2b1e5298ac7165a2ddc6cf8b4a958f04e45298ac30272175c5978e270b0245245a64ac38bae4fa47134abb802e0faca114ab996b62dac52fce5f1689294e2048b3693ff0f147aa49f595f62ce24bfcd4116b524e6532909f1409242e159942906021dea452ce3927011d6e59e8b37167e1a443af8755166119d633a86e792721d7a33acf370ab63d1a204cb6b14be0fa67ea8b4487033cdc3af855b12710df62db85e30ef10d8e18082310812503a09cc76502710bc67b8897f22d904e6178837d163e2c8c2a28b2715722cbc1c086f10dce2cac31983e9002e242c39d833b14a609c41b181390cf90e0633a8b2e86fb0df45a889ff16650df61be82f1114a2aec1c08b3b12262cfc25986330d520a544fa8afb0d96409459c4381870243ac2f18545083638745ba8b0522550e062a28ac30eb62dd41c08b708cd712cc8e494271dce15d46ef43818c6612cc3548e7f1c260e04335873a8eb71d6c6d54ac388364a2486a8b6c95770bc44fec0170d861bac39289631ede1de47b08bca914b0df41788b3716d615144fe8b670966384c70e85e321d62d943a986371d8e229252fc6c116d527f636186eb123e24764b187250ebb005ca1c46c18b0e2d121becac315962afc55d841b123a44aa178c76505e22cbc5968b1f164e1a441be83e98eaa2c821c5c01707d10bc6178838b16662cec59b84b31cfe1b443bc85e316162cc226ac183030a3a321c5c2f107161b043ae84d516ae2dcc5bb875b8c6612cc2a2841b0aba43947098fc30eb63b1a26ac2f107161b043ae841b09aa2d64a0f8b5489ab0bc41c586c10eba106c4fe8c1b0966135473f49fd8836439452f8b7489ab1c3426a475d96ce2dac5b48b51096615147098e1d0302178c3ae8b5b0b2241f494e8fc9024e07bc47fc09b03711d7600b891f0ef20fac3be88ff061243c414a8203280e14e407d8b8913f91b065638ac315922b2c348928887170e2c20d875d0d822dda3aec41b1e6a2db4a0f8b7087172d445b38b6924e22d92178c76505e21d741c549ff96b2367c5a0475d8df619043bc877b03da0b0c9a6903900621d249f887690d710e2e488838b165e2c7c594875306f90e2e488917d12220e2c3ae89fe94bf436c85949ff8836297a3aec41b1e6a2d4c5b885450eba1572178c76505e12046017928e85e30bc4373cf2527ca2e6486442f192221b9c48882f122f91026204939f1ee90bc617889110a82310c20d8a5f1e6a15745b8875d8b0e2d1a178c76505e21dac3b7875d0c821bec8d787491732466a3aec9110dce2444178917d122210d4885881108363cd43ae481196ee2dbc3a991610bbe2d823aec5df0a6a2d742898dea85e31d941788b9910222cbc5968b1f164e1a441be87531e4a2ca21bec37d0eb920461788b991e4a0bc48a1891122fa24444088b6f16d22e0486a48118a8a12a4621841b10823cd45ae912b0b6e16048c446c19ce62d2a178c76505e2429c48886e7214e10d48a18911188645f420d8da51bde352c408837f1bba1ddc89986c09023106c5658e7315791b9e5978dc916510e2e4888b6b1b922d92178c38b05e21d2c3bd90730e061ab415583b10ee90bc61c584af05e22cbc58f8675964e2ca43a991f706fb161c59042f187160df4257914305e212be37d877a85e310d44888c4322fa004434f841b1bba379c6f78d93095612bc1788a5f13fe448c3568df11e9a379433a8c5510221b9a52fd0d516dd27fe79a865713fe08fc1d78a5e9887442c59b437d8d8e46bc488911516462cbc55c8b1f164e2ca42a283b10ea618c43ba8c4306fa31d28a1cb5116662d5c5a992dd1e69445636391af0762244421a91150d8e46bc8a1917d967e372459c51438d8e106c891cc7d0ee944564888b6907621dd46428c7d0ef61334a24511388363cd2885c91116d62d943a9910a87170c041c587690d8e50526f7cdef1bce16d46a5510b968a2dac2c3875c8293299452a81491ce6295a1c5c301086a0e2c1558231045e1ddc37d8c570e96444a1c5c2a322161d2c1c5510b886a442c39e86b90eee1bec889c911190a310c6488c7d0b6a2d4496e8b32a2170a8c1c5c38b0ee9425e1d19242a0d34d5407c8336a06f0e9488b4fff967e4b8c5b54ffb874a3fea744c21d206d06ee00b81ba9c4f005c2fa909b26764cc2695c55123c64cc2653c2191cc127262fc8f7492ff191c9f849638d864ef24a2c5f50c4d247655e85871575243e3638774920b005c48e8fc505424d6247fc77d0ef20ecc368923b070523ee37d877891ef0fd42104017a216005a478c14d13921d1c2b641fda022469a0fcc1fd015e07e2473c5d7202123862ec8ffe91af0e948a148bd89c2111244dc5b309851ba62d9818881a71b34a2a40c5829a3bf2037c1bd20e206e2036c3b105b101ae2d2906d138901a60578074804f3a24877401781a61ba40348027002e397c4a24017802e16940a0912280d301bc00b806d00d601a42d5817d03de0312374c0d3002e1d944b185a52246051c45e8127222a) (ReplayFast.packedGroup 6 0x24b448f935b0b5222441d8886284a32bdc09c82510bc609ac55c814107422ddc9ec8b2f0a2642dc308858103de271477e854d05864e0c21c43a18d222d841a5ce5f169509ae1a582510bc62bdc09c83a10282194c2a0854b058627dc5ac85b7095209ac2c08efd081e435432b90e516e2211c5ba86c7235d27de57b81390bc205042a687630b023bf41f383b1127349dc21c46538bc627142c0876304d50e8657b8ab886974fd409c426b96ee2d8c85b8b2e84a32bdc09c85e104a2244413893e51836280c55c8141138a15c42079053046a0a0c0b58375069640a48bd4251827209441358141138a400c1d08efc87cf0f9ca258a1d0b1627da1f3d24f14b50e8620781390a9a153c3a381410bc21d3c0108439126a016498c83b10ef21df472d8d97061241b45b983e70e0233c4500426b95ee2dac5ad8b5d0b162d12128c25115ee16045ae858107422c241358763108e194a135c1390a9a153c2a581410bc20ec498c80a90ac209ac09c854d08b22d421d0c9390272219c20783a1261e12a43b18b77165e21045b143a18272219c20781410bc21d3c1d08c9f0ec643945ba4c9f87621b1c32091af0e923dec1a8931896bb1d8c5b543a18ec60e845bb427d8df63862135c3b1263202a42c0825304d64424144906b16ba06f40b9827c96bb06043b18fd115952d462b2854f0a9605042f083b1263202a42b0821d16a206f46a3817302d237646e58d211b8a02340878cc71a52327c1fa857d00921e1c81a4b518a9e152c9a6877c92731d8c49c8aca96733a6c423cb3914c90d2e141807d0871094609c8e9504a10d265ae858b168d094609c814d0bc215c44238349069609441d7814d0bc24c2c12b8ddf16a216fc06380ab26312d461d78b6f1cce16fc73b4b098ec62992501c743161128065018a05283e28024adc27f12b60a0a431d44b10c52ce611f8a0495ef04e4489c5e115ee086c0a085a3041e3bf4316862700b20b0c037413f96b62d147598b50827304e4763813e8aab0e7c708432186620c82204c3c11d7504fe2aa85810ece04fa0a4c5df029104fe2048b37027e04e459f891315f62ce481286c30d96469a2aac765027204fc2048b37167e43a49598b3888131d942044017802e15522b3c0170acd3b9600b938e91db005c4764d67802e359a4b6c01712d93b8600b93669db7005c9ac4ec7802e422a74fc01726753a5600b927e9ce7005c9604253802e094a09bc017026d2b4e00b8ad29c97005c8cc4e37802e48e2713c0171d2929ae00b8a6a9bc3005c6f0489d802e2272708c0172129383e00b8ee09b6f005c6db4df1802e418a67ec01719f937be00b916286cb005c1b24de7802e3a7a6b7c0171add24d600b89349bbf005c9ee4a13802e284a6ccc0171b3123ae00b88ea9bbb005c99b4855802e21526d5c0171db5369600b8e368643005c1904d9f802e51726c9c0172845352e00b939c9a83005c9c54d2b802e3b92680c01727c5329e00b925298ab005c7fa4c43802e4e1a5c4c0171fad2e0600b93889313005c4c44b73802e40ea5b7c0171a010ef600b83bc96cf005c98e4b65802e3f825a4c01726552d0600b9324966b005c9864b31802e4b1a596c01724812cae00b92449653005c8674b23802e4362406c01710192c8600b9064960b005c81f49f5802e4142463c017118d0cbe00b832e93e7005c7de4203802e080a4acc0171f8d24fe00b8fb49187005c7af4853802e3d8206ec01701b919d600b8e10806b005c01a4561802e383a204c67508122d0c09f813910a615845a648538a8642bc2b08b2e8d631b2c81246759572102681384088ac336bc87492b3168d1026204813f02720e9483f820f0cea1ac48e88b2f1ffe177c2b0855d024e16047d6862d013614249bd46b1802e04e409f83a520fe1ac42ef820f0eb61d0497392e1118a392c06e858112b2049c47a8daf13e91d6e2ef83a5225e07f2358c5df1656230c8d345619ffe158233ac0170bea447c7f0413f827e1d943ad413f8eca04fa1d0cf3516e10d1e0dd88ac827f04fc2ef8346827f04fc1a3cb050811052600b92f8827f04e41d2813f0bea065c97688531a561ac209fc409027e2d345a58b210d22106c9448b49029219d452b4149969a2d2c3488139164643545a3413f82720e94204813f02920d1c1f583a10b02161c87d8b59165e2dd4335c5e31dcd0d1e09c83a5027e05242a18435081224441a38c7d0eea15742c08587252e2d643358b2e8293102409c81490df64ebc3bd83b30742161c5bb8b01209e28121d0c543215e3f545974149886a1024488834718fa1dd436381490cae08fc4f943479ffe106c5bf8587231d04fe00b8139074a10243a8834707421dd4973893f0d9e2ca41f592330406037409f88f4965310d45968b2f1652161c8744b2d883645242c08587252e2d64335c66b16e924fe09c893f16470d1c3a883eb14ba3c9249fc911127e161c7ff90d516e124fe8a4893f165d04e63b2813894a717d450793070ba127d64fb91c314ad25fe72f8b488273294c09c897f166e2cfc4fa8b35167e397c59849f58bea43ac4fa46839c721a0a1f4c3e916d525fe5a0897f16862cb42ae87310ec22c8a5aac6eb0ef125fe5b5897f07d12d065298139002e17d484d8a6126621df437c83d701ba14cc65349f3940a27cc6cf89f694bf297c5ad4b33802e))) (q (q (ReplayFast.packedGroup 6 0xdda4d0c48d04ee443a1bac15b06ea09dc08b817a8d0f49ac8a8464380ca199c330843310a901ae4d086870c861cc403549a182721a54321868f17be16340358c090d0e01944d08bbd0bba168c5618939250230546e749a18c8604e434a868f17be16342a1855d082a2e4a45ac5dd0e9e050410785a312263bf431683a507124ca40e147318a5a16ac73189b51e36140428192008d0f190c0358c090e6222d42f093f50b8e07f43438c05180e2a54573863706761d4c8c7873b06b616042a092d68d0f1a1c54b8a2f213e2ba245ac7311766190c3988687176a36bc5eb473180d630243218c0d0e624fd40fe88b51342397c5f049a193f618dc52f87531cbe2b647798541134122d62e38687116a2f9c00d8a370b16470a45ac5c71442278c5348a45212222d45464a219cbe2b6c84f8a208e632f8c3988bbe97c71cc43218bbd1b5e2f7a398c6430d0e2f8c39880b914d22a0c94f8a748e631a1c3b08e0d1faa1cc4327855d174d303632181390d2a303260dc6d10ef530567588c14981b1a3c2ca8fd517bd30260328be98d861bac48e4be38b162f0e2c88ba6977f41648c74b6b884e2d9a5b4c01f01552d767f480ab282d2d6e01982aa846308c435e424d87ae0f54294414f829e09325a8c74f0a961d225a5c74f0ac237725a2c277094114a6294853101b9293e5b980dd065e293a59cc3d501b92cde3b88726966317843a18e270ad92c2606e85df1fb92bde3b787268c87190c0354a4d86524e5a321c27100ca1bc48758e7507ae0f5433e86810c86140422a92af01b928062a58a4c8a5f13d452e413f83da0372035c13f0d2228043438759122201ac2d5808715ee2f0c107852e95ef04fc343869114022fa42a185870eb242bc5ca4a0180d604fc348869514022bdc5a54a0180d604fc34a8af7140236bca174af780ca2b168ec8a0280d704fc343869100d62fa472f8c0c947f4384282917e9447141417e80dc80d704fc34a806b02712876138806500ff01fc141406b84e20bcc032844f010e0a0c1298931147e28748b583371c5a031c511814100d5288e09f8271089e1d643488bb905e60194043828304a62cc47ea8a2323862a1a55cc2191b312ace043806505e60a0c49a8035080e128a4fbc33107dd12de2d584b70cea27da51fc2fb05fa4202179c35126f904fe09f875912220bcc51f8be305e6083c2d5808702fe049c0a08e81177d28fe3458bdf0d16083c2d5808702fe049c0a08e81177904fe03282f3027e2f8c8ec8a03236e2da209fc69705e601948ec8a03027d05262ef81490c4e17ec33a4a038bbe16ac0a484b70ce92806501821a85e70bcc604868b180a02e454a8a0104e2021c449828327222b9a179c2f3147e0bcc7ea8be294cf1c1c38280dc85e702e450e82f2949b1d3c8f08e3a943b0eac032838a85e71a2c4fd82f30d2e04fc12b827100ca021c4988283046a287452685810b22162c53388c702fe05045d24a67a62e26845d24a1d943a2aca526c697027e021c498830b2306293252fce5f150129361388697027e021c14182350efa178c70690b714cd235e0428d6885e7224c34583cf069a235c1798bf903023acc5ef4a3f8b162f8a03fc257089e09c403f808516820dc41ba83d51efd287674d8a4c84af1144382901e8287095c0a14a0196b61a5c60449fb9cbe2f7a4f5c3a323e122de3b7856a8d831b0459b48a59d2a15b244ec3250dff08546b646fd842a426444e88b68d071bf437f80dc873b1a0c7d84363869a07ac0f3839d06f10d1637586c306c62f2a09cc765027109262a3910c828f1b0c3758641114a459a09cc9eb068a2dac09f8139028e299456585c71671051e1a28b6b0272051c4968e6b0ee609221a2c34513d704e409f81fd8b8e1d3c2f081fc896f17ec25b43a1874a0e821a2c345017204e45008af713d6287474d823f13f527ae2f08afb147e27ac5628a032531287652d8e5f14ad280609c85c7027d0d1609c891314bd09261a28fed046a095c12485611dca4a9ca1641fd874a07f21b1c36305e127dea2f80dc92ff178c49cce9f0ef124a618e832701b9084610882011c5e23b40cb8cbe923f1784801856d0a9e4c621f3c2c307cd224644884cf099a341a448cdc109a63422431c2e51aed0f9e1f3877c908f4d3473b85fb0ef90fb61d5838a87d3152c2a7934d05861df21f3c5bf26990d9e1e283ec869739dca0b426b9e0618b2128c40f1df904fe09f87670b4e04e209fc13904a20e9413583a1027e2d841a58b76827f09ac09c8251074a0e842f08141247e1d3c1f48581138a400c77e87470a9e15340108e67126a10e40c0836700b204fc0e181ef07ce2cbc5b18b4d27762d62329c5e50c210f9e34883e687d309ac09c8251074a0e840a083e91e8e2cbc5b18b4d253a42dc0f785e522362d621d0c1410bc2083c2d181c30c5a4ca477e426b84a20e845bb813916961d541d2826b1cde2d821d0c13904a20e9413585e1028248fc3a783a10ca616044e28efd0e8e153c2a6840f004210e449c893500b2060467f813f108e2cbc5b18b59169a42ac5ba4847a83e25fc494465382720e941358653165e2d8c5ac8b4d0caf179485b465382720e941358f4715710e862f08197211a4f4c84b88b2849b09342b0426b828217843a7820f0eea168c313862d11ea17e475442518272481409c825100ca) (ReplayFast.packedGroup 6 0x158409a842b10cd04d612d824b0ac21d345a08374824b005c035874d00ca050c219842b1682049436686590e921584134823306e20f3c977412580d6198400b864302b64da41e78143086601948f5856108562d0409b812503020ecc1c28a45026a2d9c2c08aa9231e1d843aa8eab15b50e163a680650d924db4383937323d62d042b083758e92196c433401780d6019400b863b0d8a45e47b9944723d6096c31d874d06ea0d4477087490062056c1b9922d1cb62efa1bac6c50c761d34561401780d604d400b42f3876216b212cc7550ea62a0a03ec3b12221005e12c806b00ca005c7cb837500fa021c2d5886507aa19d44da8e630852256a03ec06b002e01f41ba825b046a09643a68aa905e648947c742f384b2005c035837507c201f412d806509920e1442a815b05e609dc3454385899201ac03e8255002e0dd412c825b070a0f541f08f9700ca197c3b7840d06de210c040816b156a0372421c285268627340bf440d80d60dd41f0824b04b63e5c032868b010209dc06e91770bf21de483084ff081a0bcc71e468b939a05ea264c06b00fa005c1ba825924462aa21f0cadd0eaa1d4c34b8b46870b01943be92930bea3d34940826d06e2331498b840d16810dd67cb806506db2d1446281179766037203ec01700ca01f4043828304da280a03ec06b0e0e005c7cb825900ca0dd4554863d00fa09b494983c506de045c1b6893501ba17e43bc84f923950db63838b92822f01ac12c870706ea01f4136929306de3e5c333876f0ee21b3408b836d1e7a05cc0b88fac86db3e5c035870704b20dd403e826d25260dbc333876f0d9a045c2c0828726862d2a08bc065108624e404085f901b9005e12c806b0e9a0db40438017046a095412d824b07c213241c2835102b60dcc1e7868b081e196c08b874902f615042c08e0d0036157456889dd14f2514c525468b870a0d440ad8373079e00c4035825906da005c12d824b07c2095411a80871e261604448862f1c1a006c88c8a690d52510c3458a4713cd256e4ca8f4f0ef122463a6865f022e1d243b7877102463c321c2c06b04b20db400b825b04960f842648255010e019454b898916521dbc3b8886507660f541eb83cf11220a1418583370196041c38489b509421de42c0920b080a18042e9818107092246032885516521d341b48ee1080e4d3452f84a31e064c42432d2930ef609b4331c2fd050913260328a3f078a45fc520820705e62ca21f0c0650d9237c44f1815b05e60dcc13a824d200d005e1b6808704b201ac3a68707218e0a0c136826915ce005c3a1863d0992056c9b483c5079e26f41f086590cc604cc68b812503423e22331c40f010e210c9a185811a2e049c89d856314ea1a2c53c43e19aa20f82264c06513122ca43b886cd07160f8619b80cb020e3e5200bc087050609a4573826d218e1d3403294470cc61d2421880171df63c1476d8e332686345a1b6c25900d61d642d88b4306da0f8411a8e0d15510f8612c806b0eb216c45a1836d06ea18f44e3853500fa09b44ad84c907c21b3432c92930a7e0dbc4218f3d04f233bc43288911ba5210e143934302f90f8603580650cce4dbc9ca805302fe0a1c42181ef0616367c1f08afd0d162bfa03ec06505e60a0c03e885492b70dd431e806504da4a4c1b7911910aa01f409e817a926b0c9c46ec081050d0dd63a68065288e1984331877107160dd4141827f01021d7619b82fd22050dd6136929306de0da477d8b9286db0194364875d0e0e096c1b6885502b60bcc9b4827504ee401c535817c86db1c1c364875d0dee47ac3a68065224e0dd449a836d11ba0f5c989877c86eb0d441ba48dd8dee01945c48e0f26bd0db613a827706da401c765817c8e0f1b243ae86f7168a01946b588dd0e8a113e06e837787ae248212cc06b0c720ddc12c8b7a86ef01ac91387070e0a01941bb8f9701ba09c488786d1274618e43a68893043202044ad9145126208d454b884d07f6197c3b7862d0b02277a1bbca1d00d6489c382870704e2443c31c874d0eb201948a28a97089e10142d88be306ee0f5c7a880dd010224c4081817c86ef1df4723837697c701940358a1d0c721d341389145152e113c6a5910f07f614d432f876f0eb22d0c2d88403080a489c38287070b9a174c2ff80dd01024cfc6618dc31ba621fc6864a1d80d609c49088a1d14d92efe1338f4b0e02130a520cf7300ca45fc1c59293060e1dc4662865e93bf383400d87610e5e1d543528a41052a277a5dacb7303852ad62fc893894db18e488783fb243d1d7603287250eba1c9a523c295148d29a600d8a6d0d1629a42598a8c870b0f743b087330ea60e1455a4a77866a29da5d9ce0f0a66401a5c9c437272a014c0ba8283050e2e161368e2c969747d40ba4b4587aa4b7a51bc42b146d2aa6554868b24912aa6531868f155115c621680870b4a3c4c31e854d1cb1050e03286630cce1d0c31e863f0ede04dc2b841358286019412c8fed16f604d442a4ae98bbe3972573c0650e8a0d44594866294db29b400d84b315212b0e54b8ddf126a0ffc1a68cd6952f096c12580349443158451048b78cc6199c3a188b6952b032406d853a94bf2d143314a458c7201949088433085648845a54a378c7210cc5a54a2f875e4c6a510c137271927ee2c88b8493c7019459488550cbd0f0e1e1815d82ba)) (q (ReplayFast.packedGroup 6 0x25e65b289df0b0225e40a08efc92f345e48d38b65085610cc4ef8581002e27146838747199a25e45b34b51885610cc8498b41158621545a84de99c9223b25b2caf5002e1d649db4af595ea2d9400b89df0b02177c107862d0a1237a4368877b07aa25e45014de98ebe1c5456e4b6595ea005c4bc8f97118a383c6f44af58bbe0bcc1d08af4967b1de47d090e287430e844894af58bbe0bcc4ff801716ca177c10787630b022bd48058b3d0c5a0c4c8694b65a4be083c3a686c926923e5c5b28e531cee4e0c9b74b65a13617d45b24e2d8056024c4f34e2781ce3aba70cd0bb1d8a1b449d649798ebe25de3aa875312ed24961a683cf0ef64a4c18183948b1b25e42c689249c2f150c7794b85810e431c5c282829c23277c2c088b69c1b178400f814b26312da65b4811496bb08542ef83ab16b93336134923c869705c46664115842a177c08a834a9c0317848564dff8d921d3498d4dfb87d61bec8d7933121f137e6375826694b7296c2ca924e9be3081410b8de294b729fc2c68a5a9bdf099c16582ab01b643e20a1c143094204e26f6cbe517fa30747738b969bd31b2478744c98de213226f2c6fb04cd378ea458dd286f30f5c59c415f87ae057c1bc4cd98c8e1bac66c8f70873b19041ce4ddd8a86496a6eccb9717fa12cc60e4dd595d62b542c18ade9ba71c0c38080dc9b9f0a54352d075202e1a926e6c6cb0b2513263bc877b0cf607b4264490ba0e6242a1e3c3c72741371633a862c9b5f36bc5c84dc3a0822f025dbcffd176d36de08385369b5f160c5c54da98bca16da6d2cbbb08362e42668d31919a249e26bcc05913cd35b6342926e8e530cd43944d698bca302a6b2cf930efd34ae98289e4916f10b445b4d2188323ffa68bcbc7173a2fbc94f8c10993f327c5cf4cd399a63072686c6bf0d721c0c82e4d0b8cea021424f4d079c3239f43bd4cef8bfe2362673c7010d71337625189370271336e1b286ba923b1bac7b7891c99b34fc43bc4b3d9fce2cf2136c3d504da0dc25efc7550ea62f7a28bc51721f9334602c8cd0868b1bac1a2877899af2dd459784b316b12ef627a940c916722cc2df468fa0c2509c392438588322ef4347838499a72bb414a8a3499a34c6405580c71ced333e0cb85db0aa213042e94ccd9e7a4dc2665c2fd066d2ef6347869517790b1616291f3199637ac2348de4858b37ec1628de908d6378a665c47508c637e220ccccb08322f02379c6f31791106620a8419172d332e20b841917053316444829511c932567008c94998748dc29f828492cb4ad44b289b30b06260a660c0dd0cea114425246a39cfe47fc3514cbf89320a1264fc41b1791301667a853497cf327c602848708f612046664937a28e24dc8a98be6994f1b0c3964131821a04c49a34c9f980a327c23e847519b5327e66884831bd516a660a85a9086930166028c9f08ee11e466e4c9f99b211fc6ff4c9596ee2cbc2898b62982b178421a4c09981232aa606c6c71c2d26964d28e7901c2342a337cc0d0cde19c46e64c0d9b0a19b46c84c099b0a11b46c44c0786060aaa35ec6bb0d7a02640dd4c059bda37a42428cce867f357467982bb1aed0b1e16392648287050c19f4be7926e452a09ac13517cd236e29a88da97cf331c6ea846d1b95294e2eb8a5297c7143c5cf4bbf85fa1c2239ac7350ca12ece2ed85ac87cf153c1f34b4b8a962d2c1fe85d280ff09c403f4bab8e9a1b341d8931a974b103c26d49458bae2512332c62f0cc92e4e04b809305bd221636580970126221416e4b7d861644da527c529149d164e6b2832f28ae03721bac3750b2616345384b7996f22df259ecbab0b1a2cf25bfc5950b1a2f5a360c8551ad5049609286c096f70e944894b4b8a964cf48b24b498eaa2772595c1271e6d2bfe11a92a4945f1d445174ac78542442253cc0d7158d19662218da88333038453c4029805206621e6cf910cb10d8e1e68362920b42e44824afd81e64d4a573c0e11fc5295622f8a54949703c45254a4781e2291a3d5c0e90f552b6e2ed8ffa91e317844784ad185f64d0a1b0c3611a9528760658a1c958700c488c4ab5811a339a0a2c38d0289226626f8898956701847d44aa981ca3ad24d4c4ef135129e60228f7894eb074c9f64a73812e36da4abc0ef12ad29a60e68d788be313b42f8431581de0c5252fd35d138929562429302949713847ae4a47839a50fa520c09127ad28760688da493eb522c69549e785c20b7c18e82b28407080c0de468b8e0a25b22d4c5a90d15278e1e983d113e9277e00b876293bb005c3af4115842a177c9b18115282d27360a085e11a05271e2f190b692a30ecc7aa4939a59a29cc2c891a0926b0ea419290b4920313dc27c8778914b10b492f489183d607a43be48658b2247720ccc3a30062007c6538b2b053a066406e45538aa617fc0cd85d4908743cc8d64707a36229d2345c14d1149109e2178427169119661d28b2d25a1190e079890089931144300440d8b4a3a821f0c5290e550e1620a8b7e86eb29542c38a5684671dc489a4143992a2544665847719a504d69968cc108e6371a08bc065022d04962c68593174901ae6f7867c802f0194035874d002e049431d86c51ee64dcc2198b410e9247ac2b04125802e01ac3a68065024a10b42b885a5028609c491a825b04962aca092c06b002e0194092825b0496) (q (ReplayFast.packedGroup 6 0x3a6c11a93e118e9080e3bd8bcb18460b7c11b83b10e061c0436886c701722aac19d89cf1d363f441ad82350302049c1018b9b181e144c5e7836d0e321ad4185944505c2306404d864f09b531d611b83b10d8e27fc8c98b1885bf0a243688bcb184608dc36380b91556273c1d88e9b06da08d460782df014e2ce21b6c237076202e45558e9b046a0b645cd8265861649d211bc0b9155608dc60c92ff1d3508de11b8c75139e0db211bcc75147202e455589ff16320dec6118313209e3a6c1d98c73046a08dc5ff914117d61dec2a3877d0da214142f18719161616e407884df06fe45e41328d07177e081c6ba4c75947202e455589ff1632303c5cd8e9b046a31d46118f6ba09e144c1d98caf9836484a63ac0b9155645e46b58c210c5e36fa639c3b3241129360f78aa6945f28bc1d9877d17d61b2c63983a320322f145cd8543149a1bac61085e30bea38745ff4c73949a28bc1d989cf24121be437b8f97166929368608a2f8d9632bc5178a4d0eee4542517c6cb15de0ec42ef8a2f1556083c5534a4d8762177c8568a4d16e244bc3a78c75086a0e146394a5fa16e160452f4ae98e9a2ba24a8c95120e9183e2f2860f03de4b3a7b4c5e31ec72ffc7738bea9ec302e45554f5f81d23c82705c1791be301640498497265204cc0a084351bb72154a23489b821e023403384ef05d203043e6831191360622145c7a309d202440718883018207d411b828b06220afa664c0d90a6e44bca03413f89ee04fa036c6cb00d9325664a8aa496ef023c7b5421f88822ddc13c827b0cde35c46c7821f1bb52dde664866d198d27de386851e84a71b14a45832122fe094c6f889f693f300d45a092fc90bb16d453a4321878a3b1c6888321017202540158097003a024c032948b04c627e49ab885c96af3dcc7864ac9856235aa531c0b914c62d5c56493910eca2ddc5b0c6c102712d5e09c876516ee1b041d281390e9a48541a68b5726361b1436692331fa52d5e9348b57074a485c0c08b611d66101a5a6c255234d2d1e11a8abd9c161d7a203c407168e1d945a68a6d8ea62772203c1390172101a52bc3a32429101e52b86390e9a09c49ba867f14da101c908834d046a3a6c55e4f5d8c9604e27aac3cf0ef511b62368cde84c30fac7cb91d901b9093e130824f006936be6d78b829deb417c39349f58d923d5477a86eb09fa3dcc392872721f217fc4fa4f55a3b6131493591e4958f019c04884e71d4d26864d090d684e741ec1398ac69af3017c6bc4cd18bc2400c96d8efd0a9e3342128c6e704a21d8a79fd1a7055d3c3e00b90dc856327f48d382b09e1b089c05c82629e0b3fac3a2825c9de71a8438c4eed8136135a775d1ab057d3b6e0a08b7b041e3eb216ac141286d015e02b9071286a0b547124ec580ae41c448a91169c57134c7158cb89d6b03949504eb188e61a62757c4df099a390a750c46121091f960798f3f0fc90e3e1c790389d3f205442445c18f7a20242be84ed0b823c8a6aac03f00ea212c0748d549d2b101c4ad452f97ce14bc49b439d8df60e72740d0ed098539f60648f689cdf3d3483087788f5b14143d649839b0a13b46c6465981a200b422e8065012e273c4c1892d0cb2331666289d68ac31d0c6d085609cd70a24925458596e216145e24a21983a3764868442b8bba168c5108561085615aa1b6cf9706d92ba63628ae89b9f2dc45f58bc51cae2e6a6dfc33b1b9d28fe6df827114d9094e51f90e1078a094c7374cff8eaa1d4c5eb42539c5e07ac9b593de8327191c0c981bb04a602a467f49f7a2fe0f1473589f71ba539be51f860121c139ae2ff90e0848f0d3c1234e5997961b0c1268fda992b2ac43428aaa878709c41e1917f078a39645334c8d953a323453d4be3992a304c5f18b769cbb0d341e78fde848f091c9234b7996f641fa4fdc9fb16f10c861e28a3f1f2e0c8437f405b80b6098a72cc21713ed392e15b83829c8f51cc47b4b7f812e024c16e434996fe0d22706c0a91c1938f604a8097012650ec16f4d01807228220aec3d702b92dae5b58d009c77177c1078eea976f007c0ca81331e190e6e0c9839a90cb21945db477f8a02140c3bf43bda6120ef2553ce4d154e3aaa719c1e714f12da65ae8b691ced38b601093f89c230f5c7074b399f2e374c3bc877b0bf22ce26f9c5b31731336666c916c99b71b0c06b830119b5333631892d2976b0c948634bb397be1d7a5a5c087020214e24dac64b13690d462ec8b4a82bf0d440af44d5811a1352584c0951611084628282108407177c1014b859be62d0a5b3d23f17692d9605c8e3a92bf03c44af489987ee2262522cf6314892bd61a78e4a93cf0ea46bf838a84a3160412849df84ba4ce426149b5882e04e24bcc09501321742360c42927461b0243ec3b117651b064ff86c108511c1e1d292148d834984a128271244e0a0c07f8cca88531b046a8870713be160436083b10d9a25e4214843122f238b45a08989288a404c3a18b6713cd1c1e3608d7f076225e45698193242d1b064bc8e1113be160457a89790d82497c04389b5218e128c27a906e8d8325e457a89ff0172005c36087630b021d7c3a987071e6e049c0438b8502fd1b064bc8431002e1b248bc8b45234e0abc9338a7720ee1b043af875326ae21f2360cb450d824c7c06e497992f2034c5b24b678266056c77681a102f1) (ReplayFast.packedGroup 6 0x464438990468fd71fac3548d891b1a18246a980fd02060a123f5cd8d15b636145778cf31072354c07e8585010a361a2c2c0fd195600e42c286a91b12138c5278ceb020635f407e8cab0d5236242718a4f0196134c5e28d831aee0ff4262869f12be2ca43f5495f85720b94033829b206208746ae8ddf16523ad40e981d71a6a046c69148398116019c3548d8909c6293c06f81cd1072257c7538b7d195603fc58c8d7c907316143548d8909c6293c5b88cab01fe35f417382e51b0235dc41c881f103a3a8c40b879f179e361c1fc84cf279e3fc425c857d1a6a16cc691839103392f3e3548d8901be032435b8bc5044635747e982b501492f1626991e307fa360a5b8c1cd0d5236242718a4f01be032c5be881f106a147426784d31b0e2f146c145858d5236242718a4f01be36445b88d7d01fe32ac2c28d87099e14745a6cb7d103d16166c88b711afa03fc65581031aa6019c52786a91b1216145e78b4d10f12f3e5b88d7d0206354c0e680ff19561aa46c484e3149e037c06586d91c56360c5be8835178b17bc5cdc5b321f12df65278b288b0b354c04586a91b12293c53487910b092dc604580670d52362452782e90e222bf44af881f1aa61e5407e858496331c4c6c74aef81f203d41424adb9b1a2b6c5778d8708062c6467980f916e12c666c68adb15de361c2018b19195603fc5b8cd7d05d20b946c891e31aed2d3640f8b298f2a464258ccaef1b0e02f43548d8909c62c643c88831173216cc2f74b19949e4642577c6a91b12138c5278aef103e20743ca879f163235f407c80ff0b0a33ca58cca4f0d52362458c8cf311fa360c8c893b319552c6652780f500f632aa577ca4f0d52362406f851d099e33cc07c8ac91af92b6e3548d891b1a138c527800d19e603d407c80f71afa2b246558d530d52362452780df00c2207c40d879514d2000c03a4839949e1aa45648d88801b1aa46c48d8d09c6293c06f80cb01160034691806303ae20fc3d8881b1072147426984cf1b06361c5cc85b30bda15dc4c8cfbb1b1500363548d891b1a138c52780df01960324061800d1aa603f44c88cab1afa00e403a879b104a2b264938d8e810b32ac01c86a91b12138c527946a801b022c3548d891b1a138c52780c91592205453480610002003465580ff1afa02146c384cf1c4e12ec15a82bd05721a7c6ae8fd31aed02160308cab010a38e2564ca4f0d52362406f87911036147426984cf1b06361c71c848d281232aa527c6a91b12032c22f8a4f1b1611d42348d831e523612527c6a91b12032c5278d8f08ee3eec6c14aab9d163e9a527c6a91b123614526c46b1b1d28e63d48a2f8392273e0b58d22935f32ac6c288eb88e6363a454c47f1b1d1c0e2438d8e8d53040408382848b2707340e58d8d0eee36022c2d19119550e5e0cb909686a30954360425d9bc61c22101c5dd286d064e1018aef032627fc58c8585184628e4189835118320e9405c8aab25fe430c1ee8289076647020c9c59318420e5c5cd825d081e064a2c9c397181e16146118b9b0a26097420780b91556080c2c98aee84bb02e4555858518460e5c607820315de2e6c354851304ba30842c9c4db1082026c259859317fe2f1456d812719ed097635483971736064e2c28c23181e080c57789cf0e0209740c98f048e0312a442046a986a230645cd9169082e48a45b84351872e303c2c28c231736144c454820315de1c048d3870305420a2461089cf0d522ffc2ed819727e62b0c6fe8b2906a2373a354c4b31c9e469435448a984062bbc3808b4c8e0727fc4548b1923061c0a454c20315de1c048d386cd074a2df2381c20315de0e9481647018b0a308c4ff8397181e080c5778b19077e28e4189870104ce1b4493a8b9a8e030a244ff8b190b0a308c1018aef077e28e431d86c524d9164e1018aef095212cc8468bfe8b0b0e5c607820315de07f45e2858518321d34364903717362ffc2a28593184238742f28bea8b27080c577858518320efc6fc863b159116161018aef2202080c577858525ce07f45e283a5139e30848d386cb065248cc47580cb149e164c5b882351a7916161cb8c0f04062bbc0fe8bc50e822e6c8b48585184226bc5ff85451c3a44ac259928c8b0b1d145e5838d22d90e5e7b08585072e2ffc1018aef074a2fac2a39262872f0ecc1018aef25e60e5a2c2c9ff1632177c1018aef074a16145ff81970e02308c8278a3907be07bc7f485f512091c062c28bff0bbe080c57783a513fe2c6451790ad1472306411f83df03de22a488d458593fe2c641ab8b9b0e0230641ef81ef0b0a308c51792ff06b21cdc32a9169082e36e45b8458593fe2c645cd870118320f7c0f78a4d0e061d3c5e291690a8a42bc747858104de049c7f98584949b27fc58c904f1472080c57786c7184218cc95b470384064d24577470193fe2c642ef820315de0e943a690ad1846413c51c836d8d9a4c6a11bca4d07bd080e4ff8b19046e0ec405c8aab1d3608d410183df07ba3cac0f7830b05122a9c3b782d88407080c6108b9b07660db46398f690ef90db61b68b9b13fe2c646118c0f0a261ad61d9877d0ef6178c368861107b61c621b6c20318422e6c11b83b101722aac4ff8b19168a3a6c11a82df07661dec3be86f70bc637342ff8f6285bf3a6c11a83dd1e560c2c144806c8407080c1d980b91556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c17482e50f3e36046c88d77028a0e3415586b7056a16846c34085818e032406589f319e6022c07e8cab0072040c6be86a91b1202046c684e3149e037c6ae9191134a0af43c982e905ca1e7c6c88d770b42028c5e28d86801b16cc3548d890102363452780f519e603dc6a980fd195600343028d8b010a05a4691811d283202f469a411d96521f2a05ec1031afa03f46558a4f072621aa042c0811b1a00240eb81d90239003607b8d5301fa03d467980811b1a07ec05e800d010a36142c28d8683f7037c3548d89149e02046c684e301ea33cc07b8d5301fa32ac0818d7d0bde14946c180090bda1714691836b1b020b9c0fd45ef965220d22e2c0811b1a032c2be857713223612292c4d3258623f207bc0811b1a07343548d890c12037c0fb80811b1a07343548d890c12138c3e888310bdd03d63548d89010236342718009149e037c07a80f901ee32ac6be8d5300c21824292836b1b020fbc1ed82e7148e1f444748d9b1f3e23ba292c6a91b1202046c680f71aa6182407a80df1a46419c3ea87950a4904262d98848810302046c186a91b120424655887f11a904260408d83001217146a9834f149e1aa46c480df01fe03d46be8cf309a623f43d187a50fae209476f8d910eee3b746c0408182120204655434f8396072408ecd8106d6348a084c5c51aa61aa46c48071023a348c0e481091b16182c29282238f2e1f5c8ab4121a27a34d2084c5c51aa6047469181c900e2018400486a91b12037c4388d8509c2042407c8d7d04461e549508d77045e0d3c048808d1b0e34d40908d6e869f01c42e28d5310e2361408480f91afa018408e8d2303921aa46c484e104461e541a78d811a8a1ddc6c8434f80e217146a988711b0a042407c8d7d0d523624270806112ae1e44292411d80e201842e28d530012293c3548d8901be0dac08e8d81069e1f3468e817f007621c403a8d850f22138408480f91ade35f46c3809112ad1f36004836b1b0217146a981651b16072c3548ce11b1117162e28d830186032c0648b211afa031c4f98cf301fa32ac52786a91b121f342678d8707fa21ac00480c901860ad415e82b91aba35dc114805f165a0aaa3e6ca4f23221e4c3cf803913ed171606580c9018e27cc67980fd19561aa443f8d88872700243a287470192314c15a82b9072635da292ccab0447293c76041fb995600e40458a4f01be39e2004c8d50a4a030c06587eb019207ec6a98b211afa002465582231b16293c3548d892322229c3cd82b5057a0ae44128d5d1aee3b4c7e98d910d6e20e426f8d868a4b030c06587eb019207ec6a98b211afa00246558a4f0d52362426784d31b0e360c7fc869f0a4a364427282e90e2246443c8883b0dc514963f586a91b12133c6c3939f18a61acc3a441fb801232ac01c82231b161fac52786a91b12182c97887930f2e1e7c3eb8fe51a6a07ec6c189f7099e2b6a0fdc009195600e452792f10f261e7c35488fd1b11002607a8cf30d5236240048d8309a6088c6c580fd1aa6182c07f8d7d149e037c47e87a5104a2c64292400980124ecc6c2400981ea33cc04580fd1aa603fc6be82231b161fac3548d8901be17146c18009099e361c1fe9411193216cc69a81c703f64f2c0c48d1d0dcb044443141fb89c2019c30587cf0f9a1f1c41280c10fa2233418781fa80131aa46c484e101fa354c07a8cf30446362c5278a4b103e2074751879f0fc634743728009088a15e4431c1631a451b9607a89f719e5171607e8d5301ea33cc3548d8909a6292c40f8ea310064f449e393bf1a45088e3f586a91b12037c2e28d8500ce13843728cf311ee03fc6be82231b06134c4318d811b1e1c4c750881f1d4632e43bb866e90c703f46a980ff1afa022c52786a91b12037c17381cb16323b3a111c8f701fa354c07f8d7d0dca33cc04586a91b1217146c284e100ce1fac06f80cb00a6126411184cf1b0e0ff4a088c99086e16cc69a8569038e34749e5889b0f9a36440608bc510c5088e47b80ff1afa1b9467986a91b1217146c284e1149e037c52e8d5d04461e944128b190a3d297647b849901fe35f452786a91b1204e432e8d8f0e261cb453148f78dca33cc3548d890b8a361427087eb019603240618cab0212354c5908d7d10721b946558cf3149e2ca43f586e519e61aa46c484cf1b0e134c6c18ff90186032c06485c51b0a04246a98b211afa293c40f88f70a26329c65f8a6291ef1aa46c485c51b0a13845278ac8821333cc65580390d5236242708581149e037c0f78b7d02121e843e587d5103e0c2c8c8879111ee360c52e851d1fca133c577cd3515b7504c6c34a5d81161aa46c484e100ce037c3018e490b6627dc2678d870b9234d40e381f503164ec441f49f781be028247bd1910f261e343c888090072134c45c87e31cda23da372ca4f01ea03dc6558d531d821aa46c487eb0b8a03dc6a980f91afa1e443cc883b0fea27dc6c7831b1b021ddc6c8866f0dc927de07c8d7d0d522c646c448e987660f6c4ab83ef11d117162e288d595de33ca2e2c7eb1b1e21c46c18a4f0d52362406f84d30b8a35f407f8cab169a257c46a8d9092bf13944fb48d58fd619de3bb83708b8b1fac4388d830d523624269809b18a6032c6c7830b0e2629742498cab021220e430d8e2f11aa13946c38d912416171433b4839949e1aa46c480df1b1e) (ReplayFast.packedGroup 6 0x67c0d28d8d1aa6239c802836b0a7104ce01386030f861f5c87790671a6a067c6a9406b87ea118c022860318a64f448c58449088a4f3c6c48d8d0cd202fc2778d870c3a36446a9906719d21f5415a87c11af643bc6be8d350572170c6bb405da32203847bb402780d6009c02e8d53035e06b40b684f3000214ec6298d2680bb363c035802709e6000429d813319e601746c187cf08be0504093818b1b0a0fd40db8d8b02e232ac8c8886b0f220ad4404902f1b221c846be82bd057235741588d76836f01746c1812702821f3c03580270266062c2c084a3010e1f3a0c5ccf303de117c24784911732362c3b38cab0b66176c8c890050f2236343e38bed1a6a06fc0e3818b075e06241a0835b02df24e4646413380d6009c279816e804f009c099819982ca362a099c06b004e058c02e85810f9e128c27a813319e605be02a8915036e314c7b34133804e058c02e8cab1b0606646c340279a46361c09980271b1504ce02e8d8300d61f3c0b8848f19563614273928700d61f3c2478d8500c615f40998d8c82af13dc01f8d8500ca018c00080e90392267403b8fab0f2219bc3e3883f0eee0b8c6c080dd076a079c8248d34826701ac27b87cf091e3614273805d1b0605c4655803f1b1e024422f800101ea1e44404940b0cde1ddc6c0816f1aa6255c6be87210a75009e691806b0f9e009c2bc8d85092232ac2c08d8700ba360c0cc8cf3035605f2013cd231b0e009c3e7845f00d612446c293cf101e1f0c0b681571aa5009e6918d87004e32aa07ac0791955009e02e8d83007e1f3c22f819919e606ac0d18d531a6a009c978405d80d61f3c22f814100ba125424b84891b1632ac6c280f51a4615e40998d8703f64f3c679880f0f86068c18641339b0a362c69185791b1e0004a0283fd09e610f429d89f506ca077c0be40f580d6363c032805d0282000408980f5280a0ff427981bb0a7610f44fa8cdb1efd03d600087cf00d6363c03281611aa612246c28497195612546c5845f1b0e04cc0f180f51b1a13dc06e8b450a7504ce00087cf00d6363c03281611aa612246c28d87092e32ac24a8d8b08be03d46c684f703d6037430083d50bb64c5c2e940f58aea1f349e4406b81ea1eac6c5806b0f9e3624099860b1aa605b4252406b9b12216c6c181330f56362c3058d530fd236340f0805d000214040358f1a8267216c6c18d890f9e229c0b08d230266138426f8d851b0e123404c8043050904ce3f48d8d114e078442d8d8300ba1eac6c58001113615e46c283fb1e9e363c032806b94ce04cc035489b914e26446c2892f039e226a4c8c7e91b1a078442d8d831b121f3c000848d0a02363c655806501da03741718ed5113524be3d58d8b1b121f3c22f8e4111ee1e444c8892f195526460b688a78f9e021c45348f790121ef4222801502a9229e6558d891aa61fa46c6885b1b061f3c22f88ef114e33ca477c0f123221e4c3cb879f0fae41347f28aee914f32ac3d58d8b1b12068c69a81c719c11fa63d58d8b1b121fa46918163195623bc4538d5291df1fa446ac1611a45229e0e68ce08fd336243d58d8b0f9e117c0eb857711de32ac45387bd11aa05546a980050fd123be6c4885b1b061f3c22f848d1b0a1fac474c16d1aa5229e22f88a691ab1ef4974889a914f03b4766489b833e34d242dc85b1aa605b442d8d5302c2348c6c48cab10961e443de819f1d2234d242dc40f0f561f3c42d8d2302c6129a42dc7cf10b6021c655485b82a21eac0f7807102f91eae6c487cf02de05c40b28d531956348c3d58d850916360c4258791102a226c6c6810910b634d244dc84b0f2e1f5c078860920cd04262808f8103ce361c084860090b73b5c4254835800235141738d91118636023d5c171195605bc6a981651a4607246c480f10f9e1eac2be8d8d106a017442d8d3508be3b5c76048639e0e32aa42dcd8f195601843e7845f1f02079c6c38f07107301942708001103e2b1c17180dd0a0a36444af8b7705d2133c6bb8d7d20d633ca41ac171088212843e747eb81e218242e087d120cd1f3e3e787ea900f1e5403b8d8e8fd705043b38b431b151f3e0a091308f9b3a4c9e745ef80ba3c9a2e2c5771e8236321c6c84b0f362094757838c8b4312046c74585917201142698e468a4b182c6a943938c1618146a98e511b190e3671c8d8686d7124465543658e161a7c0328d85000203741b282e31b2219bc2779482861b43bc69a422988e215e40fdced92321051676a8d22823b11bc6c741039eca0a0a07bc8c7050903d60328d8e817b0bf427f8ef0814b039c42d80a0810b11dc6c7408182d2348a021c4e509c636445c08d8c801b134c40340099b2234146c3400191aa02046c680091aa61aa46c4860909c6293c06f808b001a147440e881b10421e7c3eb8a4701420004021803914d23574655827b1afa0c34052400d8d5236242698d83001a1aa46c480cb099e03d2004c0811b1a002406580c7019227cc0818cf31afa021468e80bd0f9603dc15a82b9072635dc69a81d3045e0aac0878f1881ef02f43d080c70192032c4f98cf301fa32ac00686a91b123e6c2d08d8301eb43e46c340bd818e032406589f319e603f45be8caa810b02046c6819f1a6a074c00480850452031c06480cb13e633cc04580fd195600e40818d7d0d5236240408d8d09c6293c8c889a50f26)) (q (ReplayFast.packedGroup 6 0x360c9e68e211b0a16cc238913c871b16cc710436b83de0014689434192763612186c0ef1db9076e27986030132001468e800100820c346a9862303b6359c1718341015e07646c083011b32231c6bb8d7d0572027c6bb8d8b000a1e843ce8ea31cf6462c6c183fd1c425014801869f04ce40c44558d5c8683362c04584f301320014000834101c203946558d7d142620342f88d8307fa3884a02900304ce209a1a0c57509da019c75388011d4616cc8c58e211b050c3604584ed00ce001468e8001039a038c79081f705c61f546f387c103c6348c2be9346851b001468e8041011613b40338603021e074c16d8d8b0c46354c0718fe519d23c843e982b505c61f240c48ef70b660dec146901516b635da16dc0051a3a043c276857514ea16cc7108d8303bf462c93e8f1c837f000404b88c31b1a001468e8a6b09f2354c6f080ef039a34d42da81f727fe4f2a0ddcd23021a3c8a0dbcd35021e16d40c441999b12009c6c28d8f08d6101c0cc81b50bf236320dac5750afa273c6c541999b12363c23581990802019400081b50e161c343898d911afa09ec21a94470cc245e466587710d162efa0dac1990802298c21a81afa00e09ec6b5419980a610da013c02707f6066424692f707d611520ccc02707f6180c6c480051a3a32ac01d80ed0332115406c84dd1b1e121478b81ac8333362465580ed000a347401d86030002117c24580751b1e1e443cb879b00ca1ef43eb8825033206b426e84e501ba198c6c841ad80ca000429189270e1a35f416d8d908333362c30180051a3a062c6c6862b27aa0774691418b83d6078469190671aa5009e3018d891b06066401381c5031632ac42580ed0f2e1f5c0d684e31b1a186c0fb8d52835b363c6c48cab10961e6c412860308f2390c49384d31afa040c679418b82e6177c9c940278332360c3018d89004e186c6c684e3031605cc655418b800211e442580ed03461e6c6c388250132482c2918d8f031644fa013c1991b06180c6c48d53004e124c71c89cf1b0636246c384cd09be02440788603000a3474000806303921f84679809320ce3c843e987d905c6205c41280dd131e148428186d51b21009e65581a3004e361a0d1c84b1d923aba0ccd2eb1b0636246c58475000a34742ad8e391b0e133458f418b8e1a1a0c6c8416d894e0e32089cd8b00d711ec6c74055807e4bc2025c1e51b01011608e8d8a807b168420340278b5638e2002c045007a360c0028cf30356354c0d18d35038e009c301804b195603a4089404b800a33cc02a80270002314c02584f5092202ac89785388097361401e8d8307ea05c46c58067000a33cc0d58d53034634d40e3808d036a0154013800118a602ac03582d305a241ac7128d5d1aee363402582212316202c372878680d70ad43018c531afa03bc0fb87d51d461f6c8c58d8d00ae38946ae82cf009635dc6c782211e3d00f60028cf30356354c0d18d35038e06d402a8027008a3ce401e8df1195500f66c2860318a603a40fb87d50fae1e540358d5d007a3afc2388d7d1b1604461698cf480d74ca462988f9059a015c6be8d77130644b2022c00519e606ac01385df008a32ac0b8862c808b001467981ab1aa6068c69a81c7004e180c6c480f103ee1f543ca8ec11b1200e62428d8e800b009c30180451b06001465580391aa604446c4806b02c703848c888ef0f2e36343eb885e8223044469a81a50072354c0028cab01c201146c180270bbe180c00081631b1615a424a86191b1a073479c843503ee361432590ad0faa14e46c78017107a13e43378eb082c70254070860300023ce46c2847123221e4c3cb879f0fae07dc9e481cb1b1a360427b8de110a605566bb8ae71af9044601c8d53000a32ac0228d83004e180c7f287d50f2a1f048c8845f00d604443818d8a8223009c2b48619272a36340b283fb1a4636140888f2280d7177c31690e310e2302201cc005008a360c013819f1a6a23540e780390c3a188c6c68d8b25d21efc3e494190b6616d47108d86807332ac3018d891b1e073c01c80e1090a01748c884cf0f221e6c6c387c7104a50642d990f9182e13746c8870d0a4500164748005004e05c42ef81ef0c5900160228d83092e050400285ef1b0900160228d8302c6348c013860300d6125c0b68d5320ce1f543e087d10392018c0a0800102e21bf46c5808b0bbe15e40aa90ef000a34d467481a5056a4e5421a83fd215a361c29c84e701b613e441f8337026736441748d7c808b009c022806b81c60542022c027008a362c0998d2302e2180c655887f1b12188c6a9806b20cd04ce0228198822707dc035c8070fa901160358d23008a062c69a80270c0611f48c887970fae3f940b08d52808b01ac69181130002078c0cf81a51aa604cc6c28463008a134c2688d891b0e379c0b18cab200a36342e48e7723920a9c1e54045808a01740c5c163195504ce0cf8d53012a01140138603000204cc050879d0f4620543eb81f7017e07340e58d8d1b0214045f68de11186361c86589868267134c2688d890316361a035c58100d615e42bb8d851b1a009c0228603026602843d187d720ce05461078d528267054426984d11b12361c49d914c80d7009c2c086fd008a04cc40787a300d623f40508d851b1213446c38b990b66062c69a81cf1b4d062e89f8b9909ea009c0008c5317da) (ReplayFast.packedGroup 6 0x13c6c685750c0a165a027c3fd000a347464c941124d634d42d993cb21ee354c0e8804f1b0105166c48d8509c200340b18d8b01420d0c1fe809901ce00042ab88270c96363c0a2846d0aea15e42c38d8d1a4613f493581eb0d8a18ec06e93551afa249c389881f107a1a72236cd8901ce058c050800d07fa36142708557028a363c413846d0e1a1c4c6c88d7d09fe131413d917888db36246c284e102c6362c050834301ce148c40f882b002e166a0a2cd8b0002182c30285831aa6363467e8c9905c634d40b38144868711a46af8d848143058c6c58d8901ce001468e80411b0e133c05087a10f6e04bc2d0800d000a34740208d891b16361c26783431956014c2ab80e701421e9441284df0a3a160c7dc8d8507f6123421b4343890601720b1cd8901ce001468e8041068632ac0b18d871e1241320b1c343195616040068d8901ce001468e80410136122c6c28c0908da1e443c987bd0f8e3a0c09781631aa6134c6c68f230101134e00280e70136122c6c2846d07fa026430d93f11f02198a0b1cd89000a3474006840f0556058c6c686031f0244ac9e58d3486871604006840f1b12039c0028d1d00a612640b98d5302d6348c2698d850a42361c1fe8343008234b49174343814a362407386030c1236347c08d350686143c2898a628687001468e804106860282290c0e70082133c0508cbb0f421f047d3857b0ab9134e00681731aa605ac69181c91b12001468e88711b1a122c3048d87099e1f82006cd891b0602146c48d8311fa1e7440a87a10f6e21fc65584d3000a3474020809b0a42362c00685570c5604b430f8d850926009c71c84071b0e05cc4248b250bca06e40848d8c8c3f23f43d088031d461e74269808b00ce187c1fa8cb908461e0c11d85ba8c57001468e810d139d003647e87a10f6e039c020800d002a04ba290c8fd0f421edc073855b1e3a005400640a59b12039c0028d1d008214846c580a51b0611d42ad88fd001a1e8400a8df4814b14846c5870b1b12001468e80410c56361c26784df0b420292315c62b07f614846c5870b1b12001468e80410d66363430284e310ee32ac5cc8053091a456a359c62b1abe14846c58d890d66354c305816319561b562468e388d6718ac6af83fb000233f43418cab091a4ddc8064683813246445cc8c990cc716cc0aa8d348c5714846c5870b1b12039c0028d1d0082026c6c2846909c202942678d8701320ff43158d530cc6027464c939f282249ac69a856d0b661a0c655815508d91a0e1fe804f13ea209a331cd891b0a13846c584690e16363430288770a4632ac40d85c102ce348a315c4e1000a34740208469014a133c6c380e70c16233441087d703ee3f940e68d351932363230fc4e10cc5148630f870b1b12039c0028d1d008218ac6c284931c72361c26784df01421e743d28815104a1484341817310e2354c3048d8c8d07180c2498e391b0e36246c188490b661a0c6c686090d1705cc6a946839e9a14046de86008c571c2c6c480051a3a0104270862b1b06198e2698461014918ae6c484e10e16001468e80410c56361c2678a4d014918ae30f816b1a4605cc6a9849900a6362452683fd1b121fac6c6843924d61b147ed461f8e16362407380051a3a0104655887f1b06187c8c8805d0f221e6c26787c7104a361c04c848b1b0a138429186030c5636347c094111a6a16cc9e581551aa518ae43c85c10102354a245c48b1c71187e6c48039195517c602590bf1aa50d7660b8dee855718240b14155800a347408787910f261f1c3cf815503110a460028d1d1a6a32ac070803b00c2043c04680011b0621fc8008d891b1613cc4d586230a76361486683f510d646446c787910f2620243e387830f3e32b410e81551b2206240c386b30e3a1c842d9837b0522457c1ae82ab1aed055600081d303a236346c084fd1646231c0aa45699a4615a43db828b0392001468e810d03de17bc6c184d11e3a1f846c5860309360a322f7cd23000a3ce40bc8d852786246a146c0011e5a0a322b4c28b000a347407180010f421f543f1906709a2180c6c184971fee0a36991894e851707240028d1d021a018c0718041012200047d38aab0f7e1f043e186030f3e3a0c3ea87e3025e04b426885571b06014c24b843726460fcc6c6828b0f15076e7d38d2280973614279800118a60a340258cab09364f0c29c85371b1a076c679804d225e02aa025c28d1b0a03a427787910f2e20243eb84f3000215a46c185c30a76363c4698d910e42164c2228d7d1bce0c3402545c38c0618640fb81cd1b1915a6279800107fa125464c85371b1a180c42f44ef800a4afc68e428d9b0a07bc0028d1d1a6a043c0e3828d195600ec07484ef0faa1f4c3ca87c900ea06241c690cc89df07bc6c2828d195603a40028d1d007634d40e384f3095200040fb86030a6e117c24a8075227a360c3c887951c0e20243de844921de3d6c69181eb13050a3669a84f3000a000424d93c30a6e363430f828d19e6013403743cb800a34740878d8b07963c7465584011b0511260008de709e6001468e87cb1dee11246be880d05f642a2224c0051a3a043c0e387cb031216cc0008de7088a364422484e597323612224c1c7011a019c2778d44888b0bf41848d7d061a3602200c3fd00a6125c8ae43cb800a34740e38f311b1203a49e490011b1a))) (q (q (ReplayFast.packedGroup 6 0x360c6c2855b08c615d405941558002040c67981511b1a13cc6c580051a3a43e45cc84c30342360c6c283f31aa6156c231904a82a302642e481e71932472401880230c8e048673b80ab1ba622b2081cd8b000a3474000809b0082040c6a980e3024200246c681511a6a17240f38e211bce360c2ad81551a4648bc3018f8082ab1724279819d098e0e941538fad05e22a520a8c1031aa604846c680051a3a00246c5810f038e0dac0f581310f6e3c741e58d830fa638843e486e882631f5422441039b1602640028d1d026232ac07081511b0a11c48c881031a6a40040aa8009071a360a081c1310952040c6c685c91c6200220a8c4a90262040c6c68cab0806357c34141318262100c70f8008826300140988d8308020022098cd851b16059c6918579000a34742ad84630b0a363c6c283f5000a34742ad806703de01040458001021a15e40a88d8d03c2058c8829175017e19bc0988f2f11da0cf46bb822106b1058e2ad880f0fee18442cb4151a7aa38fc8c541218952040c0028d8b01c60734303800903ee10043ea8d831d46462c1a041039956038403940a59c72124465580eb020635f2039cd8b1b0e001468e8cab007601cc6c484830c0a138c03a88770f221e5c40487f7017a02946c1918b02da361205ec8090c0a361c27d84ff1b0a36442ba870d273219cc3af859a814b362c0398d890c0a32ac24184e3000a347401d80750f221ef49ea8d230f2e1fdc04c8061000243e42d99003014203741718ee91a6a046c052843524ae38e46ef8d850d8215d42cd40a59956362c6c48483000a347401d80750f221ef49ea8d2301421e6c412860509c612940d68d8e8143001468e81dd03c604846a940738bc6362c0028d1d195600ec00084f300e614dc29d845f00ea1e4440487bd10764f5469180a1280a3fdc6c289831b1e15d41b2844b038a07a433787a71b021adc17640a189e6000429d8d8b000a360c8c58d85227e05fc34f870b0132000477882e30dde364427886e280e7180c6c580051a3a32ac01d80730f221e5c3de88310fee4f5469180a11b0611f42ad859d002e363a050c60309e6362c655800507fa3884a029003014214b489480cf0c7610d2050ce210b66178c04c80051a3a00ec000947d1b1e12246c289830aea26a42f68d9103b23be46c0405d8e42501a027c47300733ce46c24015807200546c740399aba0af46be809b067e002400280010072013c3918283116a014c9b78434809f0bdc15a9363066d00e602e8008802b001468e8041001a35746c880151afa002404d804f0072017624b828280730cfc29a82f7056a314c01c404f800a3474020800d1aba364400a8d7d0012314c4358cab092e01741948323009e0bbc01c8d7680bb00244358cab092e14d2027c00910d632ac24b8d5d000a34740208c5306520c8c01c8d770272192c8bc8ed1280a432a01ccf3f22f230547b680211ef9005615e82e90e1e1fba006c009000a3474020805f001a32ac24b827b1afa00546c882e90e1e1fbc53182b505722cdc57b8d77215a3c3200ac00d1956002413d8d7d01ca001468e804109f200543ce809f056a0ae46bb82b11695005600484f9001a32ac13d849700ca000400a85370302002427c8d7d01ca001468e80410002180c01c80dd1ace078c0f28d5307de348c6c0856907b606449178fc115f100e63018303061235dc6c082b9062a054200ac009001a32ac24b801504aa04e200ac80900120034655809b017208ac27c849700be01940028001169638b429b86c9049610ac7f78437019e0fec6c38c931b0a4f3c0da8d8d1c6206e2006c0650012001468e8041000201c4070919110d61e443c98797056a20243e38e830fae3a746be800d1a6a043c4aa812d0aae0d5c1158869002a13e45098721199641bc0e283d9041207d46a940158cba001468e810f000200e482f82c705ee0dec35c8de7038a061a006cd7d056a017c0028d1d15fe00346c880391c52361465683f3002a146445540399b22099ca028d870072361424483fb09ea4954711403987f232b2006c00109f21c8417e8ccb20de359c1ec860303f2354a004c163050a058c6558d890072058c05082b519560034004805f000a3474027810f1a6a02540868d230016042c0528d8901ce0104000805d2322133c3ca8d8707fa2dbc64c82271b1a35dc27182ab1aa602f45688d911b0207645bb41638012001468e804f021a348c0528d891b1e09ec6be8713010e298c0b584811b1500260028d1d009e0434691810f1a6a078c0528d89013600046ae828302c60ad419f82bd1afa0bdc19b83d9010e363c0028d1d02d6059c6c58d530902182c5318f530e1a133c00441639b1e0a0c6ae80051a3a013c0868d23002602946c480e70082027c3d087db1056090c1228129010e05ac6c5848114c61a440b385250b3902867858caa809f00346c480051a3a01040b18d8b01420ff41a1804f195646443c98e83025e155c0cd828300be129421b419b800a34740208d89001a058c6c580a10686013c65591910f263a0c0968357025e155c3c887c710d60ad41fe809909f644fc5cc828310d2196c14286c50b66001468e800126aa03740e28a9721ee066c69a404f801a028436a804e828b0ff48ad8b98809f362400681631b1602841a180051a3a01046c28145025e1ecc3dd87c7105e) (ReplayFast.packedGroup 6 0x1468e8001092a12646c48cab1b1e03c401d807500ca218c3c888090f7a111c33788c31b02072c4a98d7711da079c0f58d351a46043c0a9404388be00c46c380271b0a139c03380910002360c02184f7093632ac6c780e91f5601dc032866f0f22164c41f82e301ba07ac0ab8d228087009c6c180311b0e362426680f108be36146c784a1008634d40f3804b1d42207c40e8ea3102e32e4424866f0b664a12025c06500021c4c3868d7d14463642021c0650062361c6c484cd01e2001468e804907f2139c03380910002043c0048cf3009625c44af80431afa36446ae82fd118625843278d810ffe43f467287830d3e35dc10e82c90559012e0e3810f099a01241fc80670122207c40e8ea30f6e200c3c487c9279e32e40968423067a18d40c485471c69010e0188d8712e209ec6be40278062361c04880051a3a00044388d8300920fdc0218d8901e2137c266802708be124c6558d8f0346212c89286030f221e6c32787c7102a20946ae84bb021225c434f8d351afa0b1c08781c71dee3a6455982971aed009e0008005008621c42808455080a012c4db802680971d942808455080a001443894330b61010e2808619091e14da018c073006233cc00489ab006233cc0218d530012012c039408180c2348c031c16b195500c60218d5300c63624078803109fa02ba018c0b300c636240218d5300e6001468e8081006236145cc8e3917da16cc2498d35227a32aa018c0b3008601cc0028c53006232ac79e83b1013a1854681890f0b924a0204ec03119563cf415a804d00c6362427080670166010c6a980f1000a34747c08d351a06023408781c70bb6180426381ed1b0233946bb86b720d636446be82f50e220c62018c0631b1202746c180b30bc6010c6a980051a3a12a4425879110121f1c45c80310c063e0469a810f038e2c2c0c4403180c6362404e8d8310961e5c3eb84e100ce02cc0218d5301e20264000818b01ba0b8c0738d350b92326426380310046102c09040e7811a071c7af40b38086354c0318d8901e202be6c681cd0c1207dc04e8d8300e61f543ca884b195602bc4e98d84815f02746c187d50f2a212c6558ea31b1a06d445c4081813a360c22f84611c723612031c0431aa601cc4d5804a8087001468e809d1b060124039800118a6018c679804309e6188c4e590bf0a76361422f849b1b1e02bc6c8808111a502be38e8f8c810331246554043813a360c0398099000236240578cab01da02cc0408d8509f6363c0b48d23008603740e29078808702640398d89015e02046c284fb02d2348c04e8d831956212c3ca80d71b1232ac0768061000203dc6c081d5050a010c40689531aed0206039808109c201cc059809d1b0602bc655884b0f221ef43ca80ed00c200047918d8d0c363e0467e8d3505c602340e78ea68167001468e810d010102be0b9807280c70274039817300c6117c71c90cc80c701cc04e806302e632ac04c886b056a0a42031c09d1b0601cc0028d1d02d2348c0868c9b1b1a018c0578d8513063c8c2be87c510263d6c2328d8e815f26ac039406380e605a46918c9b1b1a075c0028d1d021a018c045809d1b0601240008d8901ce02bc2718d8509f638e46b3845f09260b8c74b80f4815f118427080a59e4615f43e288131eb5027604e8cf3001201cc24584f3092a17c204ec3fd00e60164052809d0b4a10f204ec00120ee404c6b7809d21f2176c057409d80e6029422f84951b1202742458d85195603b4431884509c2363c27e84ff23d23644337920d0e1a1a7c36f40af800241dc1fe81630989029602c800120ee0ff421b80d31ef5027602c800120ee0ec4039848b07fa12640b984371ef6354c2d185a72746380412a804b08522f8c6c44073800a040c6798073009a029404e8d83091a051204ec0a5080613ec0598d35013a36340e980051a3a043c6c58f1d0f661f1c18840a5813a36346c58d850aea260c03980051a3a02cc69a810f03be360c2008d890c0a29d42d98d8f182e19bc340931517ad01ce04e8d8d016634d40818cf31b1612a40008c53195601cc0aa80eb01d236246be8d5309e602946c281b303620b6c7b69474813b13f40028d1d016634d4087810319e6362c000809d1b0604c40558f3d004632ac78e900109861ecc05785b31e7504c604e8d8309fa001468e80b31a6a043c0818cf31b163c743d987c70262354c0d98163098e16cc0c480af039e1ed40a84131800a34746c580b31a6a043c78e87b7038e3a146c4813103d60daa0b1c3b118a6243a04ed39f0166040c6798099000a000483b805907fa02747fc856d1a0610f467e81e11ba61c7a0a8cd2302ce32aa059c1511b12362c0598d8d09fa172487c8d83000a34740b18d23021a3c743d9880927a213920b1c10319e64cfc0818cf3009a02cc6c685c9033a046c27e81e70132000479e84c7017b374c1a340b382a236240818cf31b1612a40028d1d0c0a05540d08d53039a02cc07881f70faa1f443ec87c1105620949ea8d2303c6046c1a18879017a026400080dd02c613120aaccab01da01ca0a8c1550b9600040818cf302a223640008de702aa00040818cf302a236342798d8b013212a40d091e91aa6073405984c502c632ac074807282c71a7c171804d1e7a00d415a829f043a4bec6bb829b1aae1112059c607000a34741f983fd0806)) (q (ReplayFast.packedGroup 6 0x24a4169906b09ea1af486591fd0cde2db2006c1ef000a16040bc8cf3037202540f1800d000a34744418d5d002a27445098d7c804f00ec11192f0801700c46c38d8d0016139c26f8d851b12009c9e68d82804f363401380311b0e002c2738d8509d636440208d8b000a347403b8cab00764bc43cb87d70f261e3405f84dd0002156c1fb842109a212ac679913d012634d40f3844501b901de6c680270062361c00584e71b0a137c6c480411b16001468e84911e86360c2ad8f330ece15bc6c78017167d010e00281ef02f101066c5845f1e8601ac6c1400b804e362c005845f1b1a01046c18f43021101060138d8b00d6002e0208d9100ee36040e580271b1636340188d870122001468e8001001632ac01d80e925e204843c9879705ce0bb43cf87d71afa23b4021818b03ce33cc3058d350592362480093291b05002e0208d9100ee36040138d8d03de001400081130016039c17680f511d9002e0138d8b1b1a00c46c380051a3a002c0338d85025a362407b8d830ab61334081412d80ce36146c580051a3a4f342488f331b0615bc2ad890c8227363401381ef000a03c407180ef1b1233cc6be8093142603d60f5817881cf01046c880771b02009c6c581cb0062361c04887a90f3e20fc3e8804319e63a9c4018f21061a3cc43018d7d1b1225ec24b8d8f01ea360a021c1cb000a34740048883061a07d415a8d7d07b235ea020c0771b02072c6c680311b0e02440028d1d0da20bd40738d83008633cc02080e30012044c09093cd1b0a019c1fc8ea51f7e087c3e8830d1af9048603081208227010c679800901ce360c0138d8b1b1a4f34084c11d1b09010e0738d83004e36340008c530212117c0218d8909ee044c994410980ee360417a81cb0062361c04880051a3a04246558061007603a4090ce9725e104260738d8300ee360417a80271b1636340008c5301ee361403381091b1213dc994849702270ec47548e250a6d04260e580311b0e0244078860b1e4103de2468f4281cf01dc6c082f50396009c6c580311b0e02440028d1d081e156c0598cab01ce002c0338d8501ee040c2668d891dfa124448641038062361c1fb80051a3a012421088050f7204ba07bc0270225039e0138d8b00d600c46c38091004e362c03b8d8103960bd40598cab000a34742ad840f1b1a039c07880e301de36246798d7d009a0b4c6c780f50ffe20244698d85092209ec1d68d5d0cce15cc1dd40f58062361c1fb80051a3a10943278f651ab9039e0188d870122072c17a80b319560fdc0028d1d0ab6012475387a91f7e1edc40187df0fa210842688cf3009a3cf415a830d1e3a35f4009906b13b635da059c06108fa03a474b805480ef009c0f7800502fe001468e80271b1602cc6c1855b1b1a00c46c3800100ee36444cf88c319e602542688cbb021e34d203bc005016636340f6800100ee13dc582802703de039c88e885281cf35f46bb82ef0062361c35086d1000a34746c58d830ab6363c23d870f01ce36142488a6315ee15cc8528b3a81cf234c3368eee816736340f6800100ee13dc5828d77004e362c0188d87279a36141fc8d8f00ca11bc46188531b22432ca20866f1afa40bc3878eee801b00346c74077804e362c6c680311b0e001468e80011b1200243058cf30126230c6c88077195600ec0d1848325e221dc6c187910e22016473d8d7d015641ac7b282b51aee357411089da80ef009c6c58d89000236340048cf30126230c6c8804301e2182c03b8d850062361c1fc8d8f0e1a40bc751881f119901de0008093118636440f680311b0e140405980dd160a0b8c17d8d771afa2bf43888823113220dc6c186e107f612347ab40439b16117c23a84691b063d0c6c240279b1a009c6c2804300ee29346c440b3806200044cf81ed160a432a04ec31b12ae1fb203bc0771b1901ce00085368087363402180012782001468e8d8d013a32ac01d80e900ea1e443de80731a4604340e4815280e73634039800919e601640498043080e009c6c280311b0e139c1fc80051a3a0274655803b01d201d43c88809088e1d5c3ca80670b02024462981eb0166071c1a78d3502363bec01a821d0a921e0a059c0930062361c27380670122000441f82e3106a03746be85051b222ddc057d06b1aed0276039804300ee02742d18198813b01dc0048cf31b1203c40218073145e014c03880311b0e009c6c283f909ce019c0f78091013a34d40f380af0a0a36440598d7d043e363ca058ea3107102ce17487110fc902be04980f100e200c46c383f909ce019c04880010c0203742d982e30f521ec40608f21102e204c3eb84b9088e1114289821f0fca35f204ec0930002014c00281810156340c4e68c151ca6376a03bc00100864f02039c00100e613dc021809d0a6d01ce0188d87004e361427383f90086360c04e8073103a1e4c03b844700ce07bc0488d891aaa03c4266888d195628e43858669000a347402480311b0e0b8c36c8d910a0a1c2434f81390c9643f204ecd830062361c0138d8509ce180c30c8d8901e213340d1851d195620843eb816b20ce348a03bc0430062361c0138d8507f2139c4058ea3103e01cc30186191b1203c4266851c80e7001468e80490062361c000807326463622039c78d099a012e7ae84228087012c2d580428097117c0188d87004e36141fc84e700ce) (q (ReplayFast.packedGroup 6 0x361c27480051a3a117c00a8d85004e360c02483f7099a068c28e8cab103e124c40193c51b15009e00a8d8508be00340058d890c1207340028d1d091a009c655401588be00340058d89039a00c46c383f90072360c00a8d8b0aea22f440787d71e6100e60188d8707f2002c0068d890c1203c427484cd03461474655881f009e3a8c45e401588be00340058d890c1203c40e6849910c61f540fb400d801607340188d87000a34740068d8300920054020803908be126c2478cab1b0a03a403a8795158d00e60208015001a360c00581cd0062361c0028d1d0072010c67980e309a21f8c05787a10f3a17943e08ca11f4e0202021c041002a003400581cd0062361c0028d1d014236140358ac700861f040394043802a001468e800d1b06012400581cd0062361c0358ac71d461e540594039807200540188d87001a360c1fb80051a3a012400584e9039a02c467980a11b0a01ac56380431d461e5440b84b9082a02ce03a93cf009e32aa050c00118a60282058c3f709a21f8c95e84b881433ccc011807789ea01dc7969071263501de7548f02808700540188d87001613a40e6809100ce01ac3d44039800a34740068d830092002c0188d87008634d408785b5007204ba021c041001a360c00581cd0062361c0028d1d18a6010c30180af19e601dc07480ef195635f402682d3034e33d203bc043008201dc691816b014102be26887e08143180c00a80311b0e002c27481cd012232ac0308f5e80ef010c30180051a3a00346c18049245d010e021853480e743340b581b503b501ae020800d1b0600c46c3800b09d2001468e80e9195605ac6918d8f021a11940524043808600540028d1d001a360c02480311b0e002c27481cd012232ac0748e98808701040188d8700e613e40218cf302d615a2021ccb11e7901060188d87001a360c00580051a3a362c0208d350142010c03b806b080d02860188d87012200346c1800b09d2073400a80b31956001468e855b07ee117c248904b1b0901de0f185e30062314c2ba8d8509ea3ccc22d840520664c3c78a4041821e16d478e80399a3e4f2a00ac00d1b06002c2f180311b0e001468e800105c600e400a8cab0082013c6c284f51e6600b420280dd00ee362c021856f0ece156c0f18d350baa16d45d08bb080ef0054655800b00720104000804f1b0a3ccc01182e309ea00b406e80330062361c629816b00ee34d42b481e519e6360417382ed05ea35f47be8d91022225ea03bc0151956002c01c804102d6348c05880311b0e001468e85b527961f1c3e885c30519013e0da800a8083124424d8d850aea362a00ac0b105c6001468e800d1b0601240188d87001613a400a807708be01d43c880a11b0a3eac2e08d230082013c6c78d7d00ca284c33740a188be001468e8001091e13d46c58d8f27aa0194691804f01b901de0068d831152003403882e3000a360c00581ef000201dc6c284f51e6600b406e804f02e901de0028d1d009202c403a879105c600c46c384e9000211047d585c10cd2348c0208d7d009e01dc27c872104ba04e203bc66f1b1d013e0188d8703c64f6c0504039816200346c180391956013c4548406809f001468e800d1b0601240188d87001613a422f80750f221e5c40487f71eb636142478d8b0c0e40f201cc0311b0e00346c183f70016001468e803908be124424d8d8526f2362a01cc0391a4601046be82e3001a360c0028d1d009e043c69a809503c621346c2840708c6018a027c0391a4601046be827b1aba02ec058800d1b06002c0e680311b0e013c6bb82ef04423644520897b0fae180c0fb404f8072348c0208d7d05c600346c1800b000a347404b804f1b220bd46c081e9109a36140ef806382d6362a027c0311b0e002c2748a1312f6078c301885d1a69010600082e705ca0ba46c08d771b22025c77c4039817600c46c3800d1b060fdc0028d1d0092002c0e68091021a3e9c797801519560a2c67980411afa0b9401c8d7704fe0b341584041809a09ec6ae8221015d00e600580311b0e000417382e505d236046bb8d91037e13e430186070a7a126c6c540158f861e5c277400d8016001468e80151a4600e47d387c30f2e003495f8caa801b005469180051a3a002c01c8fa70f821f5402080b120ce180c006845f0062361c000828b19e64ca429a8537065213e40994041801600546918039000a3474086800d08be00c46c384e9039a07bc0488c5302b205dc07180e91afa33cc655804d265241c470582d30652301201cc57d0071005600680151956013c6c74015807205ac6c5811d001b00346c580151a6a025402081e300c600c46c3800b09d207340028d1d0002018401d80e900ea1e443cb8809102a32843eb82e303ee037427c84f51b2236141fc93cf2816179436e84bc8083002c0028d1d1a460104655803b01d201d43c885c1007101060068d8b092a07bc2f78406802b00346c5800b0062361c0028d1d021e16d489e93cb19561f2c3e0816b1a463c8c01c400d801607340f780051a3a000462985810c0e009c6558053092e05e400681f701c603bc6798d7d1d7a4ca41948cc9002a14d408d9364801b002c0e680311b0e001468e87d30f9206dc3e9879f001a000462980051a3a002c0e68607004e32ac24b93291992014c2c08ebd03de05e408d8015812600c46c7827f1426) (ReplayFast.packedGroup 6 0x497c3a280531f1e177487f400180b2083c13d827700a209548138f3d1bfe1dcc3139361041e1b248f5804f05fe1cb4299852b00ce1c2c301800100de01a41b08eb9012a005c0c9942701ba19c46cb8d591b661fcc6dd40699b4636d468790c520b60bac3f7406780b2083c8dd405980b20d843984059809e4a0402c85f90bf61b2475c811706c23d343b3820f009e1d3438585df26920bcc31682af12b2025404986591b4637446a38d5b1a1e372c6eb81c700ce139c2c68aa922e63e8c6da40598eca1b2430c872d066a1c9428285e3041e17ec3bb80591c1e3d9404a81b902ca4daa031cdc910ae22ba02cc04f17121b044eb8943196a266a027c9630c76522c36493ab009e465c893852d13ea1bb460b88c70bae18a419a88c2809f4eac31d86c9291645e432f89f5019e406412f82670dda1c84463940280971b0c77a8266809319bc357404583e615fc3094043950e010c72f8a9a80872b744ee40418d6a413a01ec0330046098a01dca9f192900c63638ce6802b1d9400a40278a8216f200acbbb002e1d7c3aa8ba2801b4e44360400b8a520cbc80340098bb60e5a002c5f5274a4cc2000c001001a360c00588a9195500060028d1d001632ac01d80790062361c000800d1b060fdc0028d1d001632ac01d87930f1a012a000c0271b12002400a8455004600346c180311b0e000462984d100ee33ca013c0311b0e00346c183f7001632ac0768479099a3d748924015801a360c0058cab001200c46c384f50a0236246c684791096068c20387910bca3a7a006c00907f6115490e80090a021de2005c0090016354c0068d89002a362c01383fb091a059c69185c50079009e00a8d8b001a362400480311b0e001468e8d8300920fdc23a84cd0ab610844dd88050b661fdc6c780170b3a180c1c9401580161a2a006c0090922002c6a98001041e3cb2004c00b1aa600340b38d85195623ac0028d1d007600240188d8729023612004c00b1aa600340b480151956002c6a98d851b1611c42ba8d8d004e083c00493170086013a004c01d0016354c6c28009008a33cc6c480590082360a013cd851b1615d46c680151956002c6a98027041e36146c58471009e003408f80051a3a00ec0058d530062361c6c283f900ce024498b800919e6024c0d080451a6a362408780ed008201d46c1879107fe1e0c10e8034809f362c3b38b84804f002c6a9800d002a36146c585751b1a009c6558471000a347401d80311b0e0fe4033809102b6010c98b800919e6024c0d08d35021e01146c4849f01da0ffc03a8e89006901161ea893e8013002c6a980311b0e36141fc84e7000200248c884f71c621e4459185b30eee205486584bc808736146c585751b1a002c6a98001008633cc00484f71c62176c9bf853b168a24fa021c00b1aa636146c585751b1a005401881a10366174c71884a4804f002ca368d52802b002c6a98167001b36140058d531a460054006857902e6362a006c015001a348c0188d871b0a009c9e7800b1aa605cc022403987224d12013c0051a3a04340188d8707f2139c0008c531016203c40b87c309763c8c87794710d3e363469a8d81012a230c8658f590722242a00acd231b0a00c46c380051a3a32ac01d8015135e00e49e74015995600346918d850afa15e46c68d8b11d6002c6a9861b03c2001468e803b0062361c6c283f909ce00546c480ed00ea1e443cd8809102a2094a058eb70976009c28f40418016354c0f080311b0e139c42580ed0f221e6c7d58815104a263c424888d004f1b4c2d992851b2100560058d530c3607846c280311b0e000427b8e310a7616cc6c78eb700ca20645c48ea30cde502a006c0051a3a348c08680311b0e3614273800b1aa60004629800d1b1200546c184d119e6024c01390cd014a363427b861d127e14ec7178ec5240500e640788130f861e6c0349346804f001468e810d0062361c273800b1aa606840b98d351b16073c23185791e3a23dc3d940159a4600346c48d850016354c000801519e6009c6558497008236340eb80388083187499140398016354c0138cab02e6362c2bc80051a3a00c46c393470f8a204c08e93ce804f00c46c380270452362a013c0311b0e002c6a984950c460a3447581fa802b348c0068d890062361c6c284e70016354c0028d1d18a606840d981b11a6a073c00a8d7d004e32ac01d80eb0072362c24a86231a4e14d201cc4710af201d447b8790804f05cc75e827e802b06c40d9805911f20b4c7b686210a6a49ec24b817a801b001468e810d0062361c6c283f900ce002c6a980910002133c2668cf31b0641dc0d08d35039e003407680f3195635f40b982c905a2362c6bb8d5d0af239041108f2e801b073c0028d1d021a36140058d530062361c00687bf0f821f24563818905c616d46c681e113e614146c882e905de35f41648d76801b073c28480051a3a36140058d53268e15e46c581731956302401d8ed700e9002e0028d1d001607340068d8901e218240fb87d50f8200546c2803903750056006800919e6009c6c1800100b202ac00a83fb08724e8c97b4039801a36246c28039181211a403140398062361c1fc87951d4600346c480f1000a347445e804f266a32aa013c00d0016362430480311b0e13a40e684cd010a03c428e88210fae07da00ac00b001a362430480f10062))))) (q (q (q (ReplayFast.packedGroup 6 0x2260568003229e02dc044924c816f03ac8de874b1d01022604492f5054a27ac8a784ff031e24a2056c3b10e9602e409e400f8cda3462001c3b10e9602e409e8003017205641d8874b011a0244047800f0bc2515448782cf249a34fa007c08d011e003c4d188cf1fa22282007c08d011e058c464400382b2029c05483b1056a1d2c056800f000602dc044808d0122023c05e8177249a34fc16682c902e634cc07a8d430c960e1c12287db0fe20c5c925893d1f9e269a0b9c0890e9605640bb83b10152029c05e808d0122023c0b9898b124626e20bbc0a701520ec488f9037120a0b3c2fe839907a203720b9c089076202a405380bd011a0244047924d1a7e0b3ca2a8172817b3fac152835507320f4c05e4173811a02440478fc312b905ae4c28fc1002905660d483b10e9605643ba4155835609aa073c0e7204e039c044808d011e05ac0b980b9117e05dc4ea8e450e7a055499c86c7054a0ef20bbc1771f9a27020bbc173011a0244047887d124626620b9c88702e627540b580b9117e02349a583c111c505ce19080e682d7039c37f830b0116023c19282c1110d059e4cc808d012216f42a3898081cf059c073816b02db26640488e07130105ae05c808902d6228471b892b119d05ae3b385a702d302340488fc11c0e251a0b3c0e7011a02444c2896f0a8e16f20b1cfd1112d056605c800682af02e445f41559fa2238a073c0b90eca22fc073892b11c5039e1cf83c1087e065c9808fc519de0e643bd88ed01ce1adc195413d800e445a081c7430a9e152c2a6813d13be040c01a4153821a02ba0a4c71525761832090c0170c96512c7878235017202bc3af87630b2a048409c41459d7600141e48b68827b00cc3638649027904c604b8130827b0a8c098c6bb233a1afa092c6390991018e03286c1046a018a04acc3d0ee901de4638e7280df0b5c1168280808701dc02188b500ee010c5bc8077008601bc1308219280603ec76d406f924a244a021cb490172010c03b801700de025409289730ebe2b145ef4095812a227c1ba875f158a096204acf970ebe42748728f370ea608d42ad813112922e9c1f5826104e224a48fd406f8086005c5f08ba90702006a021c7fd002e010c09e8374808701dc2c085df041e18b43fe80170086025400e8d63165601ba021c077041e1b0411a85df0002160431685090ffa005c0a483d50ef61b4438a8abd008501de03b8145108602e43ac815102dd051603b886501721d640b78b43002e42748728b490ebe3cdc11a87530ab60e9c5d34121874e096203bc141002e05140aa8153046a01dc128812082a702e40a28153015d055605c8145015e054600b813c828b02e42ca858b080e05443608235028905462c58595080e02e400b8077046a054203bc0770b021d3c00b91a71dfa35fc2178b6b04e609445d94153802e2af20a8cabd003642745404145802e2ab43b7875f157a4ea412c40778172005c03b86c1129a08d455e8a5a80ef160403b83b11dfa400c00b8145169209445f041458b0227143a392ef081e005c87281450b16287c56c8bcd052a48348588b86828b2d245ea40778b0227141f480771dfa103c2f0923f037a07bc0a283b31cce05442a7854d049e1b020a8c01702a2054c2c586e717c1054e00b920717b1054600b90e516920f7c58641458b0227142a6854f07d23bf42f09277247e00d4134931680ef17841d58076827b2d1c36041338746485c1e7921522a2079c6f4877a826329c4a258a16825b08d41d34121a3de04e208ec5e10c2218340f7858103863bf408dc09b174904663798bdb2735045e348819282273a6c03440b38d8e02ca088c3b1121d04361ee8e9b061608d49f082d88213268489a41038762383207bc005108d015623e805481eb18e4a2240f18bc20b52077c3b11c7903b60218ab081d707941c740e988be0e12073c215042103360668a7881c3099c1448e02819f4b640c940bf96020c4c50240bba72245e2025c04b22f102ce8e984170c5e3862057c0af0eca2a72057c017015d02c673f8715099a1942057c75f0eaa29fa052c74d2241021667e90c90f5901a60428aeb236a01a2042c017240e2b5a03bc20d07d206f2034cac10eca2bac8db8ad6800b001499885f511f60fac875909b04c201a410386a880d317d4002877d07d64cc484d8ab91cc100161078e61128a16ac03b9407041e39840428b27000a01a2050c91118dd01de9049331213601dc1078e611426021418480dd02020a141b78174810b13e49984005841e17d43be800526620794584870880ef083c4a28e6102e2175c2fa909b000a4cc427c80770b9a283c2fb81a5161219d459e900d09821aac98d8e8720321d3448893950272020661880799902119c63e40778aa2083c2fa85d70232251484d813d02ca27e2034cb2714a5019e070904319bd01666658d6480a717f427f85be809f3dbc72c40018002083c027852d1cc1013e02780010bae1b2402985f50b99013e3648f9d009d014e2a58fee809f00042eb820f009e49ac8ac86288003014c03386c90b46000432f806900b210da039cf510ef901660168059166500060008059041e013c301863923961de43be8fa3050a2ccc1b7809500ca331c6ad8d47192e34a2035c0b914c901a69a8866080a7016410785df0c4d00060338059041e1b243a680010cc2) (ReplayFast.packedGroup 6 0x2ec42d28655081e15ac3a1854d0992021c789400b80fe001c0048139236a2ff400580b9152600a411f85c7145900a60fe8ae501723a6c549400b933640943988bf717622f4c2c192ac801300244fe8001017200a40058125236a2a4c0c98a2d180218dc6df91a715c900a68da899a80171b2403e926715a6002c014804b001900a606383d3005101f637c831f0e4d0036364807d1d724c82004c76516b1001e0038009016a2fd472f8bd0801302e40048a59001a04e2004c0b9001202444518a8b1a9629b45464091801202445708001024a29b45714091816a002474d82350d822fcc4c680170ebe1d8c3a985810b222fe45d78b310991002600b80b90012290c468944b13da1ac457d8ae28013005c048833b00122f2c4b38cd8812302b405c88a3024227843af86b123ad001e003809114c604e40008b4f1cbe101a048c0910d820f3c08f877a814f0f3c364800122021df493383630c01024605c8017079e024473a80eb079e39d400b80b901ce005ca2580f481232a44515944b17f5001e00b8e5d000d01fe03f809106a201fc04880b5014d02de06480cb166902d630b89dc814f029c5f98e5f1799029e05e8691014e02d405b8e5d1e6e1b9c207810f1e922b3a087c12711a2040ca1940b780863d1a05ac69112d5029e348896b017a1a447a38e4d024e0944965409180fe1d9404880a713ce2b92053c765017a2d6474d8235176902463b2807f017a024472e8ae506760d6c1d880b5046a1b1c5898d3b17fa397457280b7051204f4170823b04822e3c0868fd1076e043c001809b132e266c053818916721f2c5fb87890a26104426d413d93360c2c1938b3917ee2e3c844868502ad02de69d8bfd0d8e266ca2d81930d0a0ec4788830b064e02dc59c8bf6816f42245c740b59d3602d41528ae481231d9403f80bd016e024205ace9b016902460488bfd0b76064c74d889315c902de3b280bd16b202445fe8235180218cc1d381930d0a43543698e69171d024660093a30326492c1448091016b295c5724091a746064c600924b05121b4c366874d1d3608d45c783b126360b641328bf680ff1d9403f80b7012228b4589813d016a4a6c3bd40b59626056c05a91a71e96305c7b940b5816a28b4144831302c61b1477541638512064c9258c0082b71bec8d3413d8eca2c4c05b8bfd1eaa28b43688d6d1126064a048c07f016e02f404890df027a3d54368815b1622005c937415b8d82047e1a683cf06e61c1c3a680b506061d247e9811f14e504f600b8af9027249bc368875f0ea6489c5a9409180fe02dc09e8a270d82096c3a68873069a0f3c1b9837102b609b46b080910e0d05662f08ee4827b1a4407ac75f0eaa286a05bc765017a04f405b80f5145a2ff45728b13047e0c4c9a785bb1802055ea278192816f1d9405e813d01ea055c86f8b11002e0c4c86f80ad016d055e5a48a1a81eb03d436080f5145a2b948bc8c01052a492c1d3819281eb08d40a88a2d15ca2c4c189934f01ea300209ec0bd157e4e443b28b6116b101fe05e876500fe2d6409c813d001b003455f413d923238da03fcec700fe05445168ae5027a45e4600833b12a104f611a934081eb092c362863b01ea3dca091c5a5116d03d61ae8d0c80ff01fc5fe8017131a0f0c075cdc917f101fe03f806510e6512c4cd407f9d8e01fc516909f15c901fe34890dd289608d403f8afb145102f605c87651526005c05e40e79b922a3205ec76501722a4c05e875514f902f605c87650ebe2a4a05bcbf321122e32056c6170ebd02465ab8fd2811f0014605408d842a177ca0b8e33022900e6868803881170ce41ca404b8dd6012a044c3b3253a42dc1ed85e325721c6201cd3a30325003e5978b5916ea42ac5b14003800627743a98387289e003a017d1db0d0d003e0018009802e001e02187628007000c0038887001e039c483808b011e25d44ec8001138240240ab40078006001c01c8009005e275201cc00302cd00be00183b1001e3f344e0874d06d9001e001800711c5003e00189b102da000c003926911c5001e00180b9125622fa001c0e7204e1d9c2d380030b5e001c0b4894b12d2245c6ee8932800f0234048816a800702e400183a50e9604f2001c003000e003c017877900721adc683402f801e000c003802f007302340478d38805f46f43a58d070d6e1dec0f69451281d003e00380030e96003c68386b70ef21dec7ac940e801f00e443a400781721d2c007802f0112000c05c808d0122023c69f8d07060202b40038230815b0244046808f1a7e000c0448e5b045e004469b827d070e1d2c04680911d2a35343388d4e8113000c00780b90e960234048808f0ef6022469f8d491a0e301c70d80b51796089c7c690691a6634bc6a183db10c2222c11f8e0511e50226007803981721d2c017c1a70352001c3ba400f8116024468440038e960244045808f000602b401c800f011233e455a877d0ef24e9c9a680eb005e048c62b82b2811346f400780ad00061d2c044914f0efa03ac7404089801e00e405684cb0ef1003e01c80ad00060234045808f001e079c0f68ab519c6132c3bd400f815a00e400192910e962ad481c82c30e9218040458091011e33e406d85050a02191468d8d15001e0e1a01cc00301160244044808f19f20a841528ab50072063c05692308113022415280ad2499)) (q (ReplayFast.packedGroup 6 0xdcc63780ef02ca005c4888c6b032637145dc86851b8501ae3a0892080731d9401c404b8c6602c201cc04300d604e4597804b14c60234580874d01160ec436680391596393474d810d024e08d498d8b6317c602ec0448581017e400c5a140bf96ea2cbc0258a6316b2335c72790d1081e46a40c940398096298c04583bf16ea49a466b803881172814046804b14c602fc045823522f22dd409f8acb028e32a43b89273032504fe046804b14c6281405f808b046a45e48d3408b8096298c0468b011d36413c15f8acb07660a240458358811b04e4046825316e902360468acb0d3e279c8d3408d8096298c1d58ead14ca02345028139027e2dd40a3c33b06b64d2c74d8127030208d46548193226a48443b79278827f094c09c408d9d5a299419d804b011a0eac496832506b63a6c09f8127046a2dd46068f11165e2f8c04d80a9054645e426d840f02b2348209fc04b14c604e4052d3a3220e39ac0c9408d811a2ba409c408d96ea102456585df0c06012c531892d027200140528b59140a2cbc66b808d01360a5416084d71952190c70a404b827204fc502804b021d04fe15a800f0271047e31b811e827b0d4c154413b815e3cac03440858c1a02147c241378e9a1b149a4412197e21a145f240e58bbe0442042c50d0a2d01ce3188637183901464fd8dae8023004410b86fb0ef60f8c1e0868911f619041e3808512d900461298fcb00861d940c990570d3e02e41ec812100e6421c6da813700220a1479e80511a1e098c78680e5043a368c86287e6802308d41128011004a431451a85bb147904de6da828704fe35c479e80111a1e173c6d1407382421d9402180b900e635c4a0e8d9e80e702e401e827500e600ac00e826280e70f9419880430eca064c03980490402374a090c065040a085c090412587922272090cdd322fd047e3ab8e16822718f431d90130d9a093c01a8d790ccd043e075800c8213013c5af806281d70e8c366887d288e1d146ca804f01d61df41e989e3065e401c07d8d3081d70e8c00080ea81fb044c05740eb99f61802070c5ff0ef9029e0218765160d01ce3bf845c80c7013c06e8b890e4e0bec3bd402f982228c49a78068801f1d945a2800101c2012c364800f0b62117c933832d010e47ac53b802f1986043c0168093013201944ad8dd1198e368c6e58d0f03f62d24662400f8096029c0008063147e03845a1800f0cb225dc3b0400f8d92003c1eb877d03d64dac00780c70d9200040319326801f1b24027804b01c200040318b450e9a383c06e872d23023b2c0808fef001e1d140758e4900e605f2075c5db222e174c0d2817e801f1b240708063168a013c7078fef01ba1cb4080800100961d343a4863d01d6394c2978ac3001d03ae54b8286814f012c8d34063805e018c3649267168a0004070804b1a0e010c07e8a771312057c06e402f94ee1b249338b45009600bc65180eb014d018e02580b9000209c453b853f0d92499c5a280e1010e279408480a7021e018c07e410f95ea113a07ec06512ca03f2084c6c90096460453b853f24ce2d1400080e101d6010c0328965194603f66628db081d726242a980dc81c31b2407093a90ae1038607086c90e5a00049938101050e000407086c90e5a4c9c08080c3009e3b2c9b98a9701d62a62070c6c900024dcc02780e1275210b4452895b251603d639081070ef61de40f682fb027e424c30040eba6e604dc31f865f0ace1982070c6c90002013c6db87250de24dcc902804b01723674070814b027603ac42a8d6b0ace197a070c0f50d9203f407081b881fb3d9407c90770ccd0386000804b0d92013c9b984c51b6e03d488e8e0101fa36740d3819d07ce05d443381af0866038207ecb5111c103d63648001009e36dc39286f1240a012c05c80771b3a03ae0318658801f101c5a4800e809f1bdc02740e190aa4c7c707404f92021c92025d48b0dd63502021c01713ba1d8c3aa8753008602e4070804f15062a0437d804b01d61dea027c0170ec6010ca27804e81d70fac00280e78df61d3416593e506d23a02027c0e113ba05445ef404b802e1d8c02186fb0c821d643628de5009e2d0c89c86c10212435c79c82270095013e00b876300861bec1658de50d8a1a24027858113ba1d5436093fb044e101c1ce8e39146e09dc46d40e181c227743aa80170ec6010c05c8753289e2a0a070c0170ec6010ca2780170ec627743a987550e661cbc1ad8581024e1944207855b1dfa2e9a027c04f002e03843b1404f93ba1d4c3aa80170ec6010c3618f6f009e40945e18cfe809f005c3b18043220227743a9804f0692171c0a3404f802e1d8c027804281c3010c04ec6eb0d863dbc3948b388007000c04e40d780063c82060c0031d1902f600187ae816b000c3c340ad80060302048c0030f5101fe001883e8033000c00c407d973a285414a8acc80971d342c08043094e1b14a4582cb08622bd47708b988053144c90991790da208d4070400b9b7a43aa004c9bd10220aca003c07f000e002460191b514c5002603f8007001600240278138801701fc00380090272002c8da86cb0172266c5498c0117fa28b411f804b005214b403e85a51b72223c2fc80770e561bc45c480fd13c901f65c791711761012e014876f01b2035c4cd84b680531dbc6008b8f01722a4c3658a2d047e2f4c3198bf7253e) (q (ReplayFast.packedGroup 6 0x318a02fc7510e961d3401d8235079e017a033cc6f0e261d2c02187510e9a00ec11a874b0eda485402fce9b15e5017621a8c7c80b7005c34c40598d0a045a01fc55b1c9900960128037809a0a1a012c025009a1d343b687690ea230a4631805f006e089463793f9007e319423980590cd219b463884f9060e1c2402d88950f0a0b7202dc2b518521cf43b486bf059a21ac619405998c6017c01f8c6508e6013462f874d0e9e22ac1fe8c672816204c3cd807a807f1d343a784891e0100de0268284804b0094026876b0e9a1db43a5874f0ed21d4462f8c2918e20ba401f828518de08943878fb308fe28243c88039056a202402d88d3012a31942478c6b0ab624c408c4025809a0a1402c84f90e9a1cf43b48751044a0c1c01b8025059a017435f80710e110176207947f201e16ac2514037860e089402c840f009a1d343a8805d0102098c66a805b006e317c6148c3318b201e415c80668103103c026874d0e821db43b482b516fe0b743c28c830086337433492e50b0231bc6f380df081e01343a5874f017e00e433a91e307e6317c6148c6518663ecc01f87910f261e64404879f105a111c05186990d3613b485b8da480e319a4637804d18be30a46328c67007e3eda02ec74d0e9609c46378c3318ce13445ca4059809a1dac3a6876d0e961da43a882850cf2115c11280591866317c6148c6f1f66244437a8793091e1e7c635855b012a016c15a8eff1f5e1e146334059844a1d343a8802501f6024c22b873d0ed20b3435f8b39201d013602c8039013201c402682fd18de02042818f29011230ac083805d1099022602680810a0602243908b4a811331a402c804d0102140c7948c6f011600e2040c08118de013402c874d0e7a1d2c33f89110e4203bc02680590e9a1d2c63789110e4200e42358c68809b01c402682791851013604480590e9a1d2c3b4804d0d1e0282026c089009a016401c874d0e9631bc488886f0652064c34a8a3281131cf433e808180b201c43a6874b0e9e09e46188017086a348461540718e9a1d3c02c8435010238e403880390e96036c06c85b10c0602245de80ab090a041c63c408980b200e43a6874f086a036c0408e39009a1d2c3b483290d1e459c044808d14322a3c51240ab990a322c0d18c7c8113013402c80390e9a1d2c3a78a07142a28348d18a108103016401c874d0e9e10d403cc071017e01e2026c05900721d3439e874f0ea20ad4026803d04f6471c13a921f08b20202026c2b500b20224055804d01623ccc01180e91e06309a074c05901623ccc0118f39007203a423f8f03187503a67818c3481b7121ca3c40d998f611fc64740b1809a016401c80b12652020604080bf817e3d1461640bf88ca11cc61540b1987630dc2398c26809b30cc0268f02815731a404480b1056a016401c8f3d0db603e402c88510156008c7a0805900721d2c3a791cb0b622f9a058c0590e9a1d3c61c80b1086a30d2058c059007211dc61d408981620ad402c80390e9a1d3c06c80db017e10d40748107011230aa083c47f08ee30ba074c74d0e9e01643b5809b056a02c406c80db017e03bc21a82f700721cf43b6874b04f2318c23d847701d2321c90f817108a62d9a077c0390e9a1d3c63f8477191102fe02c80390e9a1cf43a5874f01de02fc63b847f185a09e433f80e881b7036406d8c8101df0bdc04c80591e6638e442694270066501c8b382ac81b7016401c876b0e9a1db43a78c8b086a31f423c847518620d2c64740d980b200e406c847308ce02fc63e40d998de016401c874d0e9e119423580d9086a31e206cc059007211bc232809b0ed61db43a5874f017e30ac63d85b102e2188c0e140bf80b251da058c0590e9a1d3c21a80bf00b21d343a5874f1a42005c62882bb18b9026602c874d0e9e1d440158097003a00b4049843b0162098c04c80d9017e30d206cc0590e9e1d343a580c18086348205fcc4f0576316a04cc0b10e9e01643a68769012e1cf404c86bf00ca00e443d888121ce21b2058c0d100b200b422a876900ca030c01c876d06522e4c29c827b1545016602c806518dd01ae4218dc280b3016405f806a811b005c637406b808601648de808d0b02021c02c874d0e9601ac50e84f70a0a12848df840f032631bc37a80db0a860482035c08d0b02021c02c806b01b21dac39f85cd01821284207850708be1da4933874b03261d3c8e7800701de02c406d90d481df324406dc55d0de9023602c80d9011a02fc73180c194261de205fc451089a256a046c4f7116101ae06c80cb01b6149c2d58cc11a56189202cc0590b5631548c6808d0ed61d7418e84b680b30234185874b017e383c49480ef0bc6010c03b806b00b20ecc06f8107027203041ee8b1481830ecc3a585e306161d346238c4b01820f7458b40c18bc60ecc3a58685032623ec3a8874b0e9e0c2c1ee80a714a2240c58789f11636395481190c30bd617a4149841f082604a414780c082731d2c18583dd163903be021808d017e383c494806b06163e4c08383b30e9631b46378c690eee0f74638870d163901ae03b80bf1c1e02343a0877b05fa0dc41b990a300d605946d540bf8e820dda058c74d0e9635a45f2408d8eda0e2a045c47718c502262428c7880d70be413c806b066e032c08389e480d705fc1b7832900d60be43b5874d0e821d2c3a7827104ea) (ReplayFast.packedGroup 6 0x1df44658bee819f0dec05c801b0196010c05c801b05be3a6c51d800f047e017a065c04315e2309482783df147607bc1d8810d0ede2a9a062d1e9000d02fe2a5800680331f7400c40b786f2038406e40b38a9615343a186c70262040a058c8e1000d028e06380b6811f12a4040c5cd000d01ee8b2800680f30c3c9d8406b8d5a1dea030c4150071017e5cb805f181601e403585e10282001c5f285470bca387460e806115da035c1d880c50c1d01e602f8c0b00d6001c03d8aed00c201e203dc0d900be2e5c03d8bc101722a9458b8c1f181602041d885131c9a049c04680a30302340c0e081ef01364a7401f84da811b1dbc35a810c80f701ec040c0b1016501ee5e0806b000e15145cb89c300f630746ec8e1d0bc61ac43bc86d10d4501ee03580b9154a01845e58b5515da0ecc9f082f080bf017c04083a080bf270c5f2820f0bbe00145cb8bc100f6018402f8dd9011e1b3c72b808d0072178c96a8a02811f00141af88c51a4210d42638dc080f701ec57640799bb247e2008c011203901ae03580cb0ef901ae067806b00f2307a035cb970bc649a45768005011e02fc03590b6819f49a405940cb876602e4552926915da032c58b85db06760f7474d83df03de0e0c55382b7076228d2065cfcb0756176c4e180d715da065c8d38ccf027a08345db8fe9006902ce06b8aec8103168c0a080cf22dd01ee5e08603011e0dec4e1807b162e02cc0338081011a307c51081250bc6064c05b8aba8167001c87085e3042a0eac2ef90551bee06042c081bd282e3fa40aa407b8c06023c1ec807b07661df42f180b3011b180c04780070bbe02346ec80ca80f702e45528b170bbe01ec06dc3b1046d01ee05c8aa5162e0dec51a904f2666307c03d8c1c81af035c06cc9c307d9035e51a8b1701722a9419d8e9b0166392c1ee40cb9f0a2f02062c9c306f616040628aa5076243d406540cf8bc2270c081854b12fe37b2065c9c306f6178480192db0ae6247c081840f0136376426c40c5875e053406288f125b633442d48427029d02fe2a580cb0b0242dc2f185bf095221042079433024e053405f40cb8a964b6c9f78127017f393455240b3946a2e5c58b83b7076a0ecc1bd89bf0ef61b440598c1f2282484c7b585150a16035a059cbcb1cea307466980ce816301848d340ab994a1df203cc3b10d9601e2030c3a51cba28d40558b170162001c66785db00c2307c18985db032e0e948a083dd03de0ecc7f483cc81630f3c5f283a50efa178c90c8e6481570f044e185548147144c050c6b51d5502663b28043161d025600280068007000c072400980060022046c0030221022e0018e9480af000c02b40898006243a040c0031c8901ee001834480f3000c88b407180064c6a033c003225d0186001901080bf000c9a4405d80060e22026c0030e9100ce019802d0855009600191df16c9001e3b28006801b1a3401c400780860094003805d001a2ff46018693171e105c02690e50166300202ecb8f001a2ff420b8235009a0ec4365832905c2026c8aa84da804b2e3c0068bfd01720094549404d81722a4c5c7800d17fa28b411f802586b21cdc32a840f082e106c01c92291761005e001875a801b005c00683bf01d6300c0268c00801b005c12a8025002e1a7c02e800d1805017600b804da746064c12a86cd07621b4c96c828905b20c2c38b868d000d005e0078c03145a2e3c0308b13009a300402e804d180228b40078c0300c22c4c1898b8f000e14444cd8b390196017c00b871a80bf039c257404d945a017c572800f180601845898b8f000e14440269283244d01861d580b9152628b402f8ae5001e300c0a380bb1801017e5168b8f001e300c4cd8e371626469c09b805d80522fda026cca9032500de2888038804b45e460040178d1a1a5c0c94003804a00e4001947718c611ec637400398d600dc00b8003009a1da402f872700c2009400b91bf009a1da4393874d0e961d3c01c891119163204230805c80c3040430c8f8a80bf00dc001849310e200e43a6874b0e9e023420c8c62806f1de400bc02518de005c3a580390e9e51dc631847b0b6231aa00bc0030e9a1d3c00b8c69004a00e4637847708d6318ca338c64804b021c0014017800613e45a5874d0e961d3c01b852d007231bc21a8c63002e1062001c003004a01343b4872d0e4e1ddc02f874106e5017e00181eb00e200943b587690e7e14c4296810880ab010c5d640039852017c012870b009a1da40338c5f18da01e462280710a6214b40018c6b0c0e01842448c630e4e31bc02a80650f323be43fa831b18c101863a880af0e9e00546358c6d0e9a1d2c632857500d6014413791b8800714c40268c5f00c21c2c3b4848f0e4e31bc632806509da3be40018c6080e330a43a6874f00e101e6012805f00ce0774082876b0eda1da40b0923f00c5019e6368c3f1852017c03c85770afa31ac632848f1e72019a03ccc2900be00943a5874f00f201ec2c08b4302fa05ec22f81ab186646443c887bd25d2067c620407b804a017c61480790e961d3c63585b1091e125463292ab18c501e63a6874f0a5a01c621a80678072318c23f8c6e80bf009401bc04d28f500960268285004a31a401b8c2904e2013462f8c6f00862954112871300e20ad4033805f059a318461982e71a0101c63a5874d183e1d3c3a893f9193e)))) (q (q (ReplayFast.packedGroup 6 0x1a01ec5db000d00ce2ec8006805b1d94052402b80024a4a011c023006500961d2817e803b103400340178b4a15aa007ce070279002e2898120801305bc85b40058242333409240018eca27f400b8007001600140bb801b001e010c004801d000203948cf8739004a32cc06a40018016003c0218009004a00044fe801b001e010c004801d002e001c84f80f70966381c0b2401d802e001c05c8009001627f40ba800f0036010c7e184b3004900264fe801b001e010c05c801d002e001c36587270da2002473f84b302410026000800b002e001c4fe801b003a00ac5a285c700123a6c11a806c805701a40a290ab01cd003e4fe800e803b27f400e800f821e003a00ec7650652007401e802d066a00aa016c0430172002c000813d020a05bc8a480248057002c4fe802b0086006c0008017000e00b40c0804901b249640124049a13e032c75980f6807b007400b8169001627f4194802b0086006c00380771f0e178c70e8024805b005c0b4800b13fa006c0038f83009e0de4055802581720494073909f024100761948001004a0074391804f01e900960058765005600140bb80ff04f20014043815d1cde2e24024401d800a007401c8e6f0269007600285a513ca34ac7c3401794c2005c849802d018e009470780170b8e005c849802d0172280446e401794c2007400b802d018e383c00e86c9002e00b43b2805d007a1caa02ec005000214c40808039284e10d42d88936807b007436480050eca005c01686cb01721c7402e9061132a00f4863405d8172000402e8869218e10d202ec14300ba1274162803880bb020c2d8402d94c22d1405b402b8172010c07780d7213e056a00ec01d004b21f4007401d804a007405c83b11109009605c800b123a001400e876502ee035c00d807301de36fc0ad401d803a29845a28005000200ac3be85ff0a520094031402b800a00041bc824d004b040401c9427086a44c449b401d94c21cb400e80250bfe383a012ca610e5a0074708877c803b3134007872d0e4a2984002801d005a117421e814304f2176c9bf89790e8e19da005c00b19462fa48d3400b80ba00042ed8132800b1bc40028cbd02fa0014378872b0172002c015801d04c6019406880c30126025c00280010a6e33c48da80ee80171bc4002872b1cea002c875800100ce009449840678e560f8418293f72589009673e8ee2800b00948da830b1cea0ecc03383c50009019e012800b04ae383a012c00b21d6019c01285fd1c1d0096033800b1c1e43ac03e86c325021b2c3b78e7500ce214c6a5803906160ecc2f180010172140450583330eca001c00d8187008612cc0bd91c52156143c02a813d0196009411f8d7280fb4094033c6f10002030c06885370e4a005e7b7806501721b2c36487650036010c0b1909c800b0f740a74001a04e000402180b9000a04840338125013a006c319801701ce01f419d86a4800b027445a9027000a001c00d84b302d20df48138005000e006c25980011326010a0c4c121047e04920c3c3dd022d05fe1aa839a82fb1b2c393417b827e3b9c0894179832a001a02fd3a302ed010e021805e80e7010c039402f808600ba0a3c043028d029602180a480fb010c03e41778086064a0bac043265d05ce02192b082e3010c6ea416d808636920b5c04317c505a602191ce82cf010c9ec41658086420a0b1c0432839058602191d482bf010c4a1415b808623020acc0431175055e02189ac82ab010c4d94151808625f20a7c0431211053602185988297010c5f8414580862b7a09fc04317b904f60218a888273010c55b413780862c52098c043170504960218a148243010c537411980862e2a08bc043160504560218b9e8227010c5c8411180862502084c04314a1041e0218a48820b010c53d41038086286207cc043147903de0218a3081df010c44440e98086304a073c0431599039602189ee81c3010c57940d980862b5206bc04311c9033e02188de8197010c51240a3808627a2029c0431791006e02180b900360364578833b014627fc58d8053019e017c8cf8a3b0b8e345a029c04300a628ec4ff8b1b0172006c06c8af106760d6411f80cf00bd014e02180a313fe2c6c6088053178e033c02f80d71739014e0218bef0bc20ec461280a313fe2c6c60880b900360364578833b01960d6c1d98127173a144c08e85e30bca1e0400380531165037655081448147010c06e8b1b0146001406c80e116ba2da40c680f681c3010c00280dd16360eac07080d9018e045407c836681bb033c06e40e1808603740008c25014628ec0f7821522822c6a06ec04301b22bc405c801b014628ec84f805e8147010c00280070172006c06c8af10676275c0518bab00be09845f782490325035e94f8bee819f033c00380d901ad033e021800524d2304457880cf0766037451d800f0ef6010c61286d12426144c5ce40dd8086275c1d88ac30226511a06bc5b301ba043c02185b301ba2e741d882b515e2035c06783b51822192c05c801b0676309428983591c9a011c093808d01be3b447e840df876206040e08d03013607bc7e485b5277103760218af101ae033c1d9800f0ef61df494a820702ba180206bc0430172006c0028bab0002001c51d8c250626413c72683b3024e450406b81ef03020dfc90d81b881b349a400383a5242e06041e780d78086) (ReplayFast.packedGroup 6 0x3cd47269113081e26d409381030b3e15ca00ec0250039008e2db84d70bc602aa00ec01d01ae0fb200ec0b9020e00740738001005603840728069004604e401680430052013c00d402d8272413c1d9806901ce467c07f8339214500ae073801d01ca000407080dd0272413c1d9802b0ef61b4490985091c7500ae01b8cae8047039c00e80e5007a000404a80e100d2144c06b80cf07da04e482792131c12450417a81cb077207cc3fc87fb107a02b42758ec30dae05140b88841011a00e4033805a803b008c01580e7005a000400d803b00d20384289801d02ee492c36993fd05121c6402c830b008609546a8811b05ad0076000801b027200ec03480e10a261ad400d93a3008618cc289804f003a136c8728655013601f411a80871ce201ba00ec40f083626d400e80d8809f12cc7038144807700040708095096643440bb93a3008639fc36887790cd60512016c9350046006c01580e7000203840348513005a0ea406b901d1a220fc40f78145188600ec329804e805b05dc9fe8059005a010a024c77902c24972011ce5d00ca039c00080e1014a051401180690a263acc329818103de2732011c0a501ae1b1c04580430c7636840118049048e1582045c0e70002038404581270406103c6fd8f3502ed022e00080e10172041c06b8f971672513c1ad80c902ee0ce479a808b081e26d42cf8d0a814b02940018068814b036400080e701c21b1c05280cd8836444c42091b302ed019669d80431cba039c04a800100d2038403280a9a89e05da032c0a900ca0362054c0bf00663cd4033c40f002e26d2032d29f028900d61d880348063019c0184063841607fc5b98de30e3d00d668188f5038605e40328de301520b2c97d80630069031609380b9028205bc0128e4d02e100ae1d18e5d242a0f3c14e8893005501de908817680af01f4021401f812a007c00d80c509663b6c078809b1fb1007e093820f0bbe009400f805316f63b6c10d80f10b4606f405982c326524c5200fc025024e083c2ef854501be12a4001801f0ee201dc0c081b9019a015c71d862d00c2473202bc20f024e06e404d850900ae4ca465b937b0085033610785df25aa438c11880fb09f240aa03bc5450b72178c31385810b56035200fc127041e177c0e181bd030216e42f190e30c4e3c0c2d5801f019a01da06fc545041e177c7c285bd0bc606049b281b9037a1dc496a90e30c4e03ec2d5902b28fe13e411840c5804a006c029812701c20454259820f0bbe3e1492c85e303024d940dc81bd01f21dc4848829521c6010c8479329286a199205ec0c5017a010a062c02501c2427c07c40bd804a02ec070408d8a8236a405f403b8ef21c146c940278242192c07680a302b20c4c0468177007603fc8508f350b7649bc38d8a85015e041420789b50822107426682390dae145404a885909aa009a046c12101da028c189808d015e002c844871900fa1b449f3801b025a4d3a046c095289e424400d407f80e20414000800901da002c062816f215e010c03f80a3209e461c909407f82b62b4a038c10519da01842ae406b800203b408283d9002a0ec43638071015e1514035812701be3acc09e406b820a05bc2af404d8052028a024cb410099005603a85df0bc202e43b98001017a012408280a7002a014c03f86b5011a03ba024c03d0bbe1dbc024810f017201d40008f85208a12a400d91af02ee04d407e80e9046a444c03541358ede177c01e85e10172043c7c284a900ea411400d91af02ee02f40008aaf02de3a6c01f823522f2010c79a8bb8817b00f42ef85e10ede0124087807500d203640b88aae810b393401f812711fe136a005c00b015d01fe00a851300a501d62ef803d0bc202e4087876f00921dcc09080e70262044408b81131c9a41547c2812b0252060c000811500f20214086808d0766146c26f816b0efa4a5403f80bd0f2201d40438c9d11223e62042c03d0bbe178405c81210ede01240738117000204540988e4d02560cec089810f0ee6049407a904f2282010c35a81470c16021489540eb80c203aa099ce4d1d56049c0c085b51dda06e2087c5e30efa0ecc05c80010bbe00f43b780490ee6043c09985e5026e054c03441338ede01243b9813d028a043404c410f821e179409b813b01fa42f407b410f8132052c82780ca820305b486a40ff86260164844400b801603b207ac12103120d62035d1790085009601291a700921c1c1e7806a81df413c08140d38052010a024c3a500e20e9490b8049069a4b9c1e79151252a3e62012c70705120f3c012804301a651643bd40eb810644aa069ce5d0035009636683bf01de009412a870720360a24069913502ed034e36892d900350096069805f01d6178c1df801b004a12cc868904500a500961df801b01d60454369802481df0e9401e85ac804b03ac36683a5022a057c9d1825502ee492c144802505b22b4c185800d0e2d0356030912a81a3103c38040c781d2381c0a540c38066020205bc0bf006615b2055c5091f3e00da004c095015e000407685e30011029669d804280eb117c03a405b88be016a04ec45f029900e623d8038812f110c01c40938b1200e2041c58f007101f6349803880ef16cc73b40078ba2001a039c5d3000d01b62ea800680cf12fc00340658322001a031c4c1000d01762ff8006809f17f40034049832e)) (q (ReplayFast.packedGroup 6 0x42dc32b85e3017e02c406880c28017000c00e800906760d6c09380110a26001c00580b1001e160494e90b703de0f6c099400f800e007419d835b024e3bf2005c003003a002419d835b024e0dec0088513000e103c42084a9001602dc727801b0176010c0108f3502ee12bc8d786c71cb6429a005c40f108212a42c08565253a42dc1ed85e31d5616d40614009800e000c3018001001205ac08b80b90242007408c80931a4a02fc43380750022002c18981250762184c0f783db154d002e0058003000e04640048603000205ac29a8011001e05dc97b80971b8d003e11a871b148a015a004c00f000e4b24004400f800e002c11a81228017007405c8e9b02410026021801d002202e4090833b06b23cd411a800a800f000c3018007001204c40288e5502310026207800f0036007400480071d3608d40088015008635440154015800e04c4004801d06760d6c2ac8e9b046a007c326873b074e05dc3ab8118801f001c0048003003a0cec05c835b1d3608d409881290256004408b80790222007c8bc800f0086104c01f80f50c9e08ec05a804507621b1c08683b3076e05242868090801f45e40218f3500170e9c0bb4007800e000c0088513003a002419d835b024e002c00a80551d66194c0c081ef001d0056005801d0006002474d8235000e00442898015003602ec02180cd0ede1dc435a823680170074001800b0011005672784b3081e106c86880770085001e00e80090006001c005c0a71d3608d404c929f0b060062003c0030022144c004801d000e178c85b93b903de00540058084802b004400e80030c06001c2f193b903de42dc2898009018a002c007c0150006004468180410205001e00a80030022144c00e800906760d6c093800f0302001c2548fc9013606e40f786b507bd003e00e800300120284008400b83020282004c0b90006180c0908109020a002403f85430279002600480b9001e000a004c0b9001605cc02180030212048400884a9001212cc00d806b0099002e00e80030c0602e4084800100160484008884109520024727801b00d6028c00280d28013000c30180b9002a0424090800900fe1504040401f8172000c3018011003e04840828071002a03ac03085410012023c420401f8022007c00d80250086030403e90e4804b00740018603002200040b5801f003600940148b4306760d6c09380a7253a07bc00a802702060ec43668d03038604340c0809b07b63f447798fc8804f3a6c11a82b5004d00a6075808300c24a7485b85631082136c72a855d039a038c2f1812b095212b42f98541106601b43cf81812696027a012c11702623a6c0418235004a00a40068177274600ae0138124805338249fe805f0249009602180c100fa1cd200fc01d0176000c301800102d614d40088043086a030403e8dea8023000c30180b9003a000408a80ed06760d6411a801100a6052c5dc914900333954021840f196e484400d811f02ed004600880030c0602e400080ed003a0cec1ad8127016e160400c85e30b4a05ac30640198032004405c800101da007419d835b024e02c405f807b018606049158eab09fe461200cc001017203b400880bd076200cc04440118006180c05c800101da007419d835b024e04540a580c70966006c00a80bd0762183c2c08bb901664b6a001c0010006007405c80ed1c9a000400180e9003e0452001c011000624d41d481550715000e00880030036007400c8bab00860094014809900362eac02180950a8e009404a84b3196639fa014c095096602e473f86d1183601241d985dd0ef2178c77380db0279009608b8015003a02e40908e9b1c9a090411d812700f2009400e8111017204840af809504c205dc02c86d31e6a43449fe871707ee12d407984d51d560ecc3be88cb0231009610988f480471b3493940198172007400882b50006006c057811302ae05547268e9b008e08d4011802500861b3489a81772496003400c90d0804b008c05c80af003a3a6c11a800102ce0e9c02c4023817202bc00e8e9b046a3934023812702aa044c00880030036000401190e50096103c0b693eb136a1b440bb80b102f6178c13882570f02235c1bc4023846a05540ab8113056a010c366913502ee1b4c92590d10052006614c84b115a6091408580188023000c00d801d06f602e40128023015e04dc07b80110626010c0178235004f0a549258147046605da011c01d06f6006c013802b024a39344898127012a12cc0b08e13041e06040dc809b004500ae01380950036007414a8fd126660ecc60d8e150d4e044408b84b5076a25d48a0823d0f1d009e05c8109012a006c09084b3003a0dec0ba80a30d4e405c8274025804a05541f64025803a0dec06e4011815e427c07b4005800202e401381088007009405c8003015e00747268127000a010ca27817700b2040479a80bf006647b2002c0b9000602bc008801d1c9a049c0128155000a18ec00a803100c600d2012c01d0172000c057833b002200140128177027e1d5c2a3902100860054179402982d6003438a40258d8e46bc6f98f248007000c0024011802200164ff80b9000a02bc00e837b0172000408480270052010a002c00501ee009402192a3015100a6362863b012a45e47b98d0d13922e6a002c015000a009605d801c800b007405c8043289e05dc02c92a3000a) (q (ReplayFast.packedGroup 3 0x160058001000600440048513000e02e400e813d0bca05044a68043000a0ec408e400b800600240038011003a0dec01980bf001612a406180730bc6017452f400b800e00040018009002202fc0198841081e005a000c0030022002400380b9000204f400580bf001a12a4433840f108100360038003017200440048001027a002c05f8093138e030a005c0930cad00060018603000214d400880090a26001c00e837b0016422438c800d00fa1b440bb80430c7219ec33e8e390596006c116800f004612cc7038dad052a032a007ce39017e030c7a188668017007419d80030012001c008860306b6049c005884f0132) (ReplayFast.packedGroup 2 0x3b289ff0006002400e8011000a002c00080070aae00340a8809900f2004c04e929d216e07cc0f885e7001e0242009c0791052003e74187df1c9a3a6c02385a50676155c4e2894d025e15040218013030a384c8cf829b1fa1003600180090022002c0008513000e194c75981ef03020504914811b0371)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33563 : (runProg 6 (evenMask 217) (s33563,get4 s33563 0) p33563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h91 h102 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u84 (R u76 Z1428 76) 84) 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z787 78),Z5254,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1695 65),Z5833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2449 u107 107)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4240,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5384 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1835,(R Z6646 u116 116),Z1835,Z1835⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4460,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5596,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6988,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z599,(R Z4615 u107 107),Z599,Z599⟩,⟨Z1464,(R Z5714 u102 102),Z1464,Z1464⟩,⟨Z2242,(R (R Z7588 u28 28) u92 92),Z2242,Z2242⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z5280 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,Z5864,Z1734,Z1734⟩,Z2495⟩,⟨⟨(R Z269 u14 14),Z4283,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1054,Z5404,Z1054,Z1054⟩,⟨(R Z1867 u116 116),Z6767,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2735⟩,⟨⟨(R u65 Z430 65),Z4496,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R (R Z5654 u102 102) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2054,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2054,Z2054⟩,Z2914⟩,⟨⟨(R u78 Z680 78),Z4654,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1533 126),(R Z5753 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2280,(R (R Z7646 u28 28) u92 92),Z2280,Z2280⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z5331 u107 107),Z884,Z884⟩,⟨Z1765,(R (R Z6254 u28 28) u92 92),Z1765,Z1765⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5525,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1914,(R (R Z6843 u28 28) u92 92),Z1914,Z1914⟩,(R Z2771 u125 125)⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z4545 u102 102),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨(R u57 Z1254 57),(R Z5672 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z7338,Z2083,Z2083⟩,(R u121 Z2953 121)⟩,⟨⟨(R u78 Z703 78),Z4687,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u127 Z1583 127),Z5777,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2323,(R (R Z7742 u28 28) u92 92),Z2323,Z2323⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5359,Z909,Z909⟩,⟨Z1819,(R (R Z6534 u28 28) u92 92),Z1819,Z1819⟩,(R Z2608 u116 116)⟩,⟨⟨(R u7 Z335 7),Z4414,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z5560,Z1128,Z1128⟩,⟨(R u7 Z1984 7),Z6919,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2848⟩,⟨⟨(R u76 Z573 76),Z4580,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u92 92),Z5690,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7505,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z740 71),Z5200,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5803 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7798,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,(R (R Z5259 u102 102) u107 107),Z794,Z794⟩,⟨(R u65 Z1703 65),Z5840,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2463⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨Z1023,(R Z5388 u107 107),Z1023,Z1023⟩,⟨Z1845,Z6678,Z1845,Z1845⟩,Z2669⟩,⟨⟨Z386,Z4464,Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z5617 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R (R Z6995 u28 28) u92 92),Z2030,Z2030⟩,Z2874⟩,⟨⟨(R Z621 u14 14),Z4626,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5722 u102 102) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2247,(R (R Z7592 u28 28) u92 92),Z2247,Z2247⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z5287,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R (R Z5990 u28 28) u92 92),Z1741,Z1741⟩,(R Z2504 u128 128)⟩,⟨⟨(R u78 Z290 78),Z4291,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1067,Z5409,Z1067,Z1067⟩,⟨Z1871,Z6806,Z1871,Z1871⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z450,Z4506,Z450,Z450⟩,⟨(R u84 Z1221 84),(R Z5658 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2062,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2062,Z2062⟩,(R Z2928 u128 128)⟩,⟨⟨(R u78 Z687 78),Z4660,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u126 Z1541 126),(R Z5757 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2285,(R Z7671 u116 116),Z2285,Z2285⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),Z5338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,Z6334,Z1789,Z1789⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z321 71),Z4383,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,Z5529,Z1105,Z1105⟩,⟨(R Z1922 u102 102),(R (R Z6847 u28 28) u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u78 Z483 78),(R Z4556 u107 107),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1270 121),(R Z5676 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z7364,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4699,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1589 127),Z5786,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2336,(R (R Z7750 u28 28) u92 92),Z2336,Z2336⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4212 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5368 u102 102),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1823,(R (R Z6550 u28 28) u92 92),Z1823,Z1823⟩,Z2613⟩,⟨⟨(R u7 Z339 7),Z4423,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5567,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6931,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2852⟩,⟨⟨(R u76 Z579 76),(R Z4591 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1378 91),Z5695,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2177,(R Z7510 u116 116),Z2177,Z2177⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z748 71),Z5206,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5808 u107 107),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2406,Z7808,Z2406,Z2406⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z798 78),(R Z5264 u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1718,Z5848,Z1718,Z1718⟩,(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4268,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,Z5394,Z1028,Z1028⟩,⟨Z1851,(R Z6702 u116 116),Z1851,Z1851⟩,Z2677⟩,⟨⟨(R u1 Z398 1),Z4475,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z5626,Z1196,Z1196⟩,⟨Z2042,Z7003,Z2042,Z2042⟩,Z2888⟩,⟨⟨(R u78 Z629 78),Z4632,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1487,(R Z5736 u102 102),Z1487,Z1487⟩,⟨Z2254,(R (R Z7596 u28 28) u92 92),Z2254,Z2254⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z6022 u116 116),Z1754,Z1754⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z305 7),Z4298,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1074,Z5415,Z1074,Z1074⟩,⟨Z1877,Z6822,Z1877,Z1877⟩,Z2755⟩,⟨⟨(R Z464 u12 12),(R (R Z4520 u102 102) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5663 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2075,Z7308,Z2075,Z2075⟩,(R u57 Z2940 57)⟩,⟨⟨(R u78 Z692 78),Z4667,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5766,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2289 u107 107),(R Z7683 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3910,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z5350,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1797,(R Z6394 u116 116),Z1797,Z1797⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z326 71),Z4392,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨Z1931,(R Z6861 u116 116),Z1931,Z1931⟩,Z2825⟩,⟨⟨Z493,Z4563,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5681,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2126 121),Z7399,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z719 7),Z4711,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),(R Z5793 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2345 u125 125),(R (R (R Z7757 u28 28) u92 92) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z4223,Z141,Z141⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5373 u107 107),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1827,(R (R Z6566 u28 28) u92 92),Z1827,Z1827⟩,Z2623⟩,⟨⟨(R u7 Z343 7),Z4446,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5582,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6957 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u76 Z587 76),(R Z4596 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5700,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2187,(R (R (R Z7529 u28 28) u92 92) u116 116),Z2187,Z2187⟩,(R u126 Z3208 126)⟩,⟨⟨Z768,Z5245,Z768,Z768⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z5814 u107 107),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R Z2426 u63 63),(R Z7817 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z5275,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,Z2485⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4276,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z5399,Z1041,Z1041⟩,⟨Z1859,(R (R Z6738 u28 28) u92 92),Z1859,Z1859⟩,(R Z2690 u20 20)⟩,⟨⟨(R u65 Z422 65),Z4484,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5645,Z1206,Z1206⟩,⟨Z2048,(R Z7025 u116 116),Z2048,Z2048⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z637,Z4643,Z637,Z637⟩,⟨(R Z1497 u125 125),(R Z5744 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2266 u12 12),Z7639,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z871,Z5305,Z871,Z871⟩,⟨(R Z1761 u102 102),Z6082,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z310 7),Z4304,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5521 u102 102),Z1079,Z1079⟩,⟨Z1893,Z6828,Z1893,Z1893⟩,(R Z2766 u125 125)⟩,⟨⟨(R u78 Z472 78),(R Z4535 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1235,Z5667,Z1235,Z1235⟩,⟨(R Z2079 u102 102),(R (R Z7333 u28 28) u92 92),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z699 78),Z4679,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5771,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7722,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5355,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u107 107),(R (R Z6454 u28 28) u92 92),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2592⟩,⟨⟨(R u71 Z331 71),Z4404,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R Z5553 u107 107),Z1124,Z1124⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6874,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2832⟩,⟨⟨(R Z519 u27 27),Z4571,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5685,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,(R (R Z7446 u28 28) u92 92),Z2145,Z2145⟩,Z3071⟩,⟨⟨(R u7 Z725 7),Z4723,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R Z5798 u107 107),Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4231,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),Z5379,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,Z6610,Z1831,Z1831⟩,Z2658⟩,⟨⟨(R u71 Z363 71),Z4452,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5590,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 Z2860 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4608 u107 107),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5708 u102 102) u107 107),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,Z7572,Z2198,Z2198⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R Z781 u12 12) u14 14),Z5250,(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨(R u1 Z1672 1),Z5823,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2435 127),(R Z7825 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z788 78),Z5255,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1698 65),Z5835,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2454⟩,⟨⟨(R u76 Z185 76),Z4243,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5385 u107 107),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1836,Z6650,Z1836,Z1836⟩,(R Z2665 u123 123)⟩,⟨⟨(R u71 Z368 71),Z4461,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5606 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6990 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z2866 127)⟩,⟨⟨Z615,(R Z4616 u107 107),Z615,Z615⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5715 u102 102),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2243,(R (R Z7589 u28 28) u92 92),Z2243,Z2243⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z5282 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,Z5866,Z1735,Z1735⟩,Z2498⟩,⟨⟨Z270,Z4284,Z270,Z270⟩,⟨Z1056,Z5405,Z1056,Z1056⟩,⟨(R Z1868 u116 116),(R (R Z6769 u28 28) u92 92),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u65 Z431 65),Z4499,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R Z5655 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,(R (R Z7217 u28 28) u92 92),Z2055,Z2055⟩,Z2920⟩,⟨⟨(R u78 Z683 78),Z4655,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1535 126),(R Z5754 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u76 Z2281 76),(R (R (R Z7650 u28 28) u92 92) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z5332,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R Z6286 u116 116),Z1773,Z1773⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z318 71),Z4370,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5526,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1919 u102 102),(R (R Z6844 u28 28) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u76 Z480 76),(R Z4548 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1256 u27 27),(R Z5673 u107 107),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2086 57),Z7347,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u78 Z704 78),Z4688,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1585 91),Z5780,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2330,(R (R Z7744 u28 28) u92 92),Z2330,Z2330⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4208,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z5360,Z915,Z915⟩,⟨Z1820,(R (R Z6538 u28 28) u92 92),Z1820,Z1820⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z336 7),Z4415,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5561,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u76 Z574 76),Z4582,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1337 u92 92),Z5691,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7507,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z742 71),Z5203,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,(R Z5804 u107 107),Z1635,Z1635⟩,⟨Z2401,Z7799,Z2401,Z2401⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 (R u76 Z795 76) 78),(R Z5261 u102 102),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2472⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1024,Z5391,Z1024,Z1024⟩,⟨Z1846,(R Z6682 u116 116),Z1846,Z1846⟩,Z2671⟩,⟨⟨Z387,(R Z4472 u102 102),Z387,Z387⟩,⟨Z1182,(R Z5618 u107 107),Z1182,Z1182⟩,⟨Z2033,(R (R Z6996 u28 28) u92 92),Z2033,Z2033⟩,Z2878⟩,⟨⟨(R Z623 u14 14),Z4627,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1475,(R (R Z5723 u102 102) u107 107),Z1475,Z1475⟩,⟨Z2248,(R (R Z7593 u28 28) u92 92),Z2248,Z2248⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z5289,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,(R Z2505 u128 128)⟩,⟨⟨(R Z296 u102 102),Z4292,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1070,Z5410,Z1070,Z1070⟩,⟨Z1873,(R (R Z6808 u28 28) u92 92),Z1873,Z1873⟩,Z2748⟩,⟨⟨Z460,Z4507,Z460,Z460⟩,⟨Z1222,(R Z5659 u102 102),Z1222,Z1222⟩,⟨Z2064,Z7275,Z2064,Z2064⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u78 Z689 78),Z4664,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5758 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u76 Z2286 76),Z7672,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5342,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,Z6338,Z1790,Z1790⟩,Z2560⟩,⟨⟨(R u71 Z322 71),Z4384,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,Z5530,Z1107,Z1107⟩,⟨Z1923,Z6856,Z1923,Z1923⟩,(R u126 Z2813 126)⟩,⟨⟨(R u78 Z484 78),Z4559,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1271 121),(R Z5677 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z7375 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z713 7),Z4700,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1590 91),(R Z5789 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2339,(R (R (R Z7752 u28 28) u92 92) u116 116),Z2339,Z2339⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4215,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z5369 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1824,(R (R Z6554 u28 28) u92 92),Z1824,Z1824⟩,Z2618⟩,⟨⟨(R u7 Z340 7),Z4424,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5570,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6940,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u76 Z581 76),(R Z4592 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1379 91),Z5696,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2183,Z7518,Z2183,Z2183⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z749 71),Z5223,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z5809 u107 107),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2408,(R Z7810 u116 116),Z2408,Z2408⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z799 78),(R Z5265 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1720,Z5850,Z1720,Z1720⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4271 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1030,Z5395,Z1030,Z1030⟩,⟨Z1853,Z6715,Z1853,Z1853⟩,Z2678⟩,⟨⟨(R u65 Z415 65),Z4476,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5630,Z1197,Z1197⟩,⟨Z2044,Z7010,Z2044,Z2044⟩,Z2897⟩,⟨⟨(R u78 Z631 78),Z4635,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1490,(R Z5738 u102 102),Z1490,Z1490⟩,⟨Z2256,(R Z7610 u116 116),Z2256,Z2256⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z5298,Z859,Z859⟩,⟨Z1758,(R (R Z6062 u28 28) u92 92),Z1758,Z1758⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z306 7),Z4299,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1075,Z5515,Z1075,Z1075⟩,⟨Z1879,Z6823,Z1879,Z1879⟩,Z2757⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z4523 u102 102),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u84 Z1226 84),Z5664,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2076,Z7314,Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨(R u78 Z693 78),Z4668,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2295,(R (R Z7690 u28 28) u92 92),Z2295,Z2295⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z5352 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,(R (R Z6410 u28 28) u92 92),Z1803,Z1803⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z328 71),Z4396,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,Z5548,Z1118,Z1118⟩,⟨Z1937,Z6864,Z1937,Z1937⟩,Z2826⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4564,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 Z1279 121),Z5682,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z720 7),Z4712,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1595 127),(R Z5794 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2346 u125 125),(R (R Z7759 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4224,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u91 Z958 91),Z5375,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1828,Z6570,Z1828,Z1828⟩,Z2630⟩,⟨⟨(R u7 Z344 7),Z4447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5584,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R (R Z6961 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2857⟩,⟨⟨(R u76 Z590 76),(R Z4600 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5702,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2188,Z7552,Z2188,Z2188⟩,(R u126 Z3209 126)⟩,⟨⟨Z778,(R Z5247 u102 102),Z778,Z778⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z7818,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),(R Z5277 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1729,Z5857,Z1729,Z1729⟩,Z2487⟩,⟨⟨Z247,(R Z4278 u107 107),Z247,Z247⟩,⟨Z1046,Z5400,Z1046,Z1046⟩,⟨Z1862,Z6752,Z1862,Z1862⟩,(R Z2691 u20 20)⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5648,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2050,Z7026,Z2050,Z2050⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z638,Z4644,Z638,Z638⟩,⟨(R Z1498 u125 125),(R Z5745 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2267 u12 12),(R Z7641 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z5308,Z873,Z873⟩,⟨Z1762,(R Z6094 u116 116),Z1762,Z1762⟩,(R u121 Z2538 121)⟩,⟨⟨(R u7 Z312 7),Z4305,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,Z5522,Z1082,Z1082⟩,⟨Z1894,(R (R Z6840 u28 28) u92 92),Z1894,Z1894⟩,(R Z2767 u125 125)⟩,⟨⟨(R u78 Z473 78),(R Z4536 u102 102),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1242 57),Z5668,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u102 102),Z7335,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u78 Z700 78),Z4683,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1580 91),Z5772,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7734 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5356,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1816 u107 107),Z6462,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2596⟩,⟨⟨(R u71 Z332 71),Z4408,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R Z5554 u107 107),Z1125,Z1125⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6876 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2837⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4572,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5687,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,(R (R (R Z7451 u28 28) u92 92) u116 116),Z2151,Z2151⟩,Z3079⟩,⟨⟨(R u71 Z733 71),Z4724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5799 u107 107),Z1614,Z1614⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R (R Z7768 u28 28) u92 92) u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4232,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1832,Z6614,Z1832,Z1832⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨(R u71 Z364 71),Z4454,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5591,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2862 127)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4612 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1447,(R Z5709 u102 102),Z1447,Z1447⟩,⟨Z2204,Z7577,Z2204,Z2204⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z782 u14 14),Z5251,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1689 65),Z5825,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2437 127),(R Z7828 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z790 76),Z5256,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2459⟩,⟨⟨(R u84 Z186 84),Z4244,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5386 u107 107),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1837,(R Z6666 u116 116),Z1837,Z1837⟩,Z2667⟩,⟨⟨(R u71 Z369 71),Z4462,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5608 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6991,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2868 127)⟩,⟨⟨Z618,Z4623,Z618,Z618⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5718 u102 102) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2244,(R (R Z7590 u28 28) u92 92),Z2244,Z2244⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5283 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z5869,Z1736,Z1736⟩,(R Z2501 u128 128)⟩,⟨⟨(R Z271 u14 14),Z4287,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1058,Z5406,Z1058,Z1058⟩,⟨(R Z1869 u116 116),Z6771,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z436,Z4500,Z436,Z436⟩,⟨(R u84 Z1219 84),(R Z5656 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2056,Z7247,Z2056,Z2056⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u78 Z684 78),Z4656,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5755 u107 107),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u76 Z2283 76),(R Z7665 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z5335,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R (R Z6310 u28 28) u92 92),Z1787,Z1787⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z319 71),Z4376,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5527,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1920 u102 102),(R (R Z6845 u28 28) u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u76 Z481 76),(R Z4554 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5674 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),Z7352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z705,Z4695,Z705,Z705⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5781,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2332,(R (R (R Z7746 u28 28) u92 92) u116 116),Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4210 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5361,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1821,(R (R Z6542 u28 28) u92 92),Z1821,Z1821⟩,Z2611⟩,⟨⟨(R u7 Z337 7),Z4416,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6925,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u76 Z576 76),Z4584,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1338 u92 92),Z5693,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2164,Z7508,Z2164,Z2164⟩,(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩,⟨⟨(R u71 Z745 71),Z5204,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,(R Z5805 u107 107),Z1640,Z1640⟩,⟨Z2402,(R Z7801 u116 116),Z2402,Z2402⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 (R u76 Z796 76) 78),(R Z5262 u102 102),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1706,Z5844,Z1706,Z1706⟩,(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4264,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,Z5392,Z1025,Z1025⟩,⟨Z1848,Z6690,Z1848,Z1848⟩,Z2672⟩,⟨⟨(R u1 Z389 1),Z4473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R Z5619 u107 107),Z1184,Z1184⟩,⟨Z2038,(R (R Z6997 u28 28) u92 92),Z2038,Z2038⟩,Z2884⟩,⟨⟨(R u78 Z626 78),Z4628,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1484,(R Z5726 u102 102),Z1484,Z1484⟩,⟨Z2250,(R (R Z7594 u28 28) u92 92),Z2250,Z2250⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,(R Z2506 u128 128)⟩,⟨⟨(R u7 Z302 7),Z4295,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1072,Z5412,Z1072,Z1072⟩,⟨Z1874,(R (R Z6819 u28 28) u92 92),Z1874,Z1874⟩,Z2749⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z4508,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1223,(R Z5660 u102 102),Z1223,Z1223⟩,⟨Z2073,(R Z7276 u116 116),Z2073,Z2073⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u78 Z690 78),Z4665,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 Z1544 126),(R Z5759 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u76 Z2287 76),Z7673,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5346,Z895,Z895⟩,⟨Z1792,(R Z6342 u116 116),Z1792,Z1792⟩,Z2570⟩,⟨⟨(R u71 Z324 71),(R Z4388 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5540 u102 102),Z1108,Z1108⟩,⟨Z1925,Z6858,Z1925,Z1925⟩,(R u126 Z2816 126)⟩,⟨⟨(R u78 Z485 78),Z4560,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5678 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2117 121),Z7377,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1591 91),(R Z5790 u107 107),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2342 u125 125),(R (R Z7753 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5370 u102 102),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1825,(R (R Z6558 u28 28) u92 92),Z1825,Z1825⟩,Z2619⟩,⟨⟨(R u7 Z341 7),(R Z4427 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5575,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6953,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2854⟩,⟨⟨(R u76 Z583 76),(R Z4594 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1381 91),Z5698,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2185,(R Z7520 u116 116),Z2185,Z2185⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z751 71),Z5227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u128 128),(R Z5811 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2423,(R Z7813 u116 116),Z2423,Z2423⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z800 78),(R Z5266 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1723,Z5853,Z1723,Z1723⟩,Z2481⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4272 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5397,Z1032,Z1032⟩,⟨Z1855,Z6719,Z1855,Z1855⟩,Z2680⟩,⟨⟨(R u65 Z418 65),(R Z4479 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5636,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2046,Z7016,Z2046,Z2046⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u78 Z632 78),Z4640,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1495 u125 125),(R Z5740 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2259,(R (R Z7633 u28 28) u92 92),Z2259,Z2259⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5301,Z864,Z864⟩,⟨(R Z1759 u102 102),Z6070,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2516 57)⟩,⟨⟨(R u7 Z308 7),Z4300,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,Z5516,Z1076,Z1076⟩,⟨Z1885,Z6824,Z1885,Z1885⟩,Z2758⟩,⟨⟨(R u76 Z469 76),(R Z4528 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1227 84),Z5665,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2077 u102 102),(R (R Z7322 u28 28) u92 92),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z695 78),Z4675,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1555,Z5769,Z1555,Z1555⟩,⟨Z2310,(R (R (R Z7695 u28 28) u92 92) u116 116),Z2310,Z2310⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5353,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1813 u107 107),Z6422,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z329 71),Z4400,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6865,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2829⟩,⟨⟨(R Z515 u12 12),Z4567,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),Z5683,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z7418,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z722 7),Z4715,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5796 u107 107),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2347 u125 125),(R (R (R Z7761 u28 28) u92 92) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4227,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z997 84),Z5377,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,(R Z6594 u116 116),Z1829,Z1829⟩,Z2632⟩,⟨⟨(R u71 Z361 71),Z4448,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5588,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6965,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2858⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4603 u107 107),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5703,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2194,Z7567,Z2194,Z2194⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5248,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u1 Z1663 1),Z5820,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2430 127),Z7819,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z5278 u107 107),Z811,Z811⟩,⟨Z1731,Z5858,Z1731,Z1731⟩,Z2489⟩,⟨⟨Z263,(R Z4279 u107 107),Z263,Z263⟩,⟨Z1051,Z5401,Z1051,Z1051⟩,⟨(R Z1865 u116 116),(R (R Z6754 u28 28) u92 92),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z2692 u20 20)⟩,⟨⟨(R u65 Z427 65),Z4491,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5650,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2052,(R (R Z7097 u28 28) u92 92),Z2052,Z2052⟩,Z2907⟩,⟨⟨Z651,Z4650,Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5748 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u12 12),Z7642,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z881,Z5310,Z881,Z881⟩,⟨(R Z1763 u102 102),(R (R Z6130 u28 28) u92 92),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 Z314 7),Z4306,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5523 u107 107),Z1088,Z1088⟩,⟨Z1897,(R (R Z6841 u28 28) u92 92),Z1897,Z1897⟩,(R Z2769 u125 125)⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z4539 u102 102),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R u57 Z1244 57),Z5669,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2081,Z7336,Z2081,Z2081⟩,(R u121 Z2951 121)⟩,⟨⟨(R u78 Z701 78),Z4684,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1581,Z5774,Z1581,Z1581⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z7739 u28 28) u92 92) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5357,Z907,Z907⟩,⟨(R Z1817 u107 107),(R Z6486 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2605⟩,⟨⟨(R u71 Z333 71),Z4412,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5556 u107 107),Z1126,Z1126⟩,⟨Z1977,(R Z6879 u116 116),Z1977,Z1977⟩,Z2838⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4575,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5688,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7491 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z736 71),Z5198,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5800 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2386 126),(R Z7774 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4236,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5382 u107 107),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1833,(R Z6622 u116 116),Z1833,Z1833⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4455,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5593,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6980 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4613 u107 107),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1459,(R Z5710 u102 102),Z1459,Z1459⟩,⟨Z2207,(R (R Z7578 u28 28) u92 92),Z2207,Z2207⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R Z784 u12 12) u14 14),Z5252,(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),Z7834,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z791 76),(R Z5258 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z5839,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2461⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4247,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5387 u107 107),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1838,Z6674,Z1838,Z1838⟩,Z2668⟩,⟨⟨(R u71 Z370 71),Z4463,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5615,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,(R (R Z6993 u28 28) u92 92),Z2024,Z2024⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z620 u14 14),Z4624,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5719 u102 102) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2245,(R (R Z7591 u28 28) u92 92),Z2245,Z2245⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5954,Z1740,Z1740⟩,(R Z2503 u128 128)⟩,⟨⟨(R u78 Z287 78),Z4288,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1064,Z5408,Z1064,Z1064⟩,⟨(R Z1870 u116 116),Z6773,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z440,Z4504,Z440,Z440⟩,⟨(R u84 Z1220 84),(R Z5657 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,(R (R Z7250 u28 28) u92 92),Z2061,Z2061⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u78 Z686 78),Z4659,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1539 126),(R Z5756 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u76 Z2284 76),Z7667,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),Z5337,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z6330,Z1788,Z1788⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z320 71),(R Z4379 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5528,Z1103,Z1103⟩,⟨(R Z1921 u102 102),(R (R (R Z6846 u28 28) u92 92) u116 116),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u76 Z482 76),(R Z4555 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),(R Z5675 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z707 7),Z4696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1588 127),Z5784,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2334,(R (R Z7749 u28 28) u92 92),Z2334,Z2334⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z5367 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R (R Z6546 u28 28) u92 92),Z1822,Z1822⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 Z338 7),Z4422,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5566,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u76 Z577 76),(R Z4590 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1339,Z5694,Z1339,Z1339⟩,⟨Z2171,Z7509,Z2171,Z2171⟩,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z746 71),Z5205,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z5807 u107 107),Z1646,Z1646⟩,⟨Z2403,(R Z7806 u116 116),Z2403,Z2403⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 (R u76 Z797 76) 78),(R Z5263 u102 102),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4267,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,Z5393,Z1027,Z1027⟩,⟨Z1849,(R Z6694 u116 116),Z1849,Z1849⟩,Z2674⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R Z5623 u107 107),Z1191,Z1191⟩,⟨Z2041,(R (R (R Z6999 u28 28) u92 92) u116 116),Z2041,Z2041⟩,Z2885⟩,⟨⟨(R u78 Z628 78),Z4631,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1485,(R Z5730 u102 102),Z1485,Z1485⟩,⟨Z2253,(R (R (R Z7595 u28 28) u92 92) u116 116),Z2253,Z2253⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z6010,Z1753,Z1753⟩,Z2507⟩,⟨⟨(R u7 Z304 7),Z4296,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1073,Z5413,Z1073,Z1073⟩,⟨Z1876,Z6820,Z1876,Z1876⟩,Z2751⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4516 u102 102),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1224,(R Z5661 u102 102),Z1224,Z1224⟩,⟨Z2074,Z7301,Z2074,Z2074⟩,(R u57 Z2939 57)⟩,⟨⟨(R u78 Z691 78),Z4666,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5762,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u76 Z2288 76),Z7675,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z5348,Z897,Z897⟩,⟨Z1794,Z6370,Z1794,Z1794⟩,Z2576⟩,⟨⟨(R u71 Z325 71),Z4391,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,Z5543,Z1112,Z1112⟩,⟨Z1928,Z6859,Z1928,Z1928⟩,(R Z2821 u102 102)⟩,⟨⟨Z486,Z4562,Z486,Z486⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5680,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2119 121),(R Z7386 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5791 u107 107),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R Z2344 u125 125),(R (R Z7755 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R Z5371 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1826,(R (R (R Z6562 u28 28) u92 92) u116 116),Z1826,Z1826⟩,Z2620⟩,⟨⟨(R u7 Z342 7),Z4443,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5579,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6955,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2855⟩,⟨⟨(R u76 Z585 76),(R Z4595 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1384 91),Z5699,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2186,(R (R Z7525 u28 28) u92 92),Z2186,Z2186⟩,(R u126 Z3207 126)⟩,⟨⟨Z758,Z5233,Z758,Z758⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5812 u107 107),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2425 u63 63),(R Z7815 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),(R Z5268 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1724,Z5854,Z1724,Z1724⟩,Z2482⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4275,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,Z5398,Z1034,Z1034⟩,⟨Z1857,Z6725,Z1857,Z1857⟩,Z2683⟩,⟨⟨(R u65 Z421 65),Z4483,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5641,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2047,Z7022,Z2047,Z2047⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u78 Z635 78),Z4641,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1496 u125 125),(R Z5741 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2264 u12 12),Z7637,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3355⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z869,Z5303,Z869,Z869⟩,⟨(R Z1760 u102 102),Z6074,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z309 7),Z4303,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,Z5519,Z1077,Z1077⟩,⟨Z1888,Z6826,Z1888,Z1888⟩,Z2761⟩,⟨⟨(R u76 Z470 76),(R Z4531 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,Z5666,Z1232,Z1232⟩,⟨(R Z2078 u102 102),Z7326,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u78 Z696 78),Z4676,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1556,Z5770,Z1556,Z1556⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7717,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5354 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,Z6446,Z1814,Z1814⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z4403,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5552 u107 107),Z1123,Z1123⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6867 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2831⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4568,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1288,Z5684,Z1288,Z1288⟩,⟨Z2136,Z7428,Z2136,Z2136⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z723 7),Z4716,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5797 u107 107),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u126 Z2377 126),(R (R (R Z7764 u28 28) u92 92) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4228,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),Z5378,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1830,Z6602,Z1830,Z1830⟩,Z2651⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5589 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R Z6972 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2859 127)⟩,⟨⟨(R u76 Z594 76),(R Z4604 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5705,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2196,(R (R Z7568 u28 28) u92 92),Z2196,Z2196⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5249 u107 107),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z7823,Z2431,Z2431⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5279 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,Z5860,Z1732,Z1732⟩,Z2491⟩,⟨⟨(R Z268 u14 14),(R Z4280 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1053,Z5403,Z1053,Z1053⟩,⟨Z1866,Z6757,Z1866,Z1866⟩,Z2719⟩,⟨⟨(R u65 Z428 65),Z4492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5653 u102 102),Z1212,Z1212⟩,⟨Z2053,(R (R Z7130 u28 28) u92 92),Z2053,Z2053⟩,Z2908⟩,⟨⟨(R u78 Z679 78),Z4651,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1530 126),(R Z5750 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2279,(R (R Z7645 u28 28) u92 92),Z2279,Z2279⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,Z5328,Z882,Z882⟩,⟨(R Z1764 u102 102),(R (R Z6194 u28 28) u92 92),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 Z315 7),Z4307,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5524,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R (R Z6842 u28 28) u92 92),Z1911,Z1911⟩,(R Z2770 u125 125)⟩,⟨⟨(R u78 (R u76 Z478 76) 78),(R Z4543 u102 102),(R u78 (R u76 Z478 76) 78),(R u78 (R u76 Z478 76) 78)⟩,⟨(R u57 Z1245 57),Z5670,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u102 102),Z7337,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u78 Z702 78),Z4685,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1582,Z5776,Z1582,Z1582⟩,⟨(R (R Z2321 u61 61) u173 173),(R (R Z7741 u28 28) u92 92),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4202,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5358,Z908,Z908⟩,⟨Z1818,(R (R Z6494 u28 28) u92 92),Z1818,Z1818⟩,(R Z2607 u116 116)⟩,⟨⟨Z334,Z4413,Z334,Z334⟩,⟨Z1127,(R Z5557 u107 107),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R (R Z6891 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2846 u63 63)⟩,⟨⟨(R u91 Z531 91),Z4576,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5689,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7502 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z739 71),(R Z5199 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5802 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7797,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4239,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5383 u107 107),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1834,Z6634,Z1834,Z1834⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4458,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5595,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2864⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4614 u107 107),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1461,(R Z5712 u102 102),Z1461,Z1461⟩,⟨(R Z2212 u171 171),Z7587,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u78 (R u76 Z785 76) 78),Z5253,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u65 Z1694 65),Z5830,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2443 127),(R Z7844 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33563 ok33563)
