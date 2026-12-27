import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21903 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103478674856214536) (lf 155653) (lf 155653)) (node (lf 103365502861452) (lf 7453232291282698944544) (lf 103365502861452) (lf 103365502861452)) (lf 48934106603545) (lf 3359031)) (node (node (lf 5435957257) (lf 1130525562998865952) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161174) (lf 909823887658270768) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1585320401457315872) (lf 3416479)) (node (node (lf 10805780617) (lf 1103512763341062206) (lf 10805780617) (lf 10805780617)) (lf 5570650179) (lf 2007267) (lf 117659824472116)) (node (node (lf 12013838499) (lf 7453205258689818394636) (lf 12013838499) (lf 12013838499)) (lf 13624713357) (lf 3219847) (lf 1572928))) (node (node (node (lf 4630585349) (lf 1130494775330652172) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 909815091565248544) (lf 16040468655) (lf 16040468655)) (lf 66526426767385) (lf 3547567)) (node (node (lf 1237139) (lf 16845684774) (lf 1237139) (lf 1237139)) (node (lf 12685107381) (lf 130855037943876) (lf 12685107381) (lf 12685107381)) (lf 15504007331) (lf 105563317338136)) (node (node (lf 19059130380) (lf 134705744511064) (lf 19059130380) (lf 19059130380)) (lf 117111478853765) (lf 2007221) (lf 7822284278442500816950)) (node (node (lf 12148056197) (lf 1071933684510818316) (lf 12148056197) (lf 12148056197)) (lf 14966989007) (lf 3244301) (lf 123158724870216))) (node (node (node (lf 1188989885118226436) (lf 16442900502) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953460881) (lf 999889283538681892) (lf 12953460881) (lf 12953460881)) (lf 15101305045) (lf 3490135)) (node (node (lf 98966248243332) (lf 1130531061228175402) (lf 98966248243332) (lf 98966248243332)) (node (lf 106115691405471) (lf 8781532989073698357310) (lf 106115691405471) (lf 106115691405471)) (lf 7047274569) (lf 117657945423896)) (node (node (lf 14966595743) (lf 87970057289736) (lf 14966595743) (lf 14966595743)) (lf 1646665) (lf 66528440295513) (lf 7822284280641524072506)) (node (node (lf 11879637129) (lf 122055857782806) (lf 11879637129) (lf 11879637129)) (lf 14027399313) (lf 3195163) (lf 136353669906516))) (node (node (node (lf 647215) (lf 1130514567479771162) (lf 647215) (lf 647215)) (node (lf 20669964338) (lf 999890383050309670) (lf 20669964338) (lf 20669964338)) (lf 123710025162959) (lf 3490145)) (node (node (lf 118209782161559) (lf 16845979722) (lf 118209782161559) (lf 118209782161559)) (lf 175926222913568) (lf 909417) (lf 7084387492795500675124)) (node (node (lf 123705863954585) (lf 127552476479496) (lf 123705863954585) (lf 123705863954585)) (lf 14027399305) (lf 2105565) (lf 1523770)) (node (node (lf 1342104577880973346) (lf 7453250302382673575962) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1744981) (lf 3260711) (lf 126458870415456)))) (node (node (node (node (lf 548883) (lf 1130507969201946632) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 104464342564896) (lf 3288719399) (lf 3288719399)) (lf 66526426882121) (lf 3440955)) (node (node (lf 9731940489) (lf 1130500274499485732) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1071953475720118320) (lf 1531963) (lf 1531963)) (lf 141302345490641) (lf 3441023)) (node (node (lf 6107389979) (lf 1130534361507938372) (lf 6107389979) (lf 6107389979)) (lf 14161584323) (lf 2023651) (lf 123157382692916)) (node (node (lf 15235080355) (lf 7453277316283856453644) (lf 15235080355) (lf 15235080355)) (lf 120960239353996) (lf 3318163) (lf 8265096218100487585864))) (node (node (node (lf 9463472261) (lf 1130507969470382092) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 8191291205416773091360) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3162443)) (node (node (lf 10403111059) (lf 1130517866820010022) (lf 10403111059) (lf 10403111059)) (node (lf 1548469) (lf 127556905664586) (lf 1548469) (lf 1548469)) (lf 15638257891) (lf 7896107267041817853976)) (node (node (lf 2214846487) (lf 1130534363252768862) (lf 2214846487) (lf 2214846487)) (lf 15503794371) (lf 8121147447) (lf 105565330604086)) (node (node (lf 1324114369164197927) (lf 7453205264187376533526) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16040714443) (lf 3211535) (lf 136352864600136))) (node (node (node (lf 13490004101) (lf 1130517865746268182) (lf 13490004101) (lf 13490004101)) (node (lf 3959873587) (lf 7453277330577507614758) (lf 3959873587) (lf 3959873587)) (lf 53332690034767) (lf 3342681)) (node (node (lf 116560313335940) (lf 1130507971886301232) (lf 116560313335940) (lf 116560313335940)) (node (lf 105015911309471) (lf 999903577189843006) (lf 105015911309471) (lf 105015911309471)) (lf 16712016073) (lf 119856968712216)) (node (node (lf 12819095703) (lf 7453232278088559411208) (lf 12819095703) (lf 12819095703)) (lf 57730333745221) (lf 206716307046488) (lf 105565599039546)) (node (node (lf 15637815461) (lf 855766398478565398) (lf 15637815461) (lf 15637815461)) (lf 5839167571) (lf 3490077) (lf 123159664394326))) (node (node (node (lf 1695889) (lf 1130494776672829472) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 11409227818) (lf 1499191) (lf 1499191)) (lf 1008928926708973774) (lf 3482023)) (node (node (lf 963857191877664914) (lf 2056280) (lf 963857191877664914) (lf 963857191877664914)) (lf 141300197744817) (lf 7449944113) (lf 8264979113515059462196)) (node (node (lf 123708011454617) (lf 8781505937789120135176) (lf 123708011454617) (lf 123708011454617)) (lf 128107132035209) (lf 1810621) (lf 8265096213702441074752)) (node (node (lf 102816082649251) (lf 104463939911706) (lf 102816082649251) (lf 102816082649251)) (lf 14832804037) (lf 3244331) (lf 136354877866086)))) (node (node (node (node (lf 1335429) (lf 137997836812296) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 127554087092256) (lf 4228243499) (lf 4228243499)) (lf 66526963769429) (lf 3244351)) (node (node (lf 10805715081) (lf 1103489671851704356) (lf 10805715081) (lf 10805715081)) (node (lf 1414162721943142426) (lf 12751405118) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 141302345375905) (lf 7084360455804573614104)) (node (node (lf 120409073868947) (lf 1130525565817438282) (lf 120409073868947) (lf 120409073868947)) (lf 1859779) (lf 2056403) (lf 7084387493895012302902)) (node (node (lf 1351717) (lf 9395961868) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 3178761) (lf 8043744296414825070664))) (node (node (node (lf 1155205) (lf 1130525561656688652) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1071944679627096096) (lf 1450033) (lf 1450033)) (lf 122610245066907) (lf 3244369)) (node (node (lf 14161240211) (lf 1130534359494672422) (lf 14161240211) (lf 14161240211)) (node (lf 35738356211759) (lf 127557308317776) (lf 35738356211759) (lf 35738356211759)) (lf 16040911075) (lf 9150485864056349065240)) (node (node (lf 4228112411) (lf 82472499068936) (lf 4228112411) (lf 4228112411)) (lf 14430101699) (lf 7986667575) (lf 8265123229802647207990)) (node (node (lf 15503515811) (lf 91269531746326) (lf 15503515811) (lf 15503515811)) (lf 1712209) (lf 3162391) (lf 117661971955796))) (node (node (node (lf 900803498022609028) (lf 1130491477735243802) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148170899) (lf 114360350015526) (lf 12148170899) (lf 12148170899)) (lf 52232909938767) (lf 3490139)) (node (node (lf 10256632915856673923090) (lf 134701986283568) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 864796144299262110) (lf 8781587038866296668234) (lf 864796144299262110) (lf 864796144299262110)) (lf 7449927759) (lf 126454038577176)) (node (node (lf 1318945) (lf 792708307113869320) (lf 1318945) (lf 1318945)) (lf 48933703852041) (lf 136905708437736) (lf 116560715481146)) (node (node (lf 127555161342116) (lf 936831191771381782) (lf 127555161342116) (lf 127555161342116)) (lf 14698586323) (lf 3244321) (lf 1753174))) (node (node (node (lf 113261375897744) (lf 16845635616) (lf 113261375897744) (lf 113261375897744)) (node (lf 11437512784544503578662) (lf 909820589123387434) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1008928926440472734) (lf 3408249)) (node (node (lf 18143619768329) (lf 16443621486) (lf 18143619768329) (lf 18143619768329)) (lf 869299194305052832) (lf 663601) (lf 7379562419573154644020)) (node (node (lf 1008911880453079192) (lf 8781559980984648679432) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 181424653688898) (lf 210014640652350) (lf 8265123235300205346880)) (node (node (lf 11476967565) (lf 7453340374375221149722) (lf 11476967565) (lf 11476967565)) (lf 103367511432038939215151126) (lf 3211569) (lf 1130480481410842632)))) (node (node (node (node (lf 1597603) (lf 1103512759717183496) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 855771896036704288) (lf 7449600047) (lf 7449600047)) (lf 66526426865689) (lf 3408193)) (node (node (lf 14027071633) (lf 1130534359360454692) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 114362363281476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9445746397716005126304) (lf 7084369463003828371480)) (node (node (lf 981886983952621714) (lf 1130525566220091472) (lf 981886983952621714) (lf 981886983952621714)) (lf 13490495683) (lf 1728691) (lf 8264979114614571089974)) (node (node (lf 1351843) (lf 909804096448970764) (lf 1351843) (lf 1351843)) (lf 7449731147) (lf 3293449) (lf 9150548940839411433544))) (node (node (node (lf 13221798021) (lf 1130493676490096662) (lf 13221798021) (lf 13221798021)) (node (lf 1450159) (lf 111061680865316) (lf 1450159) (lf 1450159)) (lf 9224362949183415074970) (lf 3391829)) (node (node (lf 12147957893) (lf 1130514568553513002) (lf 12147957893) (lf 12147957893)) (node (lf 4228309039) (lf 15972810840) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 116558433779736)) (node (node (lf 6375858207) (lf 7010456377123196321800) (lf 6375858207) (lf 6375858207)) (lf 126457663258818) (lf 16577781975) (lf 1490998)) (node (node (lf 127005875298467) (lf 7453277321781414592534) (lf 127005875298467) (lf 127005875298467)) (lf 14027448521) (lf 3293463) (lf 9150593983432754987092))) (node (node (node (lf 1155205) (lf 1130500273828397082) (lf 1155205) (lf 1155205)) (node (lf 12550824099) (lf 130853024677926) (lf 12550824099) (lf 12550824099)) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 100615582834835) (lf 16443228222) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356162593) (lf 8560289163674697580624) (lf 35738356162593) (lf 35738356162593)) (lf 16040902830) (lf 7084369478396991160372)) (node (node (lf 6510092321) (lf 111059801817096) (lf 6510092321) (lf 6510092321)) (lf 14027399365) (lf 2105595) (lf 119859250413626)) (node (node (lf 127555161325704) (lf 7453223280784909303834) (lf 127555161325704) (lf 127555161325704)) (lf 14430134467) (lf 3309861) (lf 123159932829786))) (node (node (node (lf 3288473613) (lf 1130517866417356832) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 11811881008) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3506553)) (node (node (lf 1261056276323049494) (lf 1130517868430622782) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 1153027620231053472) (lf 679987) (lf 9150449850652492824628)) (node (node (lf 2617548835) (lf 7453160222693544607756) (lf 2617548835) (lf 2617548835)) (lf 14698504387) (lf 17248821441) (lf 8486511185782886891584)) (node (node (lf 12684927117) (lf 999883785980543002) (lf 12684927117) (lf 12684927117)) (lf 1108007568553951382) (lf 3391797) (lf 1103472077786349576))))) (node (node (node (node (node (lf 286725) (lf 1130500272620437512) (lf 286725) (lf 286725)) (node (lf 103365905514636) (lf 7674593220167616217120) (lf 103365905514636) (lf 103365905514636)) (lf 53332287348809) (lf 3424567)) (node (node (lf 3288604689) (lf 1130534359092019232) (lf 3288604689) (lf 3288604689)) (node (lf 1107986125593821334) (lf 8191264192615101841456) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1585320401054597152) (lf 3359103)) (node (node (lf 87971199107208) (lf 1130534361105285182) (lf 87971199107208) (lf 87971199107208)) (lf 6644392003) (lf 2007251) (lf 8265123228703135580212)) (node (node (lf 15235063971) (lf 720652912099065868) (lf 15235063971) (lf 15235063971)) (lf 14027366541) (lf 3227907) (lf 136352327729216))) (node (node (node (lf 2483134469) (lf 1130496974353940492) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 8191264183819008819232) (lf 11745452199) (lf 11745452199)) (lf 103971162662587912732344344) (lf 3195205)) (node (node (lf 1269907) (lf 1130507971215212582) (lf 1269907) (lf 1269907)) (node (lf 1548475) (lf 114362765934666) (lf 1548475) (lf 1548475)) (lf 126459072495778) (lf 8486367048604578218008)) (node (node (lf 19059179532) (lf 134706147213400) (lf 19059179532) (lf 19059179532)) (lf 14295801989) (lf 991351) (lf 8043645207327418089526)) (node (node (lf 1324087980348203042) (lf 7453178242589612261398) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16040730831) (lf 3293453) (lf 9150593976835685220424))) (node (node (node (lf 1188989885655097348) (lf 16845553686) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1466419) (lf 93469628776486) (lf 1466419) (lf 1466419)) (lf 1843421) (lf 3178841)) (node (node (lf 116558434287748) (lf 1130534359763107882) (lf 116558434287748) (lf 116558434287748)) (node (lf 106115691372719) (lf 909831584239665214) (lf 106115691372719) (lf 106115691372719)) (lf 8121032777) (lf 117657945423896)) (node (node (lf 10671579287) (lf 7453205256490795139080) (lf 10671579287) (lf 10671579287)) (lf 48933703852101) (lf 1693419988264484952) (lf 8043645209526441345082)) (node (node (lf 15637815463) (lf 127553416003606) (lf 15637815463) (lf 15637815463)) (lf 15101206673) (lf 3277083) (lf 119861129461846))) (node (node (node (lf 1216014783430770704) (lf 1130517866014703642) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 20669964324) (lf 7453277332776530870314) (lf 20669964324) (lf 20669964324)) (lf 123710025162911) (lf 3514795)) (node (node (lf 118209782145171) (lf 16443375696) (lf 118209782145171) (lf 118209782145171)) (lf 106115691421873) (lf 909393) (lf 7379535397975390371892)) (node (node (lf 123708011454623) (lf 130851011411976) (lf 123708011454623) (lf 123708011454623)) (lf 15638012041) (lf 2105533) (lf 136351925076026)) (node (node (lf 11745452195) (lf 7674611231267590848538) (lf 11745452195) (lf 11745452195)) (lf 186922882998354) (lf 3309863) (lf 1835104)))) (node (node (node (node (lf 548899) (lf 1103489669972656136) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 111061412429856) (lf 4228259887) (lf 4228259887)) (lf 48934106505241) (lf 3506491)) (node (node (lf 10805715085) (lf 16443015204) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 107764890763326) (lf 34638576050203) (lf 34638576050203)) (lf 123710025113761) (lf 3506559)) (node (node (lf 50031738740763) (lf 1130517869235929162) (lf 50031738740763) (lf 50031738740763)) (lf 15235326147) (lf 2023635) (lf 126455917625396)) (node (node (lf 12013887651) (lf 792710506137124876) (lf 12013887651) (lf 12013887651)) (lf 120959836651660) (lf 3449251) (lf 116561655005256))) (node (node (node (lf 1122437) (lf 1130514566540247052) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 8560226086891635212320) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275530) (lf 3195211)) (node (node (lf 12013723795) (lf 134701315194918) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 130855440597066) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 8265042148516679974936)) (node (node (lf 4228128799) (lf 1103512766159634536) (lf 4228128799) (lf 4228128799)) (lf 14430101705) (lf 974951) (lf 9150449851752004452406)) (node (node (lf 10847144912193109418018) (lf 720658409657204758) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1827023) (lf 3244303) (lf 136352864600136))) (node (node (node (lf 10268844169) (lf 137998776336406) (lf 10268844169) (lf 10268844169)) (node (lf 12282405043) (lf 104464745218086) (lf 12282405043) (lf 12282405043)) (lf 6510338139) (lf 3359067)) (node (node (lf 116560313385092) (lf 1103489672657010736) (lf 116560313385092) (lf 116560313385092)) (node (lf 7084410014100092207262) (lf 1071961172301512766) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136355080093896) (lf 123155503644696)) (node (node (lf 14966579351) (lf 7453250292487068925960) (lf 14966579351) (lf 14966579351)) (lf 48933166948361) (lf 1153058410315284712) (lf 9150449853951027707962)) (node (node (lf 15637717129) (lf 909809594007109654) (lf 15637717129) (lf 15637717129)) (lf 6107603027) (lf 3522845) (lf 123159664394326))) (node (node (node (lf 1433759) (lf 1130496975696117792) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 127554758180906) (lf 30239992635415) (lf 30239992635415)) (lf 8265145767599913156766) (lf 3391859)) (node (node (lf 963870386419859607) (lf 16443490398) (lf 963870386419859607) (lf 963870386419859607)) (lf 141300197744801) (lf 7449747505) (lf 102266661453876)) (node (node (lf 123708011454609) (lf 7453367386077380771848) (lf 123708011454609) (lf 123708011454609)) (lf 1044949476249731208) (lf 1153058959936684220) (lf 116561118134336)) (node (node (lf 102266259726498) (lf 111061009776666) (lf 102266259726498) (lf 102266259726498)) (lf 1098999269653364932) (lf 3260715) (lf 2031736)))) (node (node (node (node (lf 1597573) (lf 1130525561388253192) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 130852622024736) (lf 7449468971) (lf 7449468971)) (lf 53332287332377) (lf 3277119)) (node (node (lf 11879456905) (lf 1130514568150859812) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 127556100358206) (lf 105015911276699) (lf 105015911276699)) (lf 1153045214564942032) (lf 8043591147639215128600)) (node (node (lf 102265185853586) (lf 1130534361910591562) (lf 102265185853586) (lf 102265185853586)) (lf 1613893) (lf 2056371) (lf 7822257256844736544822)) (node (node (lf 1315079680977813508) (lf 127552744914956) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 6376005711) (lf 3211529) (lf 8265105225299742343240))) (node (node (node (lf 13221601413) (lf 1130534357749841932) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 8560289137286418513952) (lf 4362477615) (lf 4362477615)) (lf 122610245001371) (lf 3260753)) (node (node (lf 12147957907) (lf 1130500274902138922) (lf 12147957907) (lf 12147957907)) (node (lf 4362592311) (lf 130855843250256) (lf 4362592311) (lf 4362592311)) (lf 15504007335) (lf 7896161310237346398232)) (node (node (lf 6375596059) (lf 7453160220494521352200) (lf 6375596059) (lf 6375596059)) (lf 15503909059) (lf 16712130791) (lf 119858981978166)) (node (node (lf 12282355879) (lf 7453232285785140805654) (lf 12282355879) (lf 12282355879)) (lf 6510223439) (lf 3211543) (lf 9150548947436481200212))) (node (node (node (lf 1155085) (lf 1130493676758532122) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 11140792358) (lf 12550856883) (lf 12550856883)) (lf 6376087639) (lf 3162463)) (node (node (lf 10256777031044749778962) (lf 138000521166896) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 864796144030826654) (lf 1071967769371279434) (lf 864796144030826654) (lf 864796144030826654)) (lf 909391) (lf 1245208)) (node (node (lf 4362346521) (lf 8781442887394336833544) (lf 4362346521) (lf 4362346521)) (lf 57729796874249) (lf 140754200461544) (lf 117660227125306)) (node (node (lf 1044931881714614408) (lf 999881586957287446) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 14295916739) (lf 3277089) (lf 136353804124246))) (node (node (node (lf 1187857) (lf 1130507970812559392) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 8191291210914331230250) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1004422578034032798) (lf 3424633)) (node (node (lf 48930482233367) (lf 16846274670) (lf 48930482233367) (lf 48930482233367)) (lf 1153027620231151792) (lf 7047094321) (lf 7822284277342989189172)) (node (node (lf 1008911880453079184) (lf 936823495189987336) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 181425459019851) (lf 210014640521278) (lf 119859653066816)) (node (node (lf 12684976269) (lf 855768597501820954) (lf 12684976269) (lf 12684976269)) (lf 14967038163) (lf 3244337) (lf 1130485978969063432)))) (node (node (node (node (lf 106663500726404) (lf 1130534357481406472) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 8191210140623480274976) (lf 11879702699) (lf 11879702699)) (lf 66526963769417) (lf 3440961)) (node (node (lf 14027202705) (lf 1130496976098770982) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 13154058308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564843680) (lf 7084387477402337886232)) (node (node (lf 2214813709) (lf 1130534362313244752) (lf 2214813709) (lf 2214813709)) (lf 117111478853827) (lf 9224480056518695862450) (lf 102266795671606)) (node (node (lf 12148056227) (lf 936825694213242892) (lf 12148056227) (lf 12148056227)) (lf 7449862223) (lf 3326217) (lf 8265123239698251857992))) (node (node (node (lf 1122313) (lf 1130494776001740822) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 7453340379872779288612) (lf 12953460911) (lf 12953460911)) (lf 15101305051) (lf 3424597)) (node (node (lf 14295441541) (lf 1130517867088445482) (lf 14295441541) (lf 14295441541)) (node (lf 96111964126363120197550110) (lf 127558247841886) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9076870068535266394278) (lf 9150539907251877609496)) (node (node (lf 10805829787) (lf 7453178234893030866952) (lf 10805829787) (lf 10805829787)) (lf 126458200129730) (lf 16577781943) (lf 136351656640566)) (node (node (lf 1035927981531652258) (lf 792716003695263766) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 15101206735) (lf 3326231) (lf 126458065109076))) (node (node (node (lf 253969) (lf 16845586458) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 7453340380972290916390) (lf 12550824083) (lf 12550824083)) (lf 123710025195735) (lf 3342687)) (node (node (lf 118207768879251) (lf 16845881406) (lf 118207768879251) (lf 118207768879251)) (node (lf 1441187619047604256) (lf 1044957166320730200) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16040706222) (lf 8043600170231632674868)) (node (node (lf 53330676293657) (lf 114358336749576) (lf 53330676293657) (lf 53330676293657)) (lf 15638012101) (lf 2056413) (lf 123157785346106)) (node (node (lf 1342104577880973346) (lf 91269800181786) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 14430134419) (lf 3162407) (lf 9150593986731289870426))) (node (node (node (lf 5435957261) (lf 134700912541728) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 122057602613296) (lf 135802505322663) (lf 135802505322663)) (lf 53332689952801) (lf 3539321)) (node (node (lf 10805780631) (lf 138001460691006) (lf 10805780631) (lf 10805780631)) (lf 1153027620096835744) (lf 1666396739890462770) (lf 8265042163909842763828)) (node (node (lf 2885984291) (lf 675616915825278988) (lf 2885984291) (lf 2885984291)) (lf 119860593516738) (lf 141303889002688) (lf 123158187999296)) (node (node (lf 103365905563812) (lf 1071941381092212762) (lf 103365905563812) (lf 103365905563812)) (lf 53332287348821) (lf 3424565) (lf 1103473177297993736))))) (node (node (node (node (node (lf 548869) (lf 16442785800) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 747685504979615776) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3359035)) (node (node (lf 5436088337) (lf 1130494776941264932) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 936845485422542896) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025212113) (lf 3383707)) (node (node (lf 1269787) (lf 134703328460868) (lf 1269787) (lf 1269787)) (lf 1614019) (lf 2007219) (lf 119858847760436)) (node (node (lf 11476983971) (lf 91268860657676) (lf 11476983971) (lf 11476983971)) (lf 14832672909) (lf 3260675) (lf 126456722931776))) (node (node (node (lf 4630618117) (lf 1130500272888872972) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 8560199065293870940192) (lf 12819226795) (lf 12819226795)) (lf 103972048137830297584074776) (lf 3227973)) (node (node (lf 1466515) (lf 1103489671985922086) (lf 1466515) (lf 1466515)) (node (lf 12953559221) (lf 13556711498) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 105563317338136)) (node (node (lf 1302559) (lf 138004682096728) (lf 1302559) (lf 1302559)) (lf 954873085387358340) (lf 8121147495) (lf 8265006136212335362102)) (node (node (lf 1324114368627269666) (lf 693636811892932630) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1695947) (lf 3326221) (lf 126457259802696))) (node (node (node (lf 1188989885655154697) (lf 1130507970141470742) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3691421747) (lf 7453250308979743342630) (lf 3691421747) (lf 3691421747)) (lf 1810645) (lf 3227993)) (node (node (lf 116560313385106) (lf 16443113520) (lf 116560313385106) (lf 116560313385106)) (node (lf 106115691372703) (lf 936853182003937342) (lf 106115691372703) (lf 106115691372703)) (lf 16712016103) (lf 9150548914451132366872)) (node (node (lf 12819095707) (lf 720650713075810312) (lf 12819095707) (lf 12819095707)) (lf 57729796874309) (lf 206716307161192) (lf 8265006138411358617658)) (node (node (lf 15637733513) (lf 130851950936086) (lf 15637733513) (lf 15637733513)) (lf 123709085524113) (lf 3375389) (lf 119861129461846))) (node (node (node (lf 1302673) (lf 1130525562596212762) (lf 1302673) (lf 1302673)) (node (lf 12148170917) (lf 792726998811541546) (lf 12148170917) (lf 12148170917)) (lf 122610245099727) (lf 3539297)) (node (node (lf 118209782210711) (lf 16846028880) (lf 118209782210711) (lf 118209782210711)) (lf 106115691421857) (lf 909361) (lf 7822257255745224917044)) (node (node (lf 106113677861009) (lf 7453340364479616499720) (lf 106113677861009) (lf 106113677861009)) (lf 114912455598217) (lf 2007261) (lf 126456320278586)) (node (node (lf 12550791339) (lf 7453277323980437848090) (lf 12550791339) (lf 12550791339)) (lf 186922681647172) (lf 3162411) (lf 136354475212896)))) (node (node (node (node (lf 1161964990027153412) (lf 1103492968507588616) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7449485359) (lf 10738139168) (lf 7449485359) (lf 7449485359)) (lf 66526426882073) (lf 3522875)) (node (node (lf 11879456909) (lf 16845668388) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 111063425695806) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 141302345490593) (lf 3539327)) (node (node (lf 10404369013426501148690) (lf 134703731114058) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1663171) (lf 2023603) (lf 1474612)) (node (node (lf 15235113123) (lf 104463000387596) (lf 15235113123) (lf 15235113123)) (lf 120960239304844) (lf 3514795) (lf 116561655005256))) (node (node (node (lf 11074084997) (lf 1130517865075179532) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 999887084515426336) (lf 16040583343) (lf 16040583343)) (lf 1558297154224275482) (lf 3178833)) (node (node (lf 14161207443) (lf 137999850078246) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 13959364688) (lf 35738356244535) (lf 35738356244535)) (lf 16577798375) (lf 109961363914776)) (node (node (lf 6375612447) (lf 7453115184498247565320) (lf 6375612447) (lf 6375612447)) (lf 15503843529) (lf 974935) (lf 116560447045686)) (node (node (lf 11745419427) (lf 7453223278585886048278) (lf 11745419427) (lf 11745419427)) (lf 1958095) (lf 3260687) (lf 8265105231896812109908))) (node (node (node (lf 13490069641) (lf 1130525562327777302) (lf 13490069641) (lf 13490069641)) (node (lf 12550840499) (lf 107763280150566) (lf 12550840499) (lf 12550840499)) (lf 53332690034719) (lf 3391835)) (node (node (lf 1237015) (lf 1130514568956166192) (lf 1237015) (lf 1237015)) (node (lf 864796144299327662) (lf 936859779073704010) (lf 864796144299327662) (lf 864796144299327662)) (lf 1957999) (lf 8486511163792654336024)) (node (node (lf 14966841503) (lf 7010555456314998652936) (lf 14966841503) (lf 14966841503)) (lf 57729259970569) (lf 1153058410315284712) (lf 109963645616186)) (node (node (lf 15637815433) (lf 8191264178321450680342) (lf 15637815433) (lf 15637815433)) (lf 6107619411) (lf 3178785) (lf 9150593984532266614870))) (node (node (node (lf 1695903) (lf 1130500274231050272) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 7453340383171314171946) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708973726) (lf 3252619)) (node (node (lf 963870386419851410) (lf 16846143582) (lf 963870386419851410) (lf 963870386419851410)) (lf 106115557105825) (lf 860241) (lf 8486340042399976734772)) (node (node (lf 864779649745617040) (lf 909801897425715208) (lf 864779649745617040) (lf 864779649745617040)) (lf 1663051) (lf 7449862207) (lf 116561118134336)) (node (node (lf 11879669925) (lf 10335485978) (lf 11879669925) (lf 11879669925)) (lf 1761367) (lf 3309867) (lf 136354877866086)))) (node (node (node (node (lf 1335443) (lf 1103509461182251016) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 7453340377673756033056) (lf 4228243495) (lf 4228243495)) (lf 66526426865737) (lf 3350935)) (node (node (lf 14026940553) (lf 134701180977188) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 130854635290686) (lf 105015911211163) (lf 105015911211163)) (lf 1013431976714698912) (lf 8264952076524132401176)) (node (node (lf 119857371898002) (lf 138002668650576) (lf 119857371898002) (lf 119857371898002)) (lf 11953868501719538221060) (lf 1859795) (lf 7896044233139708969014)) (node (node (lf 160531180961796) (lf 7453340366678639755276) (lf 160531180961796) (lf 160531180961796)) (lf 7449747535) (lf 3227913) (lf 117661166649416))) (node (node (node (lf 1351813) (lf 1130488178931875862) (lf 1351813) (lf 1351813)) (node (lf 4362477585) (lf 91270471270436) (lf 4362477585) (lf 4362477585)) (lf 9224371956933029675210) (lf 3342673)) (node (node (lf 14295441555) (lf 16845717546) (lf 14295441555) (lf 14295441555)) (node (lf 34638576148511) (lf 14898937944) (lf 34638576148511) (lf 34638576148511)) (lf 16577847527) (lf 8265096191712208519192)) (node (node (lf 4228112407) (lf 5903651732698609958920) (lf 4228112407) (lf 4228112407)) (lf 15503909071) (lf 16712130775) (lf 9150566945342316298294)) (node (node (lf 15503581351) (lf 7453250300183650320406) (lf 15503581351) (lf 15503581351)) (lf 6510223433) (lf 3227927) (lf 123159530176596))) (node (node (node (lf 147335631970308) (lf 1130494776270176282) (lf 147335631970308) (lf 147335631970308)) (node (lf 12282388643) (lf 122056931524646) (lf 12282388643) (lf 12282388643)) (lf 6376087631) (lf 3244383)) (node (node (lf 10256777044239291973655) (lf 1130525564072607792) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 860289795624386718) (lf 1044949469739286608) (lf 860289795624386718) (lf 860289795624386718)) (lf 909359) (lf 136349643374616)) (node (node (lf 6509830169) (lf 104462731952136) (lf 6509830169) (lf 6509830169)) (lf 57730333745161) (lf 2056411) (lf 8265123232001670463546)) (node (node (lf 127554490237064) (lf 7674566195271317061658) (lf 127554490237064) (lf 127554490237064)) (lf 14295916691) (lf 3326241) (lf 136353804124246))) (node (node (node (lf 1140957193) (lf 1130514567882424352) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 999892582073565226) (lf 105015642841255) (lf 105015642841255)) (lf 1843297) (lf 3449251)) (node (node (lf 48929945346057) (lf 1130511271360757822) (lf 48929945346057) (lf 48929945346057)) (lf 1153027620231151776) (lf 974931) (lf 8043645206227906461748)) (node (node (lf 1008911880453030032) (lf 999873890375893000) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1486237360290619458) (lf 17249018081) (lf 9150566950839874437184)) (node (node (lf 11879620749) (lf 8191210137324945391642) (lf 11879620749) (lf 11879620749)) (lf 16577716439) (lf 3260721) (lf 1130488177992351752)))) (node (node (node (node (lf 872488965) (lf 1130485979237498892) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 8560145022098342395936) (lf 11879702695) (lf 11879702695)) (lf 53332287234073) (lf 3506497)) (node (node (lf 1204243) (lf 1130500274633703462) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 122058944790596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1153045214430625952) (lf 102264782405656)) (node (node (lf 156132798840844) (lf 134705073340504) (lf 156132798840844) (lf 156132798840844)) (lf 14295802051) (lf 2040053) (lf 102266795671606)) (node (node (lf 1482917) (lf 999876089399148556) (lf 1482917) (lf 1482917)) (lf 14027448523) (lf 3178765) (lf 119860189937736))) (node (node (node (lf 1188963496839159812) (lf 1130496975025029142) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1581233) (lf 7453367401470543560740) (lf 1581233) (lf 1581233)) (lf 14832853205) (lf 3490133)) (node (node (lf 14295670937) (lf 138000118513706) (lf 14295670937) (lf 14295670937)) (node (lf 106115691405495) (lf 130856782774366) (lf 106115691405495) (lf 106115691405495)) (lf 1908841) (lf 8043744270026546003992)) (node (node (lf 10805829783) (lf 7674539163777948139528) (lf 10805829783) (lf 10805829783)) (lf 126458200178888) (lf 16577650871) (lf 136351656640566)) (node (node (lf 11208532105) (lf 111060741341206) (lf 11208532105) (lf 11208532105)) (lf 123709085573321) (lf 3408153) (lf 1736788))) (node (node (node (lf 385041) (lf 1130507970409906202) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 909818390100131878) (lf 1482805) (lf 1482805)) (lf 123710025195727) (lf 3408225)) (node (node (lf 100615985504407) (lf 16443277380) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926223028272) (lf 1071984262045827160) (lf 175926223028272) (lf 175926223028272)) (lf 131407076245678) (lf 100067638165556)) (node (node (lf 87046201075363972919787536) (lf 9127526408) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13490495625) (lf 2056381) (lf 9150593969139103825978)) (node (node (lf 163830319898658) (lf 7453232287984164061210) (lf 163830319898658) (lf 163830319898658)) (lf 14698569923) (lf 3211559) (lf 126458467762266))) (node (node (node (lf 2214731785) (lf 137999447425056) (lf 2214731785) (lf 2214731785)) (node (lf 855784546461073558) (lf 7453340386469849055280) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332287299617) (lf 3187075)) (node (node (lf 10268893321) (lf 1130525565012131902) (lf 10268893321) (lf 10268893321)) (lf 1597507) (lf 2023669) (lf 109963242962996)) (node (node (lf 2886000675) (lf 7453178237092054122508) (lf 2886000675) (lf 2886000675)) (lf 14027415749) (lf 3162371) (lf 9150593972437638709312)) (node (node (lf 96768433094796) (lf 7453223284083444187168) (lf 96768433094796) (lf 96768433094796)) (lf 48934106603593) (lf 3506485) (lf 1130494775062216712))))) (node (node (node (node (node (lf 286739) (lf 16845438984) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 7453277327278972731424) (lf 3288719403) (lf 3288719403)) (lf 53332287348761) (lf 3391803)) (node (node (lf 5436219409) (lf 1130496975964553252) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 999895880608448560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212065) (lf 3408255)) (node (node (lf 6107127827) (lf 1103509465208782916) (lf 6107127827) (lf 6107127827)) (lf 13624713411) (lf 2056439) (lf 9150566944242804670516)) (node (node (lf 12013854883) (lf 7453232280287582666764) (lf 12013854883) (lf 12013854883)) (lf 120960239354052) (lf 3293443) (lf 7896161336625625464904))) (node (node (node (lf 4630814725) (lf 16845471756) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 8781559994178788212768) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3457353)) (node (node (lf 1728659) (lf 1130514568285077542) (lf 1728659) (lf 1728659)) (node (lf 1581245) (lf 122059347443786) (lf 1581245) (lf 1581245)) (lf 61029942616103) (lf 7822320290746845429784)) (node (node (lf 2214846491) (lf 1103512765488545886) (lf 2214846491) (lf 2214846491)) (lf 13893181635) (lf 8121147479) (lf 105565330604086)) (node (node (lf 1324114369164140578) (lf 87970996813846) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 14966972619) (lf 3162383) (lf 1638472))) (node (node (node (lf 10268778629) (lf 1130514567211335702) (lf 10268778629) (lf 10268778629)) (node (lf 3959857203) (lf 96768163708966) (lf 3959857203) (lf 3959857203)) (lf 1826911) (lf 3277145)) (node (node (lf 954862087250788484) (lf 16845766704) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015911309487) (lf 8191291221909447508030) (lf 105015911309487) (lf 105015911309487)) (lf 15638257865) (lf 8265123213309972791320)) (node (node (lf 14966579355) (lf 91268592222216) (lf 14966579355) (lf 14966579355)) (lf 44535120437257) (lf 206716307161176) (lf 105565599039546)) (node (node (lf 11879620745) (lf 7453340372176197894166) (lf 11879620745) (lf 11879620745)) (lf 1008921229322158224) (lf 3440925) (lf 9150566962934502342742))) (node (node (node (lf 1433745) (lf 1130534358689366042) (lf 1433745) (lf 1433745)) (node (lf 1098981675319574692) (lf 111062083518506) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 122610245099679) (lf 3285391)) (node (node (lf 819742003801809042) (lf 2007128) (lf 819742003801809042) (lf 819742003801809042)) (lf 106115691323553) (lf 7449944145) (lf 8043618184630142189620)) (node (node (lf 123705863905425) (lf 855758701897170952) (lf 123705863905425) (lf 123705863905425)) (lf 128106595131529) (lf 2007229) (lf 109964048269376)) (node (node (lf 12550758563) (lf 792718202718519322) (lf 12550758563) (lf 12550758563)) (lf 14295916741) (lf 3195179) (lf 1884262)))) (node (node (node (node (lf 1204357) (lf 1130514566271811592) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 122056528871456) (lf 3154468903) (lf 3154468903)) (lf 53332287332425) (lf 3211583)) (node (node (lf 14026940557) (lf 1130507971080994852) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 114361960628286) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123709890896033) (lf 6862999526919656341528)) (node (node (lf 120409073901723) (lf 138002265997386) (lf 120409073901723) (lf 120409073901723)) (lf 1728707) (lf 2056419) (lf 136351522422836)) (node (node (lf 8338730055520019054755) (lf 111060070252556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1695823) (lf 3383707) (lf 9150539933640156676168))) (node (node (node (lf 13221568645) (lf 134699570364428) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 1044923081460219936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1558295504352788506) (lf 3211601)) (node (node (lf 12013756563) (lf 1130525563401519142) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 122059750096976) (lf 4362592315) (lf 4362592315)) (lf 15638257831) (lf 109961363914776)) (node (node (lf 2080595991) (lf 630578720528236552) (lf 2080595991) (lf 2080595991)) (lf 15503909065) (lf 974903) (lf 117659958689846)) (node (node (lf 12282290339) (lf 738672808166719510) (lf 12282290339) (lf 12282290339)) (lf 16040845519) (lf 3293455) (lf 117661971955796))) (node (node (node (lf 13490135177) (lf 1130534358420930582) (lf 13490135177) (lf 13490135177)) (node (lf 12148170915) (lf 111061815083046) (lf 12148170915) (lf 12148170915)) (lf 6510338135) (lf 3440987)) (node (node (lf 47832447000599) (lf 1130517867491098672) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144299327646) (lf 8560226109981379395658) (lf 864796144299327646) (lf 864796144299327646)) (lf 909415) (lf 9150593950447406153752)) (node (node (lf 8191210140627843104918) (lf 7453277314084833198088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 57730333810761) (lf 140754200477940) (lf 109963645616186)) (node (node (lf 96768164659336) (lf 8781559988681230073878) (lf 96768164659336) (lf 96768164659336)) (lf 14430150867) (lf 3211553) (lf 126458199326806))) (node (node (node (lf 1695919) (lf 16442982432) (lf 1695919) (lf 1695919)) (node (lf 65424633159703) (lf 855777393594843178) (lf 65424633159703) (lf 65424633159703)) (lf 1008928926708908190) (lf 3375481)) (node (node (lf 1253401) (lf 16443572328) (lf 1253401) (lf 1253401)) (lf 141300197630113) (lf 860209) (lf 9150422829054728552500)) (node (node (lf 1008894837821472912) (lf 8191264170624869285896) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1486237360290619458) (lf 210014640652382) (lf 117660629778496)) (node (node (lf 11879669901) (lf 127553684439066) (lf 11879669901) (lf 11879669901)) (lf 52232775720983) (lf 3178801) (lf 1103458883646619656)))) (node (node (node (node (lf 1597587) (lf 1130531058946473992) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 7674701306558673305632) (lf 7449468967) (lf 7449468967)) (lf 48933972287513) (lf 3375425)) (node (node (lf 11879587985) (lf 1130525563267301412) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 111063828348996) (lf 102816351084699) (lf 102816351084699)) (lf 1153045214564941984) (lf 6863008534118911098904)) (node (node (lf 119859250970779) (lf 1103503968455868496) (lf 119859250970779) (lf 119859250970779)) (lf 1459205866317692932) (lf 1859763) (lf 8043618185729653817398)) (node (node (lf 1315079680977813508) (lf 7453367388276404027404) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 6375989323) (lf 3260681) (lf 117661166649416))) (node (node (node (lf 1613957) (lf 1130491477466808342) (lf 1613957) (lf 1613957)) (node (lf 1369129474381430800) (lf 792723700276658212) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 9224371956933029675162) (lf 3375445)) (node (node (lf 14295670931) (lf 1130507971483648042) (lf 14295670931) (lf 14295670931)) (node (lf 4228341815) (lf 15570108504) (lf 4228341815) (lf 4228341815)) (lf 16040911015) (lf 116558433779736)) (node (node (lf 6375596055) (lf 84671522357256) (lf 6375596055) (lf 6375596055)) (lf 117661570236610) (lf 16712130743) (lf 123157516910646)) (node (node (lf 15503646887) (lf 765694405930991638) (lf 15503646887) (lf 15503646887)) (lf 12396644407632502259728) (lf 3277079) (lf 123159530176596))) (node (node (node (lf 1187981) (lf 1130496975293464602) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 127554489745446) (lf 12282388627) (lf 12282388627)) (lf 6376054863) (lf 3277151)) (node (node (lf 10256777044239291965458) (lf 1130534360165761072) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1581121) (lf 1071971067906162768) (lf 1581121) (lf 1581121)) (lf 16040902862) (lf 6863008549512073887796)) (node (node (lf 6509830161) (lf 107761266884616) (lf 6509830161) (lf 6509830161)) (lf 12101532535098123517960) (lf 2056379) (lf 119859250413626)) (node (node (lf 127555161342088) (lf 720660608680460314) (lf 127555161342088) (lf 127555161342088)) (lf 14698602707) (lf 3227941) (lf 123159932829786))) (node (node (node (lf 2214731789) (lf 1103496268653133856) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 111062486171696) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 3473785)) (node (node (lf 48930482233353) (lf 1130514569895690302) (lf 48930482233353) (lf 48930482233353)) (lf 9445602264933595480224) (lf 974899) (lf 8265006135112823734324)) (node (node (lf 1335331) (lf 1044909887320686600) (lf 1335331) (lf 1335331)) (lf 14698537163) (lf 17249018049) (lf 123158187999296)) (node (node (lf 12685025421) (lf 936833390794637338) (lf 12685025421) (lf 12685025421)) (lf 14967038103) (lf 3375413) (lf 1130491476527284232)))) (node (node (node (node (lf 2483101701) (lf 1130491476795719692) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 7674755349754201849888) (lf 12819243183) (lf 12819243183)) (lf 66526963769369) (lf 3522881)) (node (node (lf 1812127763) (lf 16443031590) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 127556503011396) (lf 12953559227) (lf 12953559227)) (lf 15504007363) (lf 102264782405656)) (node (node (lf 19059179546) (lf 138003608223832) (lf 19059179546) (lf 19059179546)) (lf 14295834821) (lf 2007253) (lf 9150422830154240180278)) (node (node (lf 1351813) (lf 1044912086343942156) (lf 1351813) (lf 1351813)) (lf 1712335) (lf 3195149) (lf 123158724870216))) (node (node (node (lf 9740205143287027277828) (lf 1130500273559961622) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1450129) (lf 909817290588504100) (lf 1450129) (lf 1450129)) (lf 1810651) (lf 3539285)) (node (node (lf 14295670917) (lf 1130525563669954602) (lf 14295670917) (lf 14295670917)) (node (lf 106115691405487) (lf 130857453863016) (lf 106115691405487) (lf 106115691405487)) (lf 8121032807) (lf 8265105198911463276568)) (node (node (lf 12819112095) (lf 693629115311538184) (lf 12819112095) (lf 12819112095)) (lf 126458200178882) (lf 2039929) (lf 7379562422871689527354)) (node (node (lf 15637733541) (lf 10067050518) (lf 15637733541) (lf 15637733541)) (lf 15101206729) (lf 3490073) (lf 136353669906516))) (node (node (node (lf 647199) (lf 1103492969715548186) (lf 647199) (lf 647199)) (node (lf 169328347856932) (lf 8191264187117543702566) (lf 169328347856932) (lf 169328347856932)) (lf 123710025195679) (lf 3440993)) (node (node (lf 118208171548823) (lf 16443326538) (lf 118208171548823) (lf 118208171548823)) (lf 175926223028256) (lf 131407076245678) (lf 9150404814656219037748)) (node (node (lf 106113677910169) (lf 122054918258696) (lf 106113677910169) (lf 106113677910169)) (lf 15638077641) (lf 2105589) (lf 126456320278586)) (node (node (lf 163831125229611) (lf 7674593216869081333786) (lf 163831125229611) (lf 163831125229611)) (lf 8043744303020015894674) (lf 3227943) (lf 1785946))) (node (node (node (lf 3288473609) (lf 1103503965234642976) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161190) (lf 882802289893998640) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401457315920) (lf 3219847)) (node (node (lf 88520954929289) (lf 1130531062570352702) (lf 88520954929289) (lf 88520954929289)) (lf 5033730115) (lf 2056437) (lf 116560312827956)) (node (node (lf 11476967587) (lf 693631314334793740) (lf 11476967587) (lf 11476967587)) (lf 14027415693) (lf 3187075) (lf 126456722931776)) (node (node (lf 103365905563788) (lf 91270202834976) (lf 103365905563788) (lf 103365905563788)) (lf 66526426882133) (lf 3522869) (lf 1130496974085505032))))))
set_option maxRecDepth 524288 in
private def p21903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ac606885b171e236a61bc4db120530860f588b6971f2e3c2ae85550ab2155c61b8c39184230ca61cc5130a0e0a0261bc5130a0e30d61408c2d85ae155c6188c2c9867155c617cc310e91305e045816c981b30ac6068c1710b130ae2ab8c2b183e216c0a2823d05a130ae6158c2f10ba0abc6158c2f10ba08f461882390a26141c61981b704fd30ce26c878510cd30c615b82af0e5130be5c7823d0a26141c1408c2b185e1ca415b88da985f30ac15788da9857144c2838557047a08e43a48c2f10b62e3c1408c2a985f155c168814510b530b6159871c98571c7415988da985307842f4866d0bbe2f44613c4a509ad303660688c6984b091c12f4c2391ee0e644814c2185ee04ec08b4b8f82862e3a60fc22d043e2f9a606c145171e144c283855704622f9c11682d5181a0a0a60ec249056e0a3a60dc22d16ff0e8c26d46838d0a1a0c5b84b0380ca02445bf47f596061fd260cc3af09b5305e1188be7182b08b4609c3ad09b530461d18070981f081c104889a981b06dc26c4c0b872e2ff2604c06d09b52fbe5f78835024e20da5d5c1dd00c62eac2f345e58cfa1792603c555168622e2602c66d0bbd300e2e88c018cda16525ffc55507322ff65a188a697f7018c5c980d697f3021c03146058d0a18125fbc17d179d2fd62aa8b4297e7020c03f87f68f0b133c3c24bf196da15125f7c129025e21423e2c3ef0f892fb627588e4966300ac5984beb96de15125f4c5570a26141c09f828305a9167e33f859e97cf23cc5f2c4e5118d2f8e5dd891897c32eec4184bdf80160dd25eec5dd17b719fc2f34b7d96fa177a2c0c17d0b022f425ecc5a70cfa16723b2c5570ec92f5e2d5806297ab13ac4544bd382ee07aa5e8c17d03492eee1d58bba979f068c2c0c5dd0b02179c0ee4bcd8aaa0e645e4cb4311992eee2aa8bb187ee11ca40bc8171761218e01e800101a1205e5dd88f30aba15642ab8817024a05340a48145027e0bec1668269037a210c43188c6977f19b42da4b938b6a2df633685aa90c7201c106807f10e2216c5df80f1013e16b459780d0902f08a45be8bbb11e615742ac855705a20b5403882d705f609e45c98555102e2f245e68afd10c604bc275884890c713ac4314bcd979a219409b8834979b04bc099884c902f231c1c78bcd00fe06f40df84e9102d2f361068b8c97970e7c4724bc990b204bc41f4bc78cfa16c25e2c01f00fa03c45e1c03d1717018c5c58590977708a45dd855d03f52f0611b85ef0aff15fc2f281dc977f23b41cd8062977b13a44604b7d8aba15642ab806501162df25ddc557030a07aa5ccc17b07060dfc4848913004e0bfc00645db9732176a5cac55517122e3448d8b8717292ee609780d0976f08a41414bb5846e2cec0d14bb38cfa176a5d8c55d0aae07fc101822517592ebe1018bad82fe07aa5d5c67f0b512ea609f8557043e2e9e17382d096ff15742ac855716fd2e965c585cc974702840734ba183462e7e2db86670bc12e76068803d173716c45ccc67d0b212e5e1b080508b13178c03185890b5d2e3e2ab8555171d2e5657e89289727155c2aa8116972305f40d14b8f815204625c6c23700c617bc5c5c67d0b4d2e262aa8087046e17bc2bf85a700c60e445c24b878aaa0e5c5c2cb4312252e0e0328b8180ce0b525bfc06701262df617d82d095db2bb42a14af1875611ca167c52315e10b36167806b05992dee28f831f088a0faa2a7c51f0a9d06260c381890a3516361f1863d0a8e163433c458f8b1e1a0a5bcc15509012dde14784f908592dd6070828296e7042408f4b718a4615ca5b7c26116db19c42fcc6810bf1163e2c7866f0a8d2dae037847096d314dc5ab4b6789f209825b2c5230a8d2d8e0c0801a96c30f2c2164b5f8a5e15ca30bc15b05bd180630b85fb8d0a18022c5c5fb05be162c30d4b5d8d061a142fb4b5b848a09825acc0cf04e52d5e2bb8b558a3a153a31dc6750c7516fe2c685be96a718dc5a8c6850c952d3e2c5860304e52d362e38b4b8cea17ea5a4c015002e128a5a3c47f168b19cc33a865e84cb099405280c096870e94186837a968314841528266967f03ec59ec0a10181154e2ba85529677176c33e85ee853b155c151829c9673155c14e446b8756052c1fb846a966f0a9c2b54b3580d201b40b74b33867214e419b4b31812204040284b2f8cce16da596c3a516570ce4256c4a9095a146a0c1c2a1049a099a0c0c1810306146a594c539074a0ce2593c3a5066d2c964098b23874e0dea590c091027a03fc0b64b1f875e01c21efc0a707bd2c7622183889637142428a83f896330e8458bc14108d52c562bb8552962714cc2a84b11812204f407f816e8ca719f43294b0f81f60284061417588860e320b8c17500ca05c2586c2a30e952c2e28e855296130e841e34b0780d605ca582c22109b9123e2ac855b09391226248848f0ad5121624484850ad52c0e407842910252c061fc853915ff0e7c1ac846d860a0ce2234c46d00da11a257bc39f15ed2bf60a0848b074211ba57dc39f06c20ce21b2c09506ca014257cc39f06c20cda57bc361078d2bd62888503088615aa579c5190a1606dc14143c5877a0f140384af18a8a2bbe2b88aed8cde2bae342868295d3149c2068546816302c408a4ae78a52151a572c3d307aa006a571c249055a0a32570c185044606ea56fc3cd0855) (ReplayFast.packedGroup 6 0x1564118830088af01ac2ab817702fa07ac41e426b829e052c0a688450282144c28382870aba1564135830185ee30ca135c14b029e319c41a883b029a211410a85df0cda17a40b1883d034f05f4625416398ce052c41a8141106e07bc08d881c829f144c28380cd034e2284135830105560a1c340871508ae01d43a182ab019a319c0a788ed013e09b410a806b0aae13ec1458163034605dc0bc81eb175a221c0fa882282c704942aa85e30cb216e406b844f08a615f40b1873088af09b4340809f042a049441388ed0cd605e40d185e30cb216bc2dc806308ae035a413c12504da0854036806b02822f4c2f186590b5e018c63687238aaa0e646344715834e2284135830104da0334289850705560a1c340807f06061c543a1872312511d0e41386808e4708542ab8723117e0a2c38e4723824a01b403585550aae07ac00c837b171a0e644884715842a09b403f83030d0204943a1856d17291a06633806d00d61c8c2b684db10cd19ae03584fb05162eb445a81ed111913ee2aa85570e2a1c5a180c30111b50c0e036806b09b50c0603580cd034e2fa4438426b834e0334633806b10aa0b6c135885d17d2214216dc141029a21ca135c06b019a069c42a886305ae22840368885111e3084092806d0aaa09ac47c80810726018c2d385a90b5619f433f866d0b2218ac2ef81a5094a2d0c47b842906de0bf4002826f86720d04020426b986e09bc1358c21013e033418081a50bc619645fa88f7072e0b6a180c06d00d6141c28884a509be240c25388ff06be0fe419e42db824a16bc2c3806300fe322416d800d0c320c0418186810cd613ea61bcc21024a30dc0d185e30cb216e406880f511f530de036806b111f085c61b48859142069c066806d00d6155c5f482cd04d21d0c10b8c6c8e870334092803b0e85218e47e8be91101215606685130a0e0aac429c2871859209e1368215019a049401d81410e87204406885b70cce17845e9472390ca05044284715888e033428385570a22114c1fc87148c230acc635457d8aaa155c39182b70e85069e2be88a10ab2155c0d38269059a15740a882fb029a03c403e8c67024a216c476809f0c22223460585910cfa16c406983ef11d11846633882710b515f6078807d18ce04942be8611190a214c42e88c901a216c408d867d190220a42c8803f03ea007c4474853824a15f430880f100fa08545ce46118afa319c42980f100fa049442a88a301a2218c2da88210cda1844442889b042231fe14582ba8afb214c2be88a0910b07bc0f8889d110a082c00f8237007a30042f9486398ce046c42a457d84da308403e80cd024a32042be88f918fe007400f80211052223c47a81f50702317447b820907222e32429c0f100fa0334092855705ae214c13482cd10c609b46408c210afa23e463f801d003e0084414888f11ea07d41c08c5d11ee08241c88b8b9716011263fcc6710ba027c0a880cd029e03c403e81250ab615542ac803f0b2219f42d880d307da1274234457d9902319c42e809f01e201f40368555191200fc2c8867d0afa003417e837b18fe23da644c01d004220a41c188f498ff319c42e807d007e164433e857d001a0bfc63f88f4984301ac2ab817702fa3082640cc8911f2320447a8c8b869623ea644c35111f53206633885d18ff046c1c1882898fb01f40224c5787da11d4234486385ae155c4298269059a0acc451485381e201f46338125034e215406885b10b6e19f433385910b5a214c0318863110a302e00f803c90c701f401e801d104207d444e81f1181d214e60588af029a228c16c8c571139069e078807d18ce04946428c7d10b2069c42981ed18fe215a0d3c0f100fa319c092806d00d605e45ce8863042e196443385e3034d31f60928c8518fa03c403e80d10b6219f42c88c81104a321e00e803c990b03c403e820917393206078812501a216dc33385e10b6219f42c8807d00da01ac6408b9d007a085c001801f1906069e0d384a509bd320e46181ed11313206078812500fa31fe1078b9c98fb03c40928c7d01a216c433e85910b6e199c2f080f100fa0494036806b173a00f4104820f042e000c00f8bad034e07bc25284df118531f6078807d18ce04945ce8209041e21640f7885698f7084410388c898f301b40358399125231de25b84de981715546054c758432230a639c55518e32d0c47b4bc5978a221a5e9c06b0aae2e440d18bd310d52e7643186590bc6068c00380031739218e2cc85b910c531be1cd8b8696fb2df40d44c6d89b6220a635c5550aae0abc38b4c69968621d2309c6670c252e960318ba502b9319e0828b8e98cb136c4274c6383de2072630c555072e2d0c4234c5f872e018a62ec8c904da20fa62dc6590bd92eb62ab8889175a22ca62cc8670516230a312c66d0c49315e1c78bff1162315611084da97b32f640314c538b52018a628c8b305162322627cc3f05c1209e08d81f5104d20464258810989b30042d040d1813e0342625c28b03b5312615782dc988f086c0f54c458aae21f2303c6810c0d310e33385ea988318d430a85a4987f19cc30d487d830a088c0f5484b909620dc07b87f2909703d407987f69023212c43e80f1102130f65a284809877148c2a24c398d0e1936340864c8ce719d43394c2b8b5e018a320c6410cc61a2a31cc6810c7130361238260971f)) (q (ReplayFast.packedGroup 6 0x15742ab81eb00e205fc42a410b91da042c446822d085223841d484da89bf08b426d410b8852042c2ab828b110a311411381eb02ee1f145bf84de90ab023c10147c58aae089c0f580190aaa0ea41bd44df9216229c1d680810726085426f8715894a0c021b9c20509b5053e11384da820f2e3c2aa855706e604fc0a08107029e1c5444c88fc8e2b041c2aa85570eb2053c0838373028204fc09e85550a0e1444145884507f21f1447d414f80d601b40a784db06e6050409f8c4510a9041e0368bf506e6050409f806b111a136c38a81070ada2442083c3730282053c083807501023114442813f111a0a2c09e88970a26141c2ab8429123e03d434f815f186a1d2244bc731103a0dfc4244857917e208c45d842906fe22e21b9c10700fa21c2083cb8f029e3114092806d00d6041c42b813d027e050416d889700c616a433f85c10bce18ac63b8555168621545ca809f021a0a2c1b9485786062e140a681070aaa155c42b8b99168622646114b9990ae01ac036814f170a053416d814b020e04942aa80630b4e16a433e867f0b2217042f3862b16862e5404f810d051621cc47b8c8101e20dd4002803e972b21144238b87904e0dd242bc30300d601b40a78b85029a0b6c0a58c4510ce215a5c2c14f188a2e1418188f3042622d25c2c303029e225c0838c45024a018c5c28149024a018c2d4867f0c56041c2aa8b43170e002404f8375108d2e1e43885551686049403185ab0cda16d42d4867f0c56169c33e8591020e210c42e80f107da2e1c1ba88e0970f01b417e8005066e0d0401f4b858b5219fc315855510aa23fe47f890396860dce1b988f691ff15542ab889985161d6242ac8b7109b22fc2b688c2820f053c622812500da01ac083813f0282223416d8885112e1d0e03185a90cfe179c14581de8e63213421488468e2b24a4214888e8b2b213c1cc884685b70b6c108821318ee240a16dcc45116e31dc42a41078e86052c16d8303020e1cc44414107829e31144338061020e042438a812500da046c44c839917ea211c41580f103ea224c00f817b03b617a433685830b2a16d4006803f10ba0bf41a083ed066d226608d8061020e04244478833072207d448d81df11322e642f4866d0b05219e603839911850b6e3a1814d029e311447f82db1073215443342db8e86052c092855500c6169c2d485ab0cfa19fc33685910b9a179c31585b510ae2d0c41c82db10ea209c1b84839820e04240a5814d0e2a053c62281250aaa046c41c80f110ba03441f6826908d211d40ae80f103c230b40018c81007d20e640e81f51071215e0a78c45024a1c54435883d10ae07d45e247438212053c6228897024a221447f88f304261d0a47fc14f00da01ac63b489780da01ac2aa84db18de31e4335488f8aaa2e12446c55511fa2d0c21488f6910b301c21488be90cf22dc109890290cb018c2d3867d0b220102431c28b021a001c0ed4839907a216441c485d81e2034a42cc17b03b5215e0a78c4510d6319c42b811b104521561088c74906b30043184715829e01b40358715106a232463b8816906b1c54036806b106a2f3426d88d6906b053c6228715116608446338859051604943a1482784220a2c00581e08e2b01b403584db0e291cc61cc88348e2b053c622881704de1c5463381250aaa1cc441388671106316409e8141109e24a404f8b8700c616a433f85c1021a10a45c2482798ce053c38a8817188a09bc4138730906b1554391839b1069209e5c7882710d60504428c56d117d209e0928555051615b441381df0bce19fc2d480630e4620d60a0866a904f0e643a1c0630b5219fc2f381de8e63311409282db10ba22dc47e816300c616a433f85e70c5631cc21483750016077238ac14f00da01ac26d88170e2a0b6446d4715829e01b403584db102e15642ae815105ee31141378c670aae1cc438a8c590e911c5609287148e630494481871589a62e322dcc0f101a1115e2d3806284df31ec10588b6829f01b403584db029d09ae145875482c715541cb8c70829f053c0a48163034f069c10b82191145069e45882151205058e135814f027a05240b1812500d6155c13788b11106240c4948b8700c6169c33e8591034e230c0f5817f1132302c07b8924834f319c4338125170e018c2d4867f0bce069a137c26b029e05240b18c670aaa115c45788fd10ca09bc45f828b0b721a061cc866b968624422dcc26f117e05f4092858980c613ee2d4867f0bce0782137c12500da01ac2aa855703d600640bb817f06f6225c488801f07320c0403184a50b4e19f4137445784d6053c0a484570ada228a22bc457029215b4610445787360494267830084df1644137426b829e04f40a4816318ce15542ab807d00fe01d4040885110e62204436881f10f207bc1bf886b10ea0a2c2148758829f058c0a7812500d6155c41d884d08ae3184135883d03d60064181884f042e13ec180807f00ea318c41f44fb80da141c28884a507f20cfa180c589034909ae0a7806d00d631940a7883b041e058c4268c6108ae0494035856d108a2fa441b807d1755058e0a7814b029a21142898507050e30b40a7814b1076115c6338835029a211410a8141106e01f42898507050e0494036806b0aaa09ac0d284a50602137c41f884f1686211c1cc80630b5219fc2f38163189620f2180c8450aba) (q (ReplayFast.packedGroup 6 0xbf40058c35068220a21d4c55507260e4433543738b3a31540d38b930aaa2d0c09880630b5219fc315810b06e60d4448a83a9124924561a0813105fa002c414c71506710dce2aa8b430b5219fc315810b06e60ea4479430180c6169c33e85910082000c1804827812e05ba2cec10b0aaa0e3c41388fd02662d0c1d688f7034e018c2d385a90cfa19fc2ce85e70c560dbc002800b1052077445b482983de015441443a98ada0ea2413c3ad071e04c40d38063099a24541a8856d123d13362d4867f0bce2fd441384cc972722bc2b688b0922b15545a185a90cfe18ac1b984cd0ada0e3c08583a8899b16a433f862b071e042c1b7888e87530dd448843738b4e19f42c88c3484d70ec42ac855b0932042c2aa85571252220c5fa847b04d5042e083810b07520dcc039807d00fe020463c8c6d043e2ea443c848f874201c21b9c10b099a0dcc24782291832205a247c373099a311448a83a90aaa23245a18be904de308c5c94373899a0dcc2aa810b020e245423783a918ee123c04d8c70899b303c2668be4991317340ae4c83813e2172266c4cd0aaa042c083891508e6144c2838557043e0b541fb8282899b303c26683a90aaa3224640cb431845303e48a88f309be042c1d489150aaa041c239837318aa0fb445188c918f22eec0a78c0f024e211445b809f02fa21742db86670bd604240f04373922a0ea41b98be911e60e546408817119208345c94c81922a042c2aa810708de0dcc1d8855b0ab20874640891506e62fa4479839505b62e4a1b9c3b10216041c48a837311e60e546448c8317cd32260d38b9299071554237855b0ab232065d4849c9727042c2aa8107122a11cc1f683a911f72eec42288fb013e04bc07a8b8b80c62e4c0694373922a0dcc1d489150aaa137c5c58b43072223da5c5c10b020e0ea45dd884511f604bc07a8351171531e62aa88f915fa21ca5f7c1050aae049c5f7887304f20b5263bc55515fa2ea447c4c758aaa0dea610c62d076d245608583a1122a23923b2c4cf0ec9245608583af09c623ca1d4c10b020e155428985070aae0aac1d4807300fa01fc03a808118da308414583ab18e2245457e886917760a1c6398836922b0aac22385130a0e155c5f18c61122a22a2639c26d0e3931c610e807098db15544368afd119d30862aa882d15fa21ac0f7881e905b20b40f788ba875315545a183a897a70e54487cbe9111d225e1a383b68d3f15541bd8307043a225c038808d02e90ea61d481310216041c2aa8c21071e11cc23783ed08ea1a7c5dd8847121e027c07a80d30b6219f42e68bd317d2244c1ca890b15fa21d40ae82d9119a08746144bd3908e08445e988a68d3f042c1d48c21071e0a2c108813107320e4434f8be918ca16dc33385eb03bd1a7e2ab8555020e0e3c23782ab0a26141c34f8c55186e22c45dd891584da0a1c38e469f8556111c083855d0aaa144c28385590aae2eec1438c2d0e920bdc0b48afd0d3e318407a891498d70b643a44c69808a300e601815c98cb155408383ab08e60fb461b809f01a603d44924c63843a136a630cbe3109130de5dd884e970b04c45c24c35800a0102610c3a9042204c43a148ad87420ebc48d43a98aaa2d0c098810b020e15545cc8c2107520e541cc88671776242c622859515fa2ffc1368875190a30d446643a998420864098810b020e155403185ab0cda16d41d48c4517760eac41e8473013e0fb406980f511790ea6610810b182630dc08581310432018c2d5866d0b6a0ea441dc1070aaa2eec1d5883b08e6027c1f680d301ea22b21d4c21900c616ac33685b50b4e19f42f782ab020e15542898507075201bc23983ed17760a1c4698c2d046d234e62e88d3107e316607a80d48753041c2ae855b0aaa15642ab81eb02fe080c1d5846f00e20ea4045849c986f042c0838c35843630a62ad85550ab20eac23780710136025c24e4c13843204c4083855511362eec1d58c13107930860858b990556041c28985070aae230c62288b117760a1c427826d02121c72609c473013e09b41f68bfa97eb16ac33685df0b4e19f42c888c3188a22c415581a7020e155c641821b02f2302c0f581a301de0054134826d01ce213a5ccc3af17322fa611584da9733041c1d7813117322f145dd814f113622f441e80f517a709b45ce4bc58416085444e4bad8aaa0ebc23983ed02622eec0a7889b170a20f25ccc3af18a92e1604f826d17f522e61cf80708217042c4764897873a224e04d8070821715545a1810a910b007402a410b8852221444b842902162232442c10b0852244c44288b9042631bc099889300c601f403f8875119a2ea42b688f69127042c2148913110a22e41098133020e155c2d5866d0b6a177c44688f705aa09a45c888a71126205a442c429110a01fc03a88cd03de20aa44bcc1f11ed224e13c8ba90e6216e443a488d8ada244a442c10b0852244c6378133020e155c62281eb114e00540bb817f042e224c031801f0b4e16ac33e866d0b22177c01e81a301de09a407382d50e6209b447b410b8aaa2d0c0854855980217a2085c885021622341d18897040a08ac11388af10aa22fa44bcb7f111b2214488891901020e44609806f040a08ac1168227115e23f445f817d02621f12442cc130852042c2aa8b43044e08ac102806f1172229c42ac17d18511f1661383008753) (ReplayFast.packedGroup 6 0x31bc16d836f11e60e644338c45099a2bf417b872316862eec14388f705b215f2266c5550cd50dbe00280070aaa246c1cc8b4312150b6e5e688d684f3001413788b7180e0e5c5cc88be84df0e3c0a7400584d62f9c002822d000e09bc5bf82db115109be13c826f040e041c0028557045a0b5413480071722178c32c85af00c604cc26684da84df09e40038005045a306c083855705aa09a416882d7117631140f588a902ee08245da400584f2001c135810b0aaa0dbc0028c4504de018c2d4867f0c5623fc2dc800706de09e41358005188a09bc03185ab0cda16d408588c3116e22ec2ce85c1177a0d7c257833c8b83230c085887116f916e6003836f04f209ac0028c4504de018c2d4867f0bce17042dc8715075223e22dccc4511760ea61d18be886032bfc47a4005800e0dbc18081a700c6169c33e85910216155400288f911462d0c47b83a915fe23d40108c8b00810ea603185a90cfe18ac1d44005800e0dbc18081a700c616ac33685b5000a22c441d856d115d0016003836f0602069c13c810b0bde16e425284cf00c6169c33e8591111e001457f804112120d2c49245ef9236133c2dcc0630b4e19f42f7868104d2184411b4301800e0dbc13583ad0b7231ec3e2830111451f1603185a90cfe179c2e087158216218a2dcc3ad0b72053c45b45b9800e0dbc1d682790416053c603889b00c616a433f862b075a042c26b83a997be1c521b7c131024e31e43ec427984d62f9c13c800704d6306c4674279800e09ac467810b119204c413c88d70432018c2d485ab0cfe19b42f3862b0b6a0dbc1d48c45170e22ca1d4c39f1192235c098889d0b720dca13cc00704d6233c1d1810b0aaa155c0a78278800f001c1c783950722223c5e984df072a0e4444783a9071e042c08385550a26141c2ab84db044e301c5a18bbb11ee229c14388470d3f0a2c136871686df15545e4400784d6001c5f3400580c616a433f862b021600141b745b9820e155423983f707da234a1b9c56d11a9001e60a800705b70eb45f44007820e15541d68007026204bc41c400786e60eb400388a3029e082418088b6800f0dcc10580630b5219fc31585c1075a042c2aa84d705b60a2c0868009000e1c541b78bfc85b70eb426b84db044e0b6c255835311810dce13588c902620eb40a78be9116622745e2830182fa1f1216dc89b184e0c0213ccc510eb109ae0838373043a09ac1c7827909b631bc47983991126155448c890b0d3e11ba13cc38f072a0e44487426b86e60874083826b04f204c45f78ba918ee1f6213cc26b06e6087462281070aae0b6c5d482d504d209e442484db11e622f410980630b5619b42da88930b7122f608388931175212648189150426018c2d5866d0b6a0e7c2dcc8790b72212216dc26b06e60874622810b020e167426d82db00c616ac33685b5172623ec45e4b93912623e22cec3ab122a16745bec56d109524561d6839f1235240e1cf88ba91f715b4038809b123513361d783a3123109ae1b9821d020e1554266826b026204bc5f78ba910731f645d8884484d709ac1b98107043a155c16a827904d22ea42668c45107223ea135c4cd06e6087408382db00c616ac33685b504d622f461488fc917b311408581070aaa155c4258473113221c61f683f7107a22f404f80f501a5212e2aa8557113222fa135c4cd06e6087416d80630b5219fc315810b0aaa212c48184cd06e60874083826b012e01c2135c4470ada09aa425c4cd18c60dca266c373043a31140838557099a0aac5d482d517de09a413c83ad11e620e645a821300c616ac33685b5108603440788870899b13341d587d8899b0dcc62283ad1072042c2aa80630b5219fc315890306e631141d6883900c6042c2aa8557099a15b444c83ab117d1f66098813311f90dce1b9884b0fb2087c083889311c923ee26d88f290972f2c3ecc373043e041c614882907622ea42ad855909321f644764829975221c23ecc10b0aaa1cce23d87d88d032df40314595841e2e421b9c5550b2a0dcc1c78c5519010dce1b9859511f2041c2aa868111fa31e41d0812718aa11cc0d383ed00c616ac5dd866d108a16d4641468186e6165447c809b1146041c099868118aa069c03185a90cfe179c038821b116e05f40ee468186e616542cec39f11f116561b9810b020e15542898507026216741c7868108de315423a8b4317760a1c2ca861110522ffc1368732905300ec2aa891b18ca249457e85b11096220c33e8c888d0315544148c6f0d0224a2414c38f18a91676098859d075631540d380630b5619b42da883b0b3a0dcc1d58131020e042c62a81a700c6169c33e85cd0aaa11bc23a847307da111c01d85130a0e2e146308afd17760a1c41b88110c2205722cec3730b3a31540d3810b0aaa155c47d8899020e15b448c88bf013620a247dc13100c616a433f862b0bce042c5fa8b87111d16761b983ad073e24642b6891a86e724542ce8373020e15541d5847318aa0fb40d388fa923f19fc315459d8b3a24561c7839507223154447459d82620dcc1d8810b020e156c2aa85590b3a11cc23783ed18aa069c03185a90b5619fc33685e70c5616d4632883b16862eec5c28b95093a304c04b8829843601c22cec3ab06e7042c2aa859d07520dcc47e88a302662d0c47b8c55034e018c2d385a90cfa19fc2c8862b06de)))) (q (q (ReplayFast.packedGroup 6 0x8be391826e820f2f1409880050ab615542ac82d90106041c45887fd17fe08bc237849d05b6174c3338510845f22c41d08bd4820f020c16c8131020e0e645c6410781060b6409880050ab615542ac881b045e11bc23983ed093a0b6c2e8866d0b6a30dc04f810685b711d4044802902ba03bc1df8050845f2e2445641a7888e2f142aa81a700de11cc1f6822f10d2220c391881f00f209be5c28bbb106d08be041822f02362082117c11b10660e645c28be1103907be02f810b045e17bc137808900520b6c0988083178a0e6403185a70cfa17340f782d906020d8402880ef02ba11d457b430189d6246216dc1ef125108be117826f83de2202117c1ef023620c20ffcbc50262155444e886d05b607bc46a81ff075611cc1f6822f177620fc62e809f1742035a117c17903e222220ffc555104a01dc0d3806f08e60fb45c28bbb107d069e2ae8557175d058e2ac855d00be0bdc085822f04de058c0d381ff01120eac03841ff80be07fa0d3c0050aae1ffc2ce87f682c7017c08585590aba0bdc0b184fb178a069c1b988ae84df144c283855718a2235c3a4856d185a178c46a410b80be15742ab810b044e07ac0bf820304de022c003810b044e3022137c10b00be2f140988301119a21d416c808304de2e32180c05f0216089c604855d044e155c0f5817f04062f14098800504de0c041d7807101120c0c40143018ab2157417b8bc502620c041818089000d0c0e00287f717e60b645c64301800a156c2aa85590aae200c43688d5011210a403883a30932233c23d8771055e1d52085c3030215058e2ac855d00be0bdc27d81628217238402f83010afa16e42aa8afd021516c62ae855905e516be08685c30cce17ac0ed459d851631aa2bec05f060213ec2ac855d05ee15f414585130a0e155c3a48bbb10a515f62ac855d05ee155c459886b05b21d2428985070bc630c2288c5ad00c513ee2ac855d00be0bdc2ab81ff09f60a2c27f85b9085231ac44044ff83de235227dc0530762215c2dc41ff8aba07fa180c8a100be2f14098830109f60a2c0be88c703b617b432c85af11ca0e445fc44fb978a22cc45d808707222eb2180cbc502620c04145817d03de24641c888d5010e1622180c8bf03df10a42dc41a78262058c145817d09f6069c46788791232020c62f41a78722018c043808510d9058e2ac855b09321554459886b117e22ec16c842908f61dc202fcb8f11b623842f0805f00d6143c28385570b6205040b181ef03d600640d38611000a15f43fb41a782c6156c0f7838882c7017c2d881410a26141c0b182870bc2069c2ae855b09fe143c28883010b3a16dc01481cd038e12ec57d8aff04ce005c1f580c88b6f144c28382870aba15642ab85b7051630b417a87488b6f208c08d886a8b3b0c042878507039a12ec2db828b0eca22c4427826d0b3916de461889b0b82129c46045b18a26141c0b182870bc2017c035850f0aae16c40f781eb003216dc2f78611839a12ec57d45b1909a0a2c2d8859c8bdf001440d856d102515f608d87f082c7017c0a5813d0aba15642be82f502c50dce214856d06e51786181805e8b83050409288bb10d6226c41e8391010a09b43404301800a1ffc145830080bf017c10d81ef0b5616de2ad83888b57026c45c448f8136123a135cbd900a9017e02f8b8f026204bc3ec8bbb1089017e1358b8f00be236c2898507050e16ac450826d108516c62d8884b0ada23ca2d8c4290e6209b445745ab851616762ab871c860300142ab87fd18e61fca02fc301171e09ac02f80050aaa1ffc45b889b107a230c04f826d10a20eac23983ed01ae16dc33385e1038e221c266c17903450c065c7822104d60c041d68c29044213340498070899b144c2838287000a15542ab87fd0fe620243fa869e8603088400287ff0126001a135c8b5171e1334180809304d50dce494855b0ab20dca26fc23b00e10dce24c83731235133645a855b0ab20c0426683ab073e124c58844cd845622d45dd839f099a23dc4468910899b15642ad8499071e017c26688fd110224640428742899b1554214859d06e61ccc43943738aaa155c145856d0eaa11ec4414301800a15542ab880905161d645dd87f484570eb462a405f80be084410788a280bf017c45b416386de2384085c42911d9041e13680d6800b00145c7405f842a226a002c107000a01cc03f808100be042c4678be7045a3042085c05f000a01f4414405f800a020403f807d00be08ac083810b000a01fc03a808102c601cc13cc39f04d708e4038422b98da23241b988d682c715542ab88cf11f22264416405f800a01fc085855d0ab2017c1d18c55119216ac083805f074600140398071045615f202fc005010201fc0398107119e0884003c3ad00e100161358be7000e00141c784de800f042c2aa855704f2226400280070aaa3202003c005000e08ac1c784da800f133413c800500be01841c78007020e00ec2aa85c102c6228c47e847318f22bf41fb83ed108a204404f885d0b6216dc33e86670b22178401e8bd10042129418045e397760a1a2e0c10b04d616e62ae85590afa16ae179836e8afb144c283827e899b09e4002838f000e042c08385550a26141c2ab88f917d20a2c4548b4312160e5c6308be304da0a1c38b436f8c2215f213cc00504d6042c083855d0aaa144c283855904f2) (q (ReplayFast.packedGroup 6 0xb2e0be8bb30bca068c0ed826905120b2a2ffc01d0bfd0036505800700fe293c0be8063027e022c00680ef0c21174e600804085fb0eb4236400d827e01fc0be8207001a07e430781dd05ae17a46008045010f022c00288df154a18841a88aa2801b28e403f82070c05001e5278063001a001c50585d302fa081c043858103ba12942f48bdb180a068c13482f1126604bc629838f09a225c40d5c22d09b9021e0778091010e00b402881cb03560d8455141ab89e62aa2043c17d040e263c0d58a38800f282c0068a4f0c3e2564043808b00c600a417e81cb01de014409f858106c2001a17ec08b01de00a4028808705f9001e56784a7000e2b4230fc00d00c6293c09f808b01de187a2e9c079131d00360068a0b0ba62562310c48902e517861cf833e8ba7018c09f808700e62cc4080816f077e2a8a1b4caa9094e178455542fd83a20da4551400d949e018c2e98a0b02fa081c310892d0b02077425285e918b62efc60281a304d20bc4499812f013e034c61583ed071e0cfc17e8305001a00944b541ab83560772310c13f0202024430fc17d0c2318440b64007845a001a2e9ca4f00c6174c5054615814e2dea2e9c17d027e022c2e982d702da04044ac461185ae174a24cc595173e1262307c207046e174c2f98003180200f2306c3050649180e0bd801f0bff077442a803c8be302640b745ef8046077e0bd81df03b917b62d882de86170c2c184851a8bcf04cc22b45e3807a2e6c24c45e1845a0b4a2efc13f02d917662fd85f688ff168c23f42f985f203a22ebc1db17b6183a17cc53d04fd0a161348bce80c7293c0318269050a293c031826914ce05f41048bce850b29f44f28a6304220be213ec27d0a1a0a12181c1390605174e1038bc08ba32ca41fc45cf861a2cb22e6c081112d172e094885c8b9304a46424581841e16022e1c5551649078628e81e08b8319d430145b98cda19122dbc66d0bad115e33e84568b6b19f431445b18c42187a2d6c6210c1916a631085fe8b4f18842e545a38cc619822cec6630ca1161e331863c8b0b198c2e445838cd2189a2bec6150cb5154e30a86488aa3185431a454f8cb217622a6c6670cad152e333864689ff199c2e944fb8cfe188a006c5870019134e2c2800c85770a2c09882110575126604f8bb888ab14d42a744518a3a154a21cc51d1625099601a8264886f147458a4435812a2bda14dc55705350fae2aa84368747155421c43738aaa10d21b7c51f07d5099e290826686cb14742a643018a3a154214cc5570531060e290818285ef0c345934063951a29dc0318a66824711f41a88c6880c7018c0918a4e80c7018c178c0fb027a2e8a0ffc2a903f5078629a854a83bf07fc2f441938046064a091c9eb02fa082c14581e10bce19fc2f8820b1416020c180406380c6048c54641ab8bd219b42eb81aa8247048c4f28a4914c626e4098828b013e08540be826d03c216bc2f485e70cda19fc2da860f01a2035c63f80ef05ae054c2298a07150602440a0816c8357008c0ca4123949e299c1058123134609b45fb412382fa082c14581e10bd219b42ef820b046a2e42068c13104da0342086c48b1631018e54681ab05e22924522894913ba26cc105828b00fe04c404f82f7021a109c0318a0101e20b640918a5f03be17a42f3866d0cfe16d42e7885d18ae05720efc20b03bd048e04f836503bd018e105805302a2077c2f4866d0b6a018c1b980d3079a10ac32586850b8a048a031c5e70cfe16a42f4866d0b6a018a1b2c5e90bce19b433f85b50b520dbc06942f78516082c17b430388a611545fd42f1846a0bc2180c2d9046d0bc610a82f117ee2782178c21505f204c410a830114c506ae1b281ab05e22924522894913ba261c105828b00fe077c2f686590b462212031c07f0416018c228837301a50bc613682f1134506ae1b2830306ca04c40d58a49148a25244d9820b0516077c2f4866d0b6a03441b9c0f514b906ae098821506e6253c53189b913120a2c0be809f00ea00740f085e90bce19b433f85830b6a177c2d4800d01ae06ac03182fd07da12941c7833e86e7085417c821502620c0618089b486df1144031436594b629f45368965132a08240be807f05b7007416d81dc860727744f0821517ed0c064a5807f173a03d453842f985162e445ee81de85ef077c62185c285e3085413689b9126626d44bc807f051605f400e81e105b717b432c85a300a909be17c856305e108d6527822f84da26f20ffc66d0bae06520b1c557188d041e6338107188a15740ff8163034d07fe08381c1034d07be09e8070834f00144034163837a07ea083c107171d042e0178364820f236c085805f0aaa041c0b18afd11e62fb4463416391c2058c083810b034e15b447641a7800a144c283881b125210a41b78b21050d058e02f85b0820f042c02f855d0a26141c2ac82f7020e058c466887505b22234488814b04dd058e08385590aba017c17b85130a0e058c0a58287185a30ca0b1c05f03de13fa083c55900be042c5e28131000a156c2aa8107101e2334489887505b2020c446891102c6069c237849d05b6174c33385ad09a6018a0d3c38f1719058e43a811b1055041e2ac855d00be0bdc0858bc50aaa058c0ff81ef034e041c434888306020c0c23983ed046a08ba181c3a109d621e2180c5130a0e2eec137c2871865) (ReplayFast.packedGroup 6 0x10fc1d1417586f60c1c0ba42198596253410c8952859708341058968850b11941eb8372846b050c0548112845f10c405841f58936158424a4125815e09340894063886e11440b9405f814604ec089405d860a0fdc031403d80f6009402a400794ce00f4003812500ba01f4040807514162a8c00280ef131e0a1401881f703ea05c4322851f0911017602e8959007a03bc09280730595017602e83690249017602f805d1275017e003803d149e03bc02f8958824b0494117823500790ad600f804085170284177423589a2282a116c017014a029c19f817d896212d428d412593d6001c04b8a4f007a03bc11685df000e00f4527822d05da049409e8141151a083c0be828b046a2a9c15a89bc85db025c176422d841e05f4173822c8607128c28d42ed81de05b2116c22d15190a16176803103ea1914222851f05090ad604f82b4857701ac0b6422f845e0aec4ac42ef87ee03a215dc03d000e0aec0778093059700ac5cb42bb93d6001c01e80ef057616044c742bb812600ac02881c703ee1914222831f070d08be527820f02fa00f40778007012e017449d822f02da083c0be8125027e04f40a08965126625bc145809f04da0ad618185ae845f0b9c4b2822d8516175c15d405d949e083c01e80ef000e071c116886110be276402e85ef12f908b6003803d01de293c02fc1c7012e017c11782b5041e26542f78a3a80bf00ac0e38097045a07dc02f86450a3e017215ac2e70bbd0776188830f0a35021e108828b0b110176049802b00a2071c0fb823d0c8a05c4244831f00b7110c1c3403d94ce00f402d8075131e00f402d807d00ba293c00381dd1416087c173813f059607dc0fa8a390b22007c043804283bb00f402d807d149e0174505817d03ba17a4602859504d20bc411a8a8c850b0bbc176856a81a30e7c19c405b93d600f4527800700b603420efc3cf06dd016e4ac817d00ba016c0a480a101fa0a14073405b80ba077c02d8a0b010a2a8c247817d137a2a9c04f82b5177e198406943699416021455142b58bd207720efc13f05ce05f40ee85e9180a07342ca8bd104d20da2068ca4f000e15fc068898f000e293c01e895900ba01cc01881f5056a028407e80c303be0c7c028457f8cae256215ac17d03ba17a45468651137900f601e8a6683df176c0d141938496099a01eca4f000e064c0f789eb0afe049c092821f041e05f415a85ff1302007401e8591176617942ca81db04d20a2416a460f87560cfa2ffc2b50afe049410f820f05ce17fa15ac57f056a049c092821f041e302c2c882cb05ce282a301c35b067115fe2bf86028bff0b2c2c8860e8aff083c2ff859102fa15fa309c14900e117fe60582b583ea28e20f7c193149e001c0f789f10bfe184c32d82b50b21196e643897c8c27064c0f78007149e17fc301c20f02fa196c0ee42b5841e05f45d985e50b2a0ad40ed45ff841e07d430189d88bd7052c07341ef8326293c107817d000e17ac09881ef0bfe26520f7c13103dd17ae0038a4f032617ac107817d0c26196c0ed828b132a007401e85911766165413482f10236285232dc20f0bd22f6c6008c0518a600f40228bd1071e008400e8341094a11b44cb4613800e293c0c9861303df083c0f746018c020b72309c20f02fa0a2c0ed85e917b607d46008c0518a6302c01e804517a20e3c0108341094a11b451e45eb841e05f430989c70516076c2f48c01181600f44d6801d0bd5184e107865b173a09b454645eb83ea25e20f7c1f50c0628ea0c9ca4f000e064c4f581ef012625620f7c1ef12b1160608d8a0a845b04fc173810102d907be2f585810bd605240f781270266288c116848f144e287c27381cd144907be0a4821f041e05f40f745818c26087c107817d03de01b40a681dd0b0217a45ed84a5177e314c33189cd07362c144e74663813e034c553866187de2a92309c127025e26a22f5c5eb05ce2c822f5c13f043e26f4107817d025e07be038838f1755064e00381930126023404b893b1286046c496419393d6293c00381ef0bd60346107817d0236250c50a802b0516076c2f48bbf0b6e03444d480a101fa071c06089fd04ba064a2f5c20f02fa195c4b2828b03b617a42f58bbf0c26034415d8933027a196607d816c8caf2a34117c20f02fa0a2c0ed85e90bd63014309822f05762c82117c2350b2907be0038a4f0cb207bc4c78657041e05f40ee8bdb18a62a341c7807102fa083c0ee85e9180a07d4117838303bf083c51c8a97004e077a117c22f02962a9c1c98aa2845f08bc2ca41ef8cb2293c107817d0cc22594145813103b617a45ed8bbf18a603441c781ef126519865278007041e05f40ee85e9177e08f45908a8d01a226f232dc131025e271a32cc239000d195e0988127142919465df80d08c9701d464342bb85ae0aec13482f1046919261ca84568c8f11142b542c1858201c2247c21f029a123a322c0c301960294133463d879e2dea003c00714ed18d605080ec800f001c533462b875e06aa116c22d163d18a61d583f70679001e00389ea8c4f011441a83b689a303dc552406387560cda003c007149e018c093808302fa08240ee858117b61294629838f09a206ac5554623873e0cda30fc06700ca0b42308c1f90ad50b6e126825b01810036182833e800f00340038a4f00fe05f410382db131d183e01e801d131d))) (q (ReplayFast.packedGroup 6 0x1af6225844f0d79185e30b86698cd209822dec5f90b79242e1dc890a943713240f04a1583ba0cfa237c3f9075611ba4f8c9f10f0e101c35349fd93fa1e4c20086aa94172bbc2a34a07883a1e3a500c3d90a3527f61fe84170d7d27c6201841d0d6514ae227852a8ca32ce4328829a930f0f5c4c349eb883223ea4f2cb470a8d21b6070886c93bb27744e649e18822105420c86aa93bb104c20b87a293b309142948270939f0bc458049cd8d9e1ac420786ba938f0e9c23849bd95aa28bc23d8ada9373096414c49b5878e0e1a4d9c259053526b620f840508361aa24d4c9a9081a10843c949a98d56102435f49a393462b1c23e8a1a934711e423b8a16932f2864562847b1591096612c825b00350dee1bd838a932b0e2c04783c6931f148c401447f889e101423f885c93130af4458498789760eb419b4887889e10144434821898a20824c0c4c508710c2e2ab801b04b20c2a2ffc43d0bfd25f62278b7892f3130c3d3497182b212024b4c55712d1246e225891a92df14ec250851a92d7114c22587cc92d3094c41b496588a61f224accc3d0a8d254e29c851a90572d1c415493b836e24ea4a7c1590b1525362088736929714ec1414949848a097a4a1c29f04a60af414d493b8a7622c2499c41111f50e761ce849291f71fdc47d458b8566162a498cb6707c910be2ab842e925b0e741e34929981a0984122871a924b054c36548e1854e23821bdc37b073a0e3248ec06d05a513d627a85729237113c3e149198146030248ac05f092d244e1da848292230514168490f802e004c063490b878201c2484cc4f0a8d240e29782b30ae123fe6068b6d1875235646a868891fb050c054811491f7151c45ec6710bf218e445e48f981320f1a42fc4ef05b9162e2c58b5a8a5714ac42f48f785920a020f6c1d703da0752461c413118523d600d825b11e70f6c28d47338e6625722bfc3c90afd18d631a810291db120c5a285488d071a0c2a348e5855e1d8a470c23d040515fe293857e91bf103c1fd879691b709145b78ae691af13842b848d58ce630ea469c13b00e1233e20784110f51098e5a68262919b056408f48c988061ec2463c0a30191230e20783fb0d51230620286b2917f04ec0b9487f847e080a43dc87b08ee11f443f48bd96ce0f8a43dc87b08f624722e9c0810ba5021e098808682470204091422d875a08b2011c02300a920de28f883691770844625483d872220f245cc14710e50dde09e8376916f0acc5af488580ea22122e1c0050b8522b612688ac916b15d43ec422f828e08ba459c3af044e01c2458c25304fd22be2648436915b0a8414c48a98a320a0a453c24d05420a6a451c14d08dd227601a80c88ebf12fc3af489b897e1f9a44cc53d0a760cea260c4c109861fa23d2c7a9097e1e9244bc3f315e1224e5cf80d4911f00ac05080fd018522360a380ca911301ec1ca826a8617146c18584a10035221e2918aed0add220e1828622907b0bfc1ba42d585aa0b4c14f8b388cb312ac41e44d9827a022c32c4317804e0d1418b44d789ae01bc26c48818802101c20687b890f300bc1b3805090eb05bc419816c8b1f163c2b74873886604523acc12901062e2a0edc1db18b61d62438c2e10906168c30e486d8a7a0a1a435c4590afa16ea434cc4d00a9219e1078bd08bc700742f148638d0630ea430c52917e22d6a3ffc7ff1819217e267856e90bb148c2b74857855e2dc23aac12f0ea9215618b84fb0b25207e29b881e90a71324180485192ba03cc498468b8ae611fe23f868a909f0acc5af82dd109b16c4346484b8bf20982424c53d03b9211e28a8519031d2116151829a908705e410b81a48ba70edc2e98630907f00a40448050907b0eb419c40d7825e027c06b437781f603a2142c43f06ee0a1241dc3c5092520e604c8496906f0f3c29e851a906715e459b45e18bc20daa418c53d07f11fde27a84f70fed20b609f869e9057148c2a14829803602d40b6482585660b7a411c4cf15292086299881f8aee0d9240ec075003a09aa40dc19d03f9204e0b482fa90230efc24e480f809e040a404caeb0ae1201e18f83c6900709843ffc5a90cf6151a3fec3cb07c514c62988b588fef0f8c13085a90c7d1fd65a786888b1314842c447f387ae0e8a3f8c01d007e313444245d98a52092413085d904e51f6629a8b548cc70a9c33147c58ad20bea3b2c53516ad06362af85590317062c0c6851a8eb3081c6154603860a180a3aac09f17151d2604b8743828201c2399ca9b068e2ab2398c3ad06791a0e341866e8e470da4573471d987210b238bc4250aa6166a38ac13f0d011a7e11280708d0b0a4c1664681843e0b4a08cc0af023119fe24f853b0a3519f6034806709b519d60a180a901d919b61d5833c8bbf0e942ef466b8a6e2d52334cb4b0c35199e2d1868a8cc708f417d4661833a099a32ec44106dd196e1eb83ea8197028c08940c58196003c062465787a22dea328c22505a517fe1e8836e8bdf0ebc26e45df861a0ce22edc44b0901175e29e82808b5f113c20284808b1b091415982728b130a942b545818a7a0384140457f87fe1632268c53d01c20fe225ac04f06d5126e11282d0892b197432f86390ce60f8c27a854688cb13b4241443187a20dca217c2a30ad50da661f82de8523091c1484307847a0bca177c3cb085d0bb604580708597) (q (ReplayFast.packedGroup 6 0x104e44087cd1102104c3d946bb91821b3c35d83fb0d8923064608a250d69230620888c09283142c28c828090a321444a04b138a422c4a60fc557183e0b4261bc14d08e130d609d86968a13145c284827e8d370e4c09c84568d2f028c08a45998d2e0acc15b869a808300841a380408a9f153c2cc4c338956132a4eec30513b9304604d8c10834709b40d14c31887e0faa617c4b30972146a616c59b0aa21732615c35f0c4530a61c883b6982308846084c2780fa03dc01f4c2388ae308260dc5bb183315441db4c15831607aa609c08110c903b60a480ec86e30bfc1b840ad815602b2316c4570c59303e1088bd69677077457c49e1803e0106040804083532cec0d449dd86b619623dcc7b913ba2784210841b0d69302620c841f0f6923964728782980f30bc4d3c2b3055e1c6a4a0ca0d128203d44d347258e4a0adc3a245d7940e175a5ffc0e510612ff607880d4804f2cbc0134bfb827a03a25edc5b317b622ea3f8c0750fe12fe601880c897ef00dc064403380662f3a453c10f114d0a7614e814505312fd60b081f48d33058424b46978d2e1a6238cc2af05661c625f9c0af02252fc604a8b1492a70f3c4a943e3836e075a1e4c3c907fe0f8a412c825116d14ce29988528cd3091c3344bef8a6e0c02183c2a7060d2e3e00b83dd05970b2c5c7837283cf0a8c5f781e713712fbe00d811113652fb6157871d14c52fa62b2855f09392f96626888496472c8c1c34be3827e175a4a4c52917e225225f0c4fd0a06119c07283f8907715942af883b00e12f7e1fb83ab08e1245e0bc887b8412069243bc87b10ee11e423e89169633020458c4bdd8aca157c5ecc16117ab118c24b43698a520da2467c7bf119e1f925e9c41517a51e2e3cf88cf0f152f4e20d87b497a300bc3064bcf8a3e18325e6c4fd0a06050409e83f89077118441d4b85897e2e125e5c4bf0f752f2629d8286978b295c4e1826d15252f0646a801a977b0b2c5ddc88d06e52ee603f8c0a95ef02440b748f391e6006a1d7c3af15ed2a360a38a8c8a2301fc103851087e314b41f88572976b0f3c2684bb188822ebe01b836e975b028c05383ea93eb049c096812b13e9230e28588c290ab008417f8855175301d40204ba7844e07aa5d0c39f067920964268824907320e42494b9d854a0bea5cdc01f007d17d627f85f490a3214407b80f1137d027e04f80d2973323540604b97840e08da5cac35911052e4e00e803e851f09241474b9189c2163a5c7c14702252e260a88a7d8af2198a4d1c53710a5265e4d18996815302a453e4b8780562cf2063c02b018d2e163f087bb08221fa25bfc3a5061a0cfa22ec14901d50e7622e839d06e52df6070810296f314d4180484f89de213a5b7c0b300352db628c850d07f12a8e2908aa296cf0a940c94b5d8aea0d923fac42913b5134e29787f516bd009e17f802709a52d6609f8ba68447088c03842eb85d60b942b54b4f94a609b45484b4d8a4e1ffa2f1c0750bc52d1e5ae8c0c968b22dc59cc84d14c52cde33c85a309e2120a596c247051d2ca620f8802964f11141b7495988222562592c5170a120a0a58fc43d06e5008e03c8022953b10ec54e437781420dda310c08f0c412c661a38021007d2c5601580508cc30aa43304b13855215aa588c04b00e12bee5b98b4d18190da61b4854495ef08843a446698cd2298a578c5df01a20e1a577c0e315db299c1fc4ae781c60a0a479ca0711e5036606c828295b7038426885190bad2b565d4810695a3145c2848280959f0a0c14081b305a12ab622384968d2f0abc34b4aab829a0b42554c0df020525ae01b80c68f8f25ac3e387da954f094c5174a018a7a2802551c24b0cfd2a7622d865a952f116c24b4a8f89ee15ca545ca8b153a15b45504a8d829a0a6a541c2af051d261e285898694fb050c0744a7798ea041a536c28304fe052407443c380ca0f0a4e3c9c70745299e1d583388b1b14bc2c64a63855e0b7a52fc379070d0be617c827c94bb2a4455a856d15711d6604f875894b714ec503851a8e97296c3a549ad860a283a4d4c9ad1351292614180ad815a146a479c53d11e5283e12782510035281e12a8a069417052c0814a0784ae006a4eec9dd0d4e107c3c449dd8832104435549c18a46282a2c7c5230b1d172652a895f14f627042e48a0e8e971d2c15b872a939b2a3c23e8a088f8f113c3e347b993ba273450387b893e314f41ed82570a35240e070827c9187146413f46c7920629242b846bf952229e416c8a0c8d7b1af436384530d7d1d0646189f08e431d0415b872094b70acc524c2af0e3d1dd63ba844b0ef9235605280a70a35217612b827e8f630504238478f827e0b42160c8d510b90afe15f82c08d73038440746af8d5e1ae2200c78f1492105c20087988d67105421086b28d871b0c20a83ff0f2d1b0e3c684090f611abe52d86c307fa1aba52dc41708021e5a35cc7b10d72102c3c6478f8f661aec205878e94931ac41fe86c4948b019c03282d2947b0c1419d45898af2162251dc447116d28e60cd82668e3b21342b8456f923e18ba239c52d08a60f3438e856e878701a423943bb87860eec03846f18d9610343e44641880a107c36043f18c820fc2341c63d0de1068629186828337066c0d0801a945f14f45ba4a2796a22d820edc20703b5289620c83ff0d7d288e288854d08b1) (ReplayFast.packedGroup 6 0x29c451f89cb02f62f6c04f407f87da03fc552820b0262257403f8ab508520e5c511417595922b0c537813308520e5c22c86550a9a2efc288809f12ce2c844e4402980522a4203cc429072e1162014c0d70ac615a4013849701de0fb44c8807915b600a40ba82f1137d05d61058755072e2ad2093c1990217067c00d402983c62d0c55240278216264406b817509162834230846308ea0aa415182a706fe07cc0fc81f70706023c10c802900e22fe4102812701de0fb400b809d01b602940be82cd0d7e009c041c083046e17d40ae42198206036c5fc402794ca28dc5408a7f137605ec013809e82fb14f45db85d682eb035c15185630f5a22344f6898d070626442b187ad0217122c08d8a0c81af078c1f682a905460a9c2b485670aba158c4f48987131a03043d98015013a028405280a301ae26940ba810b070624bc49f897f0b66275a0bac987079e124c24e89f708c6118415d882905da0b443a4809112fe27cc4f3893f041604d400e863d111227ec0be833881af27a4154898701820294050898d03c615a42ae8563103a24bc249846101ae180c254895281af0a9c15481e313d2207415d85630ad2261c06080a1125e124c230846305da0a8c16880150f6620a40488749014a0f3c23a80d7128a05d413540d780e60fb433e80d71336267c279898a81af035c0308219129e22142d28551076e0d4c26a8adc929f2b141058a8484d72a0456984eb1599035e4a7826b0722035a4a7c131025e272206bc9d112e62b5c097839901ad25162b3855d02fa1372135c0d712e62544279897681af00745eb826b177e27445628a8501ae0acc5c6492f95fa245240ec98701820294050809d131a0f3c1f685690ace15742b18497093a118c1be810b07062bfc0be83bb040a24bc4d58a21128a260c097894f103924be08d812712f626644d0892f18720e6403e8b8a93d30aa4062498d879e19722d9c5cb0b66167c442494f8ace15741cc8a3102fa2bfa135c39104d524561e78b010cb921b60a88aac8df32d2c37c47f3831221b23c3ca8f15051be660686f88cb7056453144998a2e2b3a0f1c2a903c6126422d85630fb22e9a30bc247131d126624c83d7054615a432d82351061173e3c38b6489330aa415182a70ad2158c3c0870d0e721d84334894f02a22a5c3f141e387ae15a415185630c7a078c0f087f3098a177a233c76118921e020f1c55d0ace15a415182a90c7a0de40f185cf07ae2e5c3f988830bbd0a1602c80c083c70a8c1eb8569177a078c142856905460de431e83d705520a9c2b1836f122a0ba45d88323070205c400a80a10146119c3bd861710a2014403381eb03fa06f40e584988c2f0b340b88599141227a408d898c89330b340b8849912f2185a24ccab713862f144f78a6b14ae2844079849883c70a142b482a306f218f41eb8b9706de2ec40cc838108ce1dec0fe818503c62c4658881ce8b9f173c60a4c3d838621f40fe45cf87ae0ba43f980a50b9d30562b482a305520de42ae85670c7a0a1460a8b9707ae0ba43f985df014206dc1bc8b970a7a0a0c12b80c1006a00ac0ea4c1587ae220c19c4bfd8a462ca2492c2150422290a3bdc239047e01c2352c6a5124a1dea5d8c3d70cb608d42e84b47968e215a5d4c2af03412e9e38687e30fd624cc3de4915953a116c48a48e5855e2cb230bc7630f061f9436a88e50e1e091c30b4b9f8dd61d443ad89330ec5219e28685050a26146460a428d851e0a3404f8b9f10cd03b605580ec8317145c28685130a32062c43e8ba709752d7e15b8b5e972f02d405d801a8f5b11043d6415b82b630f20d1c21503452e3e0948bfc92a7147c4a9437986f22e3a5c9c079172d0e7621d839c87bb14541ee49e186a62782283c4430a0d2e1e07e8b8696b301d45c94a5f803a2ea2524c21f16b110c621e8430930f0f3c5d8496f84ae29221eec3dd130d048e07b81228d4f10fc52f44018d4e1002408c4431021220e12a896e8f231e44227879a87130bdc4418388963f0f3c58f811496c700d45b14c5b843a1d22174c0c1018a00dc2ff409f825e027a171c2e305d215aa454c50b115131162bb8c4480c7018c31a46a582aa05643524c3d94c630fc61e487182b221c2345c44f0d1520ae29a885289c7138c4154c57898e0daa62ac00d06d5314e264845098a314b41578c49109a15ca627c4cf059d27f60db827c939f110c21747ed8882124a3d6cbb5079e1e262de865c8f0f30fc531474182120abc5bb46b3899e1fb2354c5dd0b3e008a073c2f901cd1a9e35384090d651a9e353840d08321e1a353c6a707fe1aa235ac74113fa1e2435a840b0f5927364e68a908b7b124c4e78496819f033c2de40f193fe26c40788946989b073c625c22903753116152826784ce14345aa4c4384a6160261ec41f16c930e607880f3125d2d263d984a3169200440604b7796e21a1c303864d16ed0dc61cc83709777077419b42bb80ce0aea5bac01906492a9e0d78a2e94b706cc16189028fe72eec3f945bd81f216f45ad47a583ba0cea29cc539036e2dd448180e1154e146428985050a2e0fe430f83ab029a0ccc0388a5b043e011c01a81ce898313043d24bd9809e289626381d88a0f13f4283883291ef037412988f69183158c2b48bd891030aa40ce81928f67005c00980c0882722042098419083e1eb23a1c3a70e85))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc3ed413182620484109817482630a8c10c80290ec504860ba8029004e078c15182a70ad2158c09887450ee21df408484550ed230341e585f70bfa2d442c2858705de04841f2836d00a60c4c1c5413183c60a9c3b982a700521e0c099856308aa04c2099c2a702ea0a8c2b18157081e056c099810915f6303423c8a270bed056e014802703c60aa41538b0d02121dd45b086f90c9d055e0ba8029054e055c10c81091619055e2b187d907962c340ad87fd165a0a4431b863f04222d442d385a9085a047c6128449089a055c0bd8baa82eb086415480290e1d056e304860b0c7616142ce87fd023e11e45b04079879e0dbc0ad8bb4805301e401488ff098601e4014817d02ea084e60685f90c32196a0bec17500f20a9c49987670c7a1daa0bac0790052009c0f182a70eee1f5c07fc109181a17dc30288e480530a8c013875b054603fc014415b860a299a07fc2a7054603fc3a34105972e0c141b740ff80f2056407f810505c2242430c84f7109504162778159166e152207fc2a3083618f43a64079804e078c15482a3054e15a42b3855d00f203fc37486e10dce041437283cf06de056c20d863d0dc5056e0ac815b05be1c8c30e86d70b4605d45da415b8556056c15986d682eb111c4b8410582b2104424a85da81ff009c154870903c60aa438282a9054e042407f81590896041437984110ffa2d4c5b04105854e0aa403c80ff089605642b485670aba0f3c1b781050556056c15b86d882b702ec1e7853d02fa0c1428b87f3172d03fe5b985c70b4e161431d86650c3a03fc32d86f30896120420d868280f3009c0f182a9054e0a8c03c868f0d261a543488109119a161430e865a80f30aa4153802703c60a8c0ad86e90dc21b9c0a9841f00f2197c2ed40798546009c154815b0dd2107c15386e10ce6151c03c8525065e1bb20adc02703c60aa4153815b0dee1c0c0a98b730b0a1874531415b83c60aa4153817502b61bd20bac155083e2dcc2e385a70ce61994232854881ff10443fe407985460aa401386e90dc605641da84c311d900a6013853f05522e7a013c02902ea01e415682490ac615a4151802701fe22d40f183ed0552088c11482610bee17e457585fb0c0a1864571828f0a5e19a436388b70b1a31241cd821301e61d62114c7070212307430585ad0b0a1a34114886d116d088e014817500f20ab412481e30ac615a401388b507da0aa4294826b05760a34111815114c62fb430d85c104e20cbc253870a844714a4156824907da125c22388570446134c07984bf04e50aee29482ad06d215140a8866f092e2bac2238856851b0fb40138175005201e413582a909861bf2139c2490d0e1a2430385c104e20a34139426b8a520ab412485d904c22fac2fb85f90bf6181430c89d905be03cc25f828c80f300a415185630ad203fc45a817505520aec03c83cf131a16f422382b316e21a1c2fc89290dd501e60ba80290ac615a415182a9004e22d415380ff05760b3460380c500f2111c249849702a204041b4895506aa09aa03cc2a90ac615a41518175116a0a9c07f80290576301c43184e100f10aee377858b16b605442fb849715d628ea135c3bf0e9d01e642782c0805305d415480ff0546078c45a82bb0e3e158c2b4852300f2125c0a884990052235c1354029854603fc01444998d1a269c2f6407982ea0aa407f82a303c622d415d871f088e01e44318b7108c31a342d8885e85770abc230844709322d1c39a81090576239224cc6db020a1b7a230c5630ad2125c0a886690e190aee30585ad0b3a1a3427a842c84f3220c00d426b85be30fc61d4223855e19a4111422996e61c1a111c2230e0e2ce45b84223855e04245b985c515d618143c342198ac61f620fec0c5130e03020fcc0170026032207fc5690ac603fc23180e5092e2db45f140ff81fe14f415482a3054e07e44c387b30182281c0508ace83f327a407fc2a905460a9c2ae88c101c208640fc81fd04ae2db4111846101fd088e5be802b019108662b4856302ce127404a8b7c83fb1604517822905a107e6070853d130e263424c817d906e0c145034175854e1e02099ca1b0e7d04c6153876c820b04245bb40d781c2261c4c68305020901fe4a082291151009e06b807f01c2158c2b48027093a059c2498461118203fc4c3898d060a01c4082ca0702f903fe15382a3055203fc52482d1093608a4517825717f222740fe40ff81c20aa42b3855d15a2240c4f8822317f2227462d81fc80ff035c01382a303c60aa415388b50ac623041668569093a05442498447022e01fc07f87110dc2236c58640ff904a1c7c291858f09ca242203fc15100fe2d1403f8ba9055e1cd408489f280ff01fc39586170db101fe15b8a9080f30a8c014c2a7180d009e15181e301ae230408b89ed0ac6035c2b48027092e00a407082f0805300a406b85630ad2009c34c883901de11d40f183ed168609e45438a8100fe26ea014c0d70ac615a40138699092e20e4082847503c60a8c153802901fe01e41cf8b43105a0b44114800681ff03841664079937e0fb4077812f013e16ec2be8079156901fe099826a8053035c2b48563004e125c077847507da0a9c014837f03e607e40ba813100fe03fc15d821914ea09ac4db42bb948226bc135c429072e21ac04f421981de0fb40bd88bb0bd22efc04f89be81ff) (q (ReplayFast.packedGroup 6 0x178c4fc42cb858a037413e41598a7a2bba0a9c15302b21b32164c06900da05ca163c6cb08221ada123c43b0ad508c64b287d683ab0ddc13e41b987a210f45de411f897a047c25d41a1975e006a0cdc32100560daa0b5c2c7059201c205bc0bf016d0416222810507a62e5a08fc4a1093e2e5a088c6130205043e1cf8bba81f30f14177807081b3054c20c83c6801b226c4bc832f001902de05b801a801b12fc06c87cf0a7e130412380f9001a1b44206810f09a61f72087c4bf001a155421d810f0b121c2a087c4bf0f9e1b4420685790a4e1ffc401875f04860af44a1829f021e044405482f505e60be44a0816b073a31c2006c4bd02d2013c08180dd023e0f1425a81f50c1e0c9c006411f858608ec21640f98a4e12fc3bf80f90da210340a983c681f312fc3bf853f0982091c07c87dd08a61d043af857f0f76047c2858b7a823f013c25e88f7023e06cc0d783c508c212d208fc1d7116208c415582dd109a2dc207cc53f098212fc2bf86570f75036629d84c3048e03e406c8795036e0a8c194819b0a461d4c24986c10e020f9460687af0bfa195c2c287c30212047a06cc52701f214ec26182470a7e12f40db82a301b206843a682fd0ffe1bf4125849303720f343ce41b98aaa0f7455141a1854606dc29d8329092606e40d0870503aa1baa0d0c2a303421034364869d03ab04241f841a1854607541558b4d03421d5a0eac1b70a4e14ec13f8243100506e629d81b70652124c293865703720aac0ea86ff079218dc270880883ab075420683ff0d6d075615188fb169a1d420dcc43b0aaa06dc29d89fd04fe142446181b90a0a02b422f83ea81b303e415184c303361d3406c879d07960fc206cc247033614ec0db80d9054612f421d83dd05ee0b2a0cdc53b036e036425e8329096e013c28a850f0a022d8c0ea40f98a76130c07c87950ede06dc291819b0d82054c25487010cd21d4c26a82ab05be138438e40f9898603e43d343f189c211ca1e6c453079a09fc14182ab019a0fc2230c31b172d03e607c819b08c21a843b9840d09a7114c5c8446181f2066c0db85270a76134c20686c908a6136c34e846109ab094c14380a91089134e26982ab09a912a60db853b049609fc26f828283370ca40db853b097a013c06c84a881f306dc29d819b09ea15fc32b86ff0ed61adc0a9840d15d2263c269867904860aac2df8287019a03e227ac19b036e14ec125828309aa137e0a480e883370ca40db853b097a013c0ea84df01b2066c44e40d984ae036226fc5550a3e0f4405a8b628343114c0d04461855611842b944db88a613bc62844b7897a013c1f1823b036e12da26ac1b70a7609fc42e84bd0652281c02484a889a72d9433d85b1138213a416e42a3857a24ea123c881048e0a8c15e893b11350a8e123853f0af6155c1518ba68953049c0ea446583ba28e2123c89b09861e9c3f182470ec20cbc2708464848f130c3d381b70a7612f419484930fc61d84254870d0da6091c5fe44938496124c25cc0a1050512a602784a8896f14ec25d832d09b512a611e83e2893725bc536449989da138423f4495858a01c2249c19b16cd119627684ef08ca21c40ac854117d9119623f876e81670aa412580b288ab028c061444d857e26e2225c13f170205ba224c3cf08821e2208fcb89023d10b60b4826e883f116c0ba441388861272207c7910896114c3c943e588321ffa1efc57910250f5e2218b12879704243ce40cf82aa101c06742a3854608421e3c4ef12110da60338b0685fb1ea4356840d0f29090612084de85df05ac24e42e180b2080216ac24d0cc102ce0598a38824305cc31a40ff824203fa156cbf900362b9414ac31d164d0a3e06086150189045e14a811681d3028407440ad815a03a212dcb4f137d06e611a89890ce906d6112886681b7095c2c0404b8372012c17b8af901b615941c340db809607040d884b705ee0a3c25984b902f9012e0d881b50382012c25984b9096e06e419a82ad00e2036c12d42c190fa07ea12dc17d0aca2f7421a838681b7011c0d8804b036a0cd403884b9096612dc0e082ad036e096c06d814d0e8609bc160817c81b7011c0d8801b07b6036c2e842c1980e236212dc01b07b6036c12d88f50ace2a342e842bb92f21faa15bc55f0aca124a156c81714ed0a46519847d15b10a3e40b8106837306e4147835d005e0c1419c806901fa01420dcc35d005e0c140e281b9051e2b8451e8a670672177c17e806f00da06ec00a818716ea2c7c1e783f905aa14d42608abb152615b455f428f851e0d740178305064a06c45cb428f86ba07040178bcf060a01440348b33067212dc25981b117ce05f2139c027040506e61ae802f03720144017835d035e0c140db801b147a0f6c53384d083730c141ae8899005e2f3c0348a0706720cdc14081b909662c0c139428d87220edc620805484e72804479427188261aea135c49d0282124a130c3e707bd09260d781ce845304d413688930345088e1f7809e843305141498bf28427019403683c68423147c32341e394ce2c6a0bdc17b145611dc4de417d80562f020bdc479137905d61eb83f882b713042658ab682af0b3412c86508267168402a413181360f1a090c3ed13521e8c20386b081ff26a43628799083a1f32014c65d096a0f540604027804e00a40f18219024205d415181310eba) (ReplayFast.packedGroup 6 0x2fea0d4c1a9046d118e1688940882f005412a81af14d9105641a804488271174549440792c20a7c4c942f98af20be21fdc2a70af22bd432e4379809e08f415381fb17b20de21f8c5b518410f960db84a285df1c245ad8736852b0f4c14a41078aaa2d0c56a81070756228c2ac855b0aba155c10f82ef15550ab601882ac851f00c414743bb8a5a1a2a0bdc44702f50c9e20a8326871b2a34238428d80f60a32198c44100f20cc21b3cbaf123105661e78baf02b10cc64c383cf02b31ecc0ac80c0864f1fdc45e854286430d9c0d88bf6853f2f94325408384160b6404141e983d20a7a123c579048d0c66203897c85ab242c1c641e787760b541768412816302c447e83f883cb079c18c81e48607060418142f3878a127216ac3bb1639079645681e7114e079448586a6816f220405b41bd837a0b5402842dd8756315216ac61f04fd0b4e23482dc855f244455583ea85530d9c1b742a58e321c9214ec299053a0b4a133c4170f81016e5a1805a816f0aa405b425b941618d20cecb310339093e496838a849b2adc50880f3138506765f8849c833701bc48e412180ce01a426e40b785aa02da05cc78b17a6233a05bc24d033a02f4330850d01720a94429824f00ae066c15782670602158405b8661059a048417983fa824302dc090810101fa07340e2825b0d7e1ca2090c2f3024201b419e42f3935a177c19889b4855f2604152c0b7078e1faa142c721055e0acc38942478aaa091a127c57504cd09361428661049a0f920ffc093040506ee0a986a2836b07fc00d40b7836a067405b4193865a01c205bc1bb0af202fc2908b410a32144c2868517049e02dc1938049047a0a940c980bf144a0bca17dc1d504dd06ee0ce81ba8583132440f41d1938e0faa0ddc0bf168208f41528b670376012428c818305f619142b0832106dd06ee05f8b4116ce093c11e81d9039e131c0dd417d829a0fe205fc0bf0a2615641608b41038e2cc45ce40bf858202fc152852102fa2d9c125853d037a0a0c071846482fb0b0405f8521033a198411e850d0a2e093c598817d0eca09bc1f881d10666312a1f8cb41058200ac05f83f109950bf600b82fc88bf0cc403842f3854a0bca0ddcc4b08be06ea205c0170649069642181a504122a22054c943057a02a413e418b82b603fe20580fe817f062c05e80be88bf117c137440b9352102a229c441106503d652980f51361112e0408044886f28f41a6442d806e0c9217ac4890be10bce5a0824f05e50aee03b8ba483170a9416082f50d5e062c21b82bb08c6114a17ac3cb03160b041fd82f5089610da1fec6c30faa1f041fe87aa85830b040c5c2d704ba062a17ac2bb156d094612882f48317062c216446383962ada230c0170026030a22fc06700d605ba0cbc54f032d062e29f818b099504c61cf813088a700ac322444d80fa0572179cc4d05e5112e0e58c4485f70bec22582f2869b0d342268353068a255a226c961068e2a7a205c40b083a100c362440b8d9e102c3e6443b82f21aa443d442d8e1a10b43c043fb88761e5c3c683fb0f4110ee21d88df07fa1f2a21dc8c90f6d10b63f58b570a1a19821a6cab112b60d3454c441f8a7a038420f426b84d6305a20cc42108121b0213cc67f04f110365bf8386878f0f1c39c43ff929a1cb21e3c52907fe0b5401483c687ff1c34122852900522faa1eec41109050dee1e78b2686f32b840e7431b86760c3c1b74117828a045a184c46317e90986184826083ff10fc1bc40ed84ee03b20b1c55d0406058c10040bf85aa02fa0c5c18b063606d633082d5033a08f40ff887d036a073c080826e8637062c05c82a903360ccc440852303160b5405c82a9033602f419486c300520c6a02bc05710fd062e16a818a85c3004c02c803706f5062e0ce818b098e0f7411e82e1006200ac61e81ce817f08f405f82e087e30ccc50743e5833a0aa4330824f0c8a01641efc203188e080218dc31b0a850b860ce81ff10fa0b821eec8810052148c1e3c545063719bc33d8aeb0b62119c2728c070ae10b86330819d039e20fc028881b00ce219a0c5c285033a0aa4330818b002619120c5c2a90a42062c1708a0e850b198405f8519052a283a05bc0b70cb9066e50783dc816f0c6c05b40298052003439c40d98c821bc2014c02901b225e431e889b033612f427683c70509066e4bc811f01b300a444d819b0a5212f43de86d301b20f1c3c043dd96de005451c42c1854a0b540ce823d05810f360278250823f11041df831f0cae047a1e3c2a50a42067411e82d50cc2062c0fd42518c6a0524081419b92f21984127825101720ca400d402980521c3208fcb43070d00a61e38979079a12f408f819b063e00a21e6c89b12f20cbc1e683d58f7a0ffc3e843cd91f61ef21e3c979073a18f43f184ed09c20f1a1e5c2a7047a0f7a1e3c47f0fa10a1627787e30f021f442028870823f047c4bc83bf073a0c7c31e84bd050a2dec1e985e0850b013c0a741b18142040a08fc3c712f2047c0a7c31f088a2dec32b83d307aa0a141bd411f87722dec05a83d3024e142c5cb81b1108e053c08f43c792f20efc1cec53f174d08c648d823085830b040e942c798120b1a190c3210636283a14fc29f08990dae1e78295172d0c9e46a80c285fb0f6c0ac42f982d20f7c177c2f5092e123c24e42dd90a21af44ce897513a6))) (q (ReplayFast.packedGroup 6 0xf8409288c6807b015401e8a5081ef03dc04889ff07ee03ce52980f3136103de4a383f701e900061f6805514a200041ca839114b2293c4ee83f714ae26c4091894701ea03da091c05514a2024c09040f794ae0154528806900ce03dc4ff8749024313cc52340f7928e00bc2c88bc70b96027c04e8120805f251c1308c7c8003294c0918023005e251c00080f701ea27fc13b82f0805f008c017830504b2281c5c140018246251c000818a815702dc0644001815627fc1308001165e04d62cb8c7c800302ac4ff812907da008c130805514a201cc5c785cb013e09a400089db0d0a0b5c0bf40ab87da008c130806900ca019c176898516b216445e380ab1362027c10c89da8157008c13b80ab0bd60594522412380d2019c5258123130a081c4ff80910e92291c1058235026a062a11ac947003a09840398864840f292c5298207128e024c52382d9041604ac091898500aa294423e82bb01e6062a103c12b024626141f6802304c201545288073003a294c0bf8c270b222f1c22b89250562046c62c89db13620a5c11a412380aa2944044808d0116251c52389ff05b204ac0918a5282ff11f407b8c03184d008e13e817f128e09843f8802302fe07c64a3806501de0a2c07a417f94a6008c130805514a201cc0328089012226144ff847d02fe293408d89db03761a5c527842707220fc441e418b87ee26c20bfc093148e008c02a8a5100d2227c450830506ba0cdc0c5810a822f1a5c4ed410b89e6295a058c08d03ad008e02a8a5114aa008c23b8a52808300741308c01022d008e13e80230b4230040588a47012e024c0f889468047295413a8041149e0c3413d89470126291c1038a431686008c21f8a35175a05fc085420d8236276a0f8c9ff003a098408b404180aa29441c98261052618c43178c01123e167c0208a47011a025c049898513fe251c00e8117984e294a020c26100aa294444f88a1041608341038a4b14b2290c0208985004628d40bf8117149a00e452f81f1128d045e41e84270852045c4ed41f180d20c141ae801b06722ccc25888d48083290c02a8a510112251c0208a5713c207c451a404194b2015452889dd00822932149c26100aa294403983b684eb09d413ec985011a291c058c05514a213ac2798a590162295a13ac05514a229541c9826104ea27fc0488947003a174a13dc01d00aa29441c982610ba509d652a812d00aa29441c9826100e6308a130c05514a2294c1a88343069e251c5268a57012602664ee8a47011f13ac52c405580aa296404a8947011e294c1a58355149a277452b408f813202544a3808f0fe226120ddc11b13b6028c43941219172276a058c4ab0241026604a8947013227fc04dc0f714a501565298095011e261404c89ff013629344a3801d0696309c2c9859f012a251c0478985003a01cc02a409b972a0d6403483051666026c523820d012a251c0478985003a02644ff8a5301ee02c402e89b103760e641be8a4e837704a40398bc2816302644ff8a5307da026c523820d011e2614039806514aa11e41cd812d1446046c21380b113b503c65d180f082a7054c0dd423786a2174a104c44f0932118a0d6c0b70e19061e0d68187053907ae1208b1083ab1314533415381de054c0aa87788353257c214893683170fcc59540d181a20d320c0c2f7174228f41c3411987ea0fcc0c040ff81f215bc41e40f987221732074c293023102a6010803f163201f4501400f801e102a03bc7b30182281c25c4049818a01242bc80770a3e110405481eb175e0304050827d05860b141e280f907561fb2054c04900ee06cc220851f0af203fc16282eb093d0126062807701d201240548329036e281c23f40a98a3e03a422280a903822e1c171827c8153062c03b80e90582111428f81eb05520bec16280a901960f442348319001a08c455d418b80ee03a428f8049035e2b940c5827504f62d2428d418b831609ba074c07701d208f41f140e9847a03a20c5c7b3166a0cfa074c0c50352062c15e82c501d209a406583d108d2075411885c883d7142c24941d5966a05bc0d5809908d208c453d8aaf09d62af20d4c0c5035207540c58077057a09ec13a82c50586032c1e8851f1692146c130890b081907562b087c48353062c13d82750a3e2cd450a418b84de0754062818b00da1ecc19f418b80ee0a9c0d9826f0316147c59a82f518a9062e0df88e1166a0bb203bc0770af2198c598818b05ce06a40db81cf06ee09944a541a980ee29f40c5807705ca15e45b4815b042210020c5c07701ff15e4183407796d203fc16b826903d620fc4c88237058a2bdc5068077031612940db8a53047a29e410481a8846f03fc11b815a83d72da407f815b0a760a8c20b823705860b4c0f58a6885a708dc16281b714a60a8c16b82690b2a30142f984a9077603a406580c105d200c416944a9904e05bc0458a791726264211bc23d046d083e1078baa88c7221c20284e280ff01fc231449b8a7a126a18cc7e50fa61b543f483190cce14aa24fc44105e511fe29d847e8937095c57344938a2a146424d43bb84ae0284241438b876a0eea1c4c2f707120e2a21ec0dd02c2040a1e8c43d07a1123e423836e87c7131c1f143d187a20742241c1b7129511fe4a580a114d911ce12a8aa688cf01a419f44658c7a111403c4237836e14ec13789fd10ba) (q (ReplayFast.packedGroup 6 0x27fc0a0817280ef294c02a8a4d007e00045848a5106862cc4046403f8a7e01540008a55007e1f6429a85610ac615dc03b89470056014407e83f913020f64578407787da29545298055149a002c000889f114200841a5807b13fe01dc23b8a51049e084c31040778016294c52a83ed00aa2934010834b00f627fc355842501f6190c4d88175178e01da03dc4790e2e309a01fca5300aa293403d803f13fd01ee5988377128e26c41a583ef0f2900fe02a8a4d00160bdc52782ff072e01ec4a38021069601f401f840f0b22109c2da837480f7002435a8055149a03f421a89b114a20fbc1a1879480ab00dc004860c807b02dc5fb400980160f840048a5114a6015404189b10112023c4a38081007a0c1403d86ab017a040c37d81510126108c321854b178e165c04f8b591736098c08e409387da0fbc19b83ab14a901ee01e830507ce0024528808f128e02045298055010626c4044800b0002227c450847d08ee27fc52a83ab0282299c19b8b3307da01ec4ed809f165e165c5cd8a3502322e5c0b7407b806e028c185888c807b023c4a3800914a2294c02a8083136202241f0800b149a17fc58c8591178e00f423e807b13fe0fb403b403d80162c642cd85510b2e152c21180f907da00f2047c00914a2294c02a80891662294c528808d93fe11f43cf408986860d3c1a88a4d14ae251c0e6809881070154529800914a200040418351128e03f458a408394a60024528805500ba295423b800b0d5603f4044894701060bda02ec05d0bfe11aa044ca4f14aa10c43cd88fd0fe9020e529800914a20d4402a83e100160fb41fb8a5508ee1aac21180fb0a9604d44ff4077813e30d44ed405594a6002452880550c7a01dc52685ff00160d8c4a38b190b36154403d80f9149e2dfc2558a59072a173203dc47d08ee27fc52a83ab162d01de1ad805594ae00242768a50807b0bdc527400980020e7c403889f1142293459385ff0a1614641e7810f1676251c004846b007900261e789b100aa00244ff4055821a00f61188a548047027c4ed40098682294c1f08021184e16442c98bc709f60c5400485cb07de11a452a400b804627fc0058a5100aa00f4039c39f11f100f601189ff007a251c07a837700aa0004077813d014205b405f81fc80cf04f40b74055801629441df802313fe00f44a380f5027a03bc000816e807b002c5288361001629440778bf0805f089c5214025818a0304053836e8017002c0778025107e02dc14740258016008c4ff8031128e00bc0778001004a04f426c8b0f07f605ba017c00b004627fc000889f114203bc1c28875027a03d2012c0f5128d002e012800b149a008c4ff80f5128e0d745984025804a03bc01189ff027a22840758001016e01240b64025804627fc09e80ef1746126c01189ff027a00940058a4d01de000401b816d01820b9c12580e6804b291c0058a4d01de00040128879021500960058a4d016e008c4ff8947039e00e459f80f4801703bc000800b06820d1c1a2894714ae01440e68013148e1964047400b8016251c0178984801700ac077800100a20d8c52b803d130a071c51a802500aa16dc31283170016065202ac02500f604ca020c395072629641d78a54807b048452b402381e6026c4a380ef0056028400ec0b70181000e05b80c480030194011850d003a00f44c28089000203bc078824b006201da000c03d130a02244a3808d148e000452a801d13fe04b402a8a5108f6000c1c9802304c201cc0328c7d010616442cb8a4b09fe03a40ae89db0466179a01ec01d13fe000c032811b022d00be5f28a5e803b0194033806905da26140488947003a0984039886914bd000e00080230a3230c402a8a51000229541c9802300ca02bc10c811314960a5c12981391486000c4c28089011a022c4a38a4713fe144423d82d909fe113407780f08007008c10c8a4b015e019408982971486000452a813900aa29441c980730006291c04b809313fe251c0208c0e8007008c057806502260a5c10c8a4b124a000452a813900aa2944039802f128e02444ff847b00060b640ae80ef00560b6a017c05514a2000452a839304c2007460940038002295402a8a5108f60e4c130807318321752000c001078602b44c2803d0062008c0528003149a00bc0f8826100aa251c05485910b6a2944213883d149e0c3450785ff17f102b60018a4d04c2015401e802f03e2251c05485910b6a27fc0118a5100ca046c0dd89db149e02bc08a8427107900be001803d13fe008c0328089130a046c4ed80af024a045401585ff0191000e529802f128e02244c28093148e008c000803d13fe02b4130805514a201cc032847d023606ec4ed8a4f17e60e441468289052e000c0ed8a42815b04ac0948a4b01da26c2017c03d13fe000402a8a5100d2019401d81f114a611f4182833706b600bc2cd8551015a293c0dd80b1130902b602a8a5107220a4a01ec06900ce019417689850122251c13087f100ca02444a380010046145c286889f114203bc05680f48003008c02a8a5107da000452680f7007a251c58c85910b362f1c2da855107ee294c4d8809f13b602bc09189ff02ff30d42138433107a293a091c47d01f222e4527403d81ee000452683ed0046098402a8a5100ca0224048898513fe0fdc52989b108fa00ac01e85a1177e16e404f842313b6) (ReplayFast.packedGroup 6 0xe7c001800b0046293452980011362002419b898d111e251c1a587a68017008c004830f0cba00f2001c3bf001100060118a4d14a600240058001002e028c4ed802f0006251c010803f14a201542c88bc7013e0efc049403f8006251c00080a313b6008c526800b113e22840208b19072a164452c8bc7045a0fb404f40038002002401180a70cba000c01f804f0012008c053865d000604040fa83ab0146005c19b8a9d00b500fe0048001014e00bc0528017113e22841cf836115f22cac45a8a5700521eaa017c0a7014a005c0118a4d14a6227c450834106860d24022400180462934529800900020d0c1a5834914a2251c52b802b016e0324220898d06de0f4c6154001819a008c004889f114200bc4ed8001007e251c01580b701820324220898d06de142c28c8b3b03ea0eac0278bba807f27fc01d810302362614018801c8003008c52680090002227c450803f14aa12340a0848b090e294402f894700ee01044c2839514b20f5c30888b317f2123c156405f8056040400e403f805e276c529800908ea002c1f782230b762cbc2a9859708460f8401f89470202000a01fc023149a002400588a116322d64528898509220f5c5fc402f80462934529808314aa0fbc09b803f186a017c2ff80670202251c0178a5107260102017c05f004630d42ff80670202251c0048289084e000444f88a1073e234c01780c905421222017c205001211d40058031006a261451a8b5900ea164451185e5073621640178a58807f020c52a813714a60fbc0118a4d001211d400589ff03ea02144a38021007e01ec2c88597178e13fc06a844d04d20b5c1e3408580560d843ca898d0155020e06680230012051c45c822f111a1a5c527865d084e019c0418103005602aa041c023149a002423a848b0202294407f894680cf03140618035030500fe0108c26807b02dc0fc4023806e294c0048475001600041828067007e251c1ae8051166200f407e83e11362024c0418a5103ea022421187950c860c2422d8bc70d2e008a041c03f128e0d7418280370002014407e8067007a002444f88a115f224540138484807f00fc4c2800b053d01de0058a5306a21fc201fca5300160e0c5288077128e02041a88415007d01de1c18a5114a60d7404487a680cf0c1401b8a53001211d40058001002a027405080a31362276c0978077130a0e0c52880670126034c2dd8551007e251c0288105064900fe1c18a5114a6002423a808106a200fa033c00b06820d744a3808100cd01de05089b10146276c097830514a6002c000889f114201dc1a0835d06b2251c528807516b2164408d8bc713fe088c04f8a5507da05041d5822d00e22964102864880ef02844d880a313b604bc05380a5013a294c005889f1142024c0698b2f0b2e046c4ff8b31128e2d641a88355008b294452b839f1655010600484750016023201fc38101310026022804106fe00fc0048077128e013c0014077930a020c01f4045808a01dc4c2404580120114447803f128e020e1a0800b0fe101de0188009008a02840554045808200fc1af8a4f008a293401f834114a601dc018802b130a21544a340779362010401f800900ee0fb41f78a5507420d8404187b10205020e230827108720cfa03bc077010600fa03bc9b1008a2934020803f068200240058001128e00841cf80550b222f1c04f89db08aa231c0818c3500be22fc15f81e480ab251c0058042808b01041ac803e808300245288a5300aa293401b804108fa27fc58789b114a20104529847d13fe0ecc0228a55075602141f687b0808301545268a51007e002403b809b1362023c1ad835d0082075a04dc037161d023e0228a5500ee023c1f683ab0f61023e03b8085808a29540a08055149a00dc528803f00160004182835d0756251c0408071040a1d544ed80a300be22fc0f4801a80ef00fc0418a5113fe02140228a5500aa293401b803f0682002c4a3808f130a01dc5ac81030b36052c2a881bb013330a4527408f810a002c033c381149e0e44313404594a20e4c529847700aa293401b803f0012019c4ff8b0f1362023c022835d128d01161a0800b0089023e1f7813700162f1c329822308b2276c2138c34808b02042c8804480cf00fc004806700060544407407780121154106406780aa293400480a1007901565298a51007e0d04004800b00aa295423b839300ce27fc03b89b1111e251c046cc2d163101de0968085072611dc00583ef00ee1164213808d13b6306c111408d8016028c08a83b7028a18c43168a4b177e0ae406a4077810a153431983b680cf294402a8a550726294c23b800b0002019c4d883ef00ee04dc4ed8c350276109c0b78459020219544a38c01163101de02a8a5514a6294403389b107de11dc01f83410012002c11185bb165e154c2cb84251632251c08082c680cf000407d806680ab01544ff814100ee040457b4077800201544ff808d13620504528800b128e2c640b78591178e16d40bf89db013e0fb403b408d87ee0dda02ac0551362052c5ef4055807e01544a38083809e00240014055819a0544004803b0206000a01fc00914a602e401f8055130219b203bc469084e002c4a38b190b2216d441e8a4f074e1ec4505847080ab00fc29f8a5300aa2934005800107da1f642bb8b0914a20d0c03b89471632165c2a5842508fa)))) (q (q (ReplayFast.packedGroup 6 0x186263805a8087016c26381c30086020c04e404380b607240e184c70136013c0188341003a024c00e85650a06040c00f814b0286052406e807a803f007431a804304d221bc00088051116239c03e808f003e018410b88f1182218ac4718877046d024e2b2855f092e096c21e82f2808713f4282827f0c6900c6018809b01de016c1a0801d009e131c0e181c9100a00044458179003e010c2c88bb3012e23640d18092812f1c5413484cd09ae085c4784031813605a40af84fd05ce03bc02d8341003a1594282850311b20d8c40281c3039209fc000888b02f2007c02185911766068c420867503a211a4018409386ee2102046c1cd1009016e02d809a80cb14743f5405b803a013c02d80650756159428e8503065a0e941d68373011a1f1c3598926811b019c014892080cb01b4034806f077a064c16e82b680b7016c2af877b02c2204202dc77b047a00742b284fd0a0a1474281806b00b623dc06e88ef050200340a682af0f8e23aa02dc06500d608f400e85650a06016c09f874911a601ee1f5823100f5016e11e804f003a0f3402d407b8a0a159c46c88eb151a301a02dc8d90a0a159c08181430536301a018c23111d5007602d8031012e00740e1807b065e04c4049809a80f701ec19787a6803b00c419a805b048200c419787a7012e016c00e80ef0126084c471808d00f50076018832f0132147400e409780b600c40e6832f11de0cd4120809b0f4e147c049804704261834471834511b902360e484a5100a00044458081181616442558bb3108623c203dc8ef11c60d4c402405b80f6016c340814d029213f428183f880f7016c03d88d9078e1474159878280f70f1c28e873c80b7016c072803109fa141428181b702fa2f2202dc4fd0a0a016c10f821d04fd016e018850500b6025c0db8a2f02d9016e01885050a3a06dc1978a2f0b562fa400e40318062070c02d808d00f6027627e85050ace147410f821b044209fc14c874b0d66240203dc51d0062016c04e809b039a132c03d809f012e05ca04fc09b00f6147c290856503620c845fc82d4813b147401884cb013a02662b2855f179a2f52046c51d006207240e681c30996157c0468811179a0272046c51d0996141404c8a2f011a239a04cc51f068212f44458001100a30ec00f81790ce217e44738c0907fe010c5ad8196810713f4282821f0105016e28f852100b60312046c51f058d016e28e8031047607340e181c90996016c19581ea806308f4477808d013214743f485050ace027c34088d90e9600c400084a711e20eb4582409f8a3a01b458286b311e1026611c823f013213f42828503013e01c40728be117fe228c140409f8a3a0cac26040998132026a04ec23f047220ea04dc51f0a42031204cc51d11de13045ee832b0ef5024e2b2856705f1023e0bc81ef0569023601484d71256022626787e6810b147c447408384fe0f1a03dcbcd155101e629185470a7e2e12031c19106f101460068c3a8097066c61b4035844a20b40884031843a2b8414e402d818a147c5cc401d8a3e1ee4473401385861252008c0630e11003e01a800f0022002c009803900f5004e0ef855b106e0cbc009400b803a004400780350a7a0f3c28f800b005a20dc1888302805b14f42ab802d034d002e00e8011017e0cc401885590cc60c1c00581a68063004401a8b49106d0076007819f003a06dc24d401d803a004601a8bb5075618f40088333006215642aa8a77114631d40a680d703cd00c61e7851f185e28ba008cbb50756147c03c83390ab62122007c01101c200d429e863d06f61194191831d001e012c14140118c7a0042009c0b71691004601a853d004e0f3c28f808300a20044009803104060f7c0b18969094630bc19a8287047e05aa028c0350a7a0f3c28f8085106e0224028818907c9014604480850106009c028800f011a00d441b84a3079e147c256898d011e0d343d3408f8262074a046c083006a021441b80890942078a044c035010a14f428f81dc810b020c0138051001e0f3c042400f804e00d41e78831060a111c1d58a67001e15642aa810714ee170c0fd8225114605340f3400f879e147c00782788107020c01b807a810b156c1b740838bfe020c22282e08107038c00e407b816e003c060402f888a00ba01ac25304aa01ec0138059006a0f7a03dca0704aa092c0114051907e07fc028401584be1c22007c015001e02dc18f80c4802b003c05b80c507d20eec0ac400f802a005c5cb800f04ae28bc071853d06b62fbc1ae83db06560fe407780db0d7206cc0a682ed080e00343f54077845e0d9a03ac8af00ea20842bb87d9147901d645788210aee1f6403b80750f4e2e84398873312c60d2c5504075899e01d203bc5771662198a03ac5770fb22084585807509921f843e787a7060e0aac201838a80eb15dc2838b5480cf1f44204806707aa047c3d340678fa210143f14063981a1d6a02fcbcb0f7d016e0af8aa8807b15d401e40558a3e114a016c02d037901165bc8062808305e40d2403f8b9e1d6a01ec577054900be14a81a080470dac3d9402184ba0312005c13f15ed00261ad8a3c800705ec14889bc800300240118a4d000226c4050800314a2002c447894700ee01044c28393072200c45fc8a55149e2c3c06183f7061a02cc12d400b888226341b785ff06ee07d40a588968007) (q (ReplayFast.packedGroup 6 0x24d423e803c8067007c01989df13c627d403e820e806f00dc00f803300fa001c2148ac7010e29ca01bc1a9000d00ce5148a1f08522752016c1e10ab200b2014c4bd000a2de45ca4025868e1e9a011c34f0f4d00861da87a6803f0d443d3401987461f7a00ac1850029005e5f78044802b06bc0c34013886e1e9a006c5e1002d002e00c8022800b1fac0098035002a002c0068005003e1e9c20c853f156e06fc132847f02b5007e009800503320412002c0370026111400a8035001600140298388800b00cc009801500a219dc2c1800d006a1e9c22280b7000a007c012831306ad007e0028013002a00cc14a8a07005202dc08288e9132225740d7821103e6063c5c38b24800b004c2228029002a00d4005803b000a08441c481f7003e0924082401f816e004c0198445004a00e40148083002a008404683810372007a01cc013052a005401a800b0c4500de0098015006a002c03340338026005401a800b088a01641c440298026005401981b700520c8c18e8a07006a002c23f8013002a00cc014831d0ab200d4082808f010900ce0098445006a005400581808053004c00a80350016111417b8387052a188a010c0210aae004c02a8029047a00840098051001e0af433c826f0b4605443f185af0fa100860108029802a004a010c03300420f2c02886710bf23034014875a806700841e58013001e02dc38082090e1100a6009800f04121d4a010c013001e019c009800f016e23a40244013835a008401483c700a219c405b8013073900a605b83cb0739007e02886790b461a9400f800f01b208c4240803e803f1a943ef82c70bb600fa00bc0d10f4d005601a803880271ef40d684430c7217e40148b5b064e30341e489eb0e721e9c3b087d112621b4c1df855704a614f40098313083e07d40268b228027007c0098051002a094c2c082ab001a0b3c0b485390cf616c40a882df0f0900560b4816702c2038403f88310756005448181b300e10056070816902c201fc4188487091a009c60f80428027007c02886790b4619c42fc80e10a7a0544019801308e62bcc24181b7065e090c12b825312061e9c09f8a4917a6005402381b508dd00560db80b7039e064448980148027007c00982c9002e094c030808b0122009c00680ef145e015c0df8406802f004c1b4801f016e00cc3c780db113a004c00f83690f1e03844a0802700ae05cc0a084d08027007c2398013033e08f402c82728027059400f80e1006e005c2eb801306560bf201bc01f0036057c0b28a5b08bd00ce007801f803e05a41e3401f803e18f401c401f80720d040a880ef016e00dc01986ff0dba1044294854712b219e42d183dd065e1c2c027895d0102112c00f859105721a6a019c0b7006e00cc499872c806700e4019805b016e00dc499832f0a7e00e402f8063129100de01c87370e122d6c43085a90cf60cbc03c403385ae00dc3968737126600ca01fc03f0eed024e3008530811f0f9c216408d84d6127200ec01d0f49021600e8882810700742174065803a0622026c01d03b9010e00e856a806b00d45bd850b10a500d601a863d023e013429186570086036405b87df063e111411885470ce217e4326806480f71d6c5af8736809b02dc31e8035023e010c02686d4808702f408f80350c7a1fac033804311b61c32032c0d905de27941d8838706da10ac56f84f90e022ca4360404d8e1e1cec3f280cf0fa500d618f84450c7a0194006806700f6013c05a8ab706de0a540268105098e142c28a8519035e103413f8127077200d40c7407b816e053a032c9a30fd5013618f863d009a0f0462b846680c305ac621405b806e1c9a01cc039078d010e39b82090e5d00e601c80430f4e016c39b84c310c1016e02187390f4e106c46d40398052010c430801d054e091c3ef84431066319c2bc80390e36042442d4043817e1c32020c41d0f4d00e600e89ce806f09a41e34033816e1b7200fc4bf189d007600f807b003e00e44718095006e1e9c473851d0a3e00cc1cf88dd069223bc0e583fd003a222c00f88e7069223bc0e2800102f203bc27e85670a060fb4042884107f208a446c814d0d3e07ea01cc7a711ce0d0c01988dc806f239c00f85650abe147428f819d0f7100ce00f851f17a100c61a187a6803f007c471801d09e2231200fc031097a007c01940318062007c1af8033803a0762018c01f003a147401884cb094a00cc40087f9006e202c25584af10321fec48b843b0bba1fbc48f837f008500de00e85670706080a019c01f0f4e00cc44a834b006e2242019c0370f4e147401884cb094a12ac25780330696016c45289171766164401c4033803a234449188ab008210ec2ee882f123e0dfc019890d06e22412018c8150062248202dc01d10020d2c465404386e2203201cc51d0a3e2ee4210826680631e9c0188037806e010a00fc01f11ba00e4021c51f06b2183200fc01f003a2314478804309d223ba021c80506be010c3d3401f803a007c1d481d6803f14741af8c32803b08ac02d801f0a3a130400e81cd11dd007600e880480b70074046850109fa12ec00e81c1102a00a4032401d803e1e9c00e80438696239a00ec01f0aca00741c4803311b900c61aa834b120d007e02d81c3008600c404d801d0ace157c03d8251013600c403d805b0392018402183410596007a03dc04f0135) (ReplayFast.packedGroup 5 0x12c009802300c5004600980090046009c00383b1002e001401780190022012c00580628033117400c8a08802300bc00487cf0036135c008401b8762005c0118027000a00bc00d84e70499006e1d886cd09ce000a009c00700b6002400982ab004600ec28680490ac6001c017829915c20d740f640138012008c1d880490ac200bc206400b801617ba004c02f147a001c0178009067a19b41d6805f14b90026003802f00620cf402f802c800f00bc022803700a615640038009002600c419e801d00de01b401682530081004e0178037000e0cf41d680891571002602b802f0012001e01b802f05fa001c05b801b12d6031c009401b800e00dc01782fd00a615841d8800516fa11cc015801b061a18341c34013802600c400f895680272a6c012895c800b004c002805c805b0eb41d58a8a800b0014011802d005e011a016c005004600b2009c005004600bc009803911f1004e00980328073015419e4013800a008c017804d0202004c02a8038809b01344ae802508da2a6a026c031003e11b44ab4013800a008c017833c800b013401c8005009a00bc0328013006a00bc026800500ca004c00b80b7172a00360fc800c802701cc0094065809e001401780490ac20602031ca9309ce2a52023c04700a202dc0fc833a803300640a9404b8032012a00ac019002900165bc800480c320ac002405f8032066a02ec0190591016e00c8c0680b30064142405797de001202ac8b50009014e335800480a31f64002404d88a20012024cb0b0009011e2ba8004808b14dc002404380321daa020c01905a100fe00c82cc807b00643bb403b8602001201cc01902e1005e00b8004806f268c0024017899220ac027853318aa01a40368016806700144c084d701122aca017c981000900b60028981088a001c51e831a80532bfc1b7402798a60012011c4c90009006603a80048023271455e83ef1571003e55c84791579002e0358b6a800f00141e78445175e14d400380b700162cf41fc400b852a18f453384c50a6a0d942b182950016111400780070c7a299c02e8447079e2ebc59380b700ea00b403b84b3002205340ab401182e2158c4d98011003216640208155135628141368738803305c43528a19143a00a40118a16802300442fb8aeb00f5002e00785350c7a15d45ae81d50891001e4c08027016a02ec1e7863d016e14d403a800f088a002c1bd8aed01be03ec07e802f0fb205dc0cc818d0ab208040fd806507020e0c3bd8681071e26e406580190c5200cc01b8007007227dc4f989d713f211ec01e4039885228b45648a7514c227d403e8215175500de0d4896c806700dc0198939127a))) (q (ReplayFast.packedGroup 3 0x177c4ca4003800200cc0178ba08003001c00080550006002401e82b30e6d002600080610041000e0008055076200140178009000627343f04003800200bc030800700be01442b083b1000500260008061000e00bc004805f035611b40448ab900622a82004c00100c200bc004846d09ae02245658031158100261d688228007177c2368386800300240138001007a0014003800900460ec400b8013016e009c00086cb00061c2439b87c9048a13cc049400388260932000c0070012008c1d880130022002c0248563000a00bc001899700be06ac00a8001094e003c5094015807e0054625400b800e002401780270016) (q (ReplayFast.packedGroup 2 0xc00383e10046018401780b7009e0032003c003004600ec28580490ac201840008033005e001c01487ae800f000c011803b0a1a01242b18037004e01840008033000e1ed4227800915760e84025838d00b22a4a004c043109e1cb2003c03500070004019802f15fe000c0288561000200cc02a802f073e) (ReplayFast.packedGroup 1 0x16e00bc0018061000e00141f0800100660e7c487833e800b001c1f08003000a02dc02781b117ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21903 : (runProg 6 (evenMask 217) (s21903,get4 s21903 0) p21903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u3 := (R (R (R (R Z4677 u50 50) u53 53) u114 114) u117 117)
  have u5 := (R (R (R (R Z4679 u50 50) u53 53) u114 114) u117 117)
  have u69 := (R (R (R (R Z4680 u50 50) u53 53) u114 114) u117 117)
  have u14 := (R (R (R (R (R Z5043 u50 50) u53 53) u78 78) u114 114) u117 117)
  have u86 := (R (R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114) u117 117)
  have u102 := (R (R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114) u117 117)
  have u63 := (R (R (R (R (R Z5859 u50 50) u53 53) u114 114) u117 117) u127 127)
  have good : Claims4 f s21903 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 Z1127 86) u118 118),Z7417,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,Z2246,Z3572⟩,⟨⟨(R u7 Z341 7),Z6340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u92 92),(R Z7719 u108 108),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2477 u46 46) u64 64),Z3875⟩,⟨⟨(R u74 Z583 74),Z6598,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u1 Z1677 1),(R u121 Z2951 121),(R (R Z5384 u50 50) u114 114)⟩,⟨⟨(R u65 Z845 65),Z6940,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u102 Z1957 102),Z3320,(R (R (R (R Z5639 u50 50) u53 53) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z7475 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2262,Z3620⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z6412 u28 28) u92 92),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u126 Z1533 126),(R (R Z7747 u28 28) u92 92),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2548 121),(R (R Z4832 u50 50) u114 114)⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R Z6694 u108 108),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,Z1753,(R u126 (R u121 Z2998 121) 126),Z5433⟩,⟨⟨(R u84 Z904 84),(R Z7033 u108 108),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2012 71),Z3375,(R (R Z5689 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z6194 u28 28) u92 92),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1225 84),(R Z7561 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2386 126),Z3722⟩,⟨⟨(R (R u74 Z487 74) u78 78),Z6488,(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨Z1582,Z7775,Z1582,Z1582⟩,(R u56 Z2672 56),(R (R Z4870 u50 50) u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z6783 u28 28) u92 92),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1818,Z3079,Z5511⟩,⟨⟨(R u84 Z1002 84),(R (R Z7254 u28 28) u92 92),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u102 Z2069 102),Z3443,(R (R Z5784 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6272,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z7627 u108 108),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,Z2432,Z3762⟩,⟨⟨Z529,(R (R Z6548 u28 28) u92 92),Z529,Z529⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 (R u54 Z2879 54) 56),Z5327⟩,⟨⟨Z791,(R (R Z6846 u28 28) u92 92),Z791,Z791⟩,(R u99 Z1851 99),(R u126 Z3202 126),(R (R (R (R Z5573 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7337,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,Z2136,Z3503,(R (R Z5838 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5996,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R (R Z7444 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2250,Z3593⟩,⟨⟨(R u71 Z361 71),Z6360,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R Z7729 u108 108),Z1447,Z1447⟩,Z2488,Z3883⟩,⟨⟨(R u14 Z609 14),Z6628,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u65 Z1694 65),(R u121 Z2955 121),(R (R Z5397 u50 50) u114 114)⟩,⟨⟨(R u65 Z853 65),Z6986,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R u102 Z1974 102) u118 118),Z3326,Z5665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),Z7480,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3661⟩,⟨⟨(R u65 Z424 65),Z6432,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u86 Z1544 86) 126),(R (R Z7757 u28 28) u92 92),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,(R u99 Z2642 99),Z4840⟩,⟨⟨(R u7 Z710 7),Z6708,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u99 Z1794 99),(R u57 Z3022 57),(R (R Z5439 u53 53) u117 117)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7196,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u71 Z2019 71),Z3384,(R (R Z5696 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6216,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 Z1248 57),Z7582,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2403,Z3732⟩,⟨⟨(R (R u74 Z491 74) u78 78),Z6500,(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨Z1591,(R Z7791 u108 108),Z1591,Z1591⟩,(R u84 Z2712 84),(R (R Z4877 u50 50) u114 114)⟩,⟨⟨(R u71 Z748 71),Z6812,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1832,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5517 u53 53) u117 117)⟩,⟨⟨(R u84 Z1009 84),(R Z7261 u108 108),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u57 Z2086 57),Z3456,(R (R Z5796 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6300,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R (R (R Z7648 u28 28) u92 92) u108 108),Z1341,Z1341⟩,(R Z2448 u127 127),Z3830⟩,⟨⟨(R Z541 u67 67),(R (R (R Z6556 u28 28) u92 92) u108 108),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1641,(R u56 Z2885 56),Z5333⟩,⟨⟨Z803,Z6855,Z803,Z803⟩,Z1863,(R u126 Z3209 126),Z5610⟩,⟨⟨Z1060,(R (R Z7353 u28 28) u92 92),Z1060,Z1060⟩,(R u74 Z2180 74),Z3521,(R (R Z5855 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6016 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R (R Z7451 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2254,Z3609⟩,⟨⟨(R u71 Z365 71),Z6370,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z7737 u28 28) u92 92) u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2500,Z4786⟩,⟨⟨Z644,Z6664,Z644,Z644⟩,(R u99 (R u65 Z1701 65) 99),(R u121 Z2959 121),Z5418⟩,⟨⟨Z864,(R (R (R Z6997 u28 28) u92 92) u108 108),Z864,Z864⟩,(R u7 Z1981 7),Z3351,Z5672⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6092,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1182,(R Z7485 u108 108),Z1182,Z1182⟩,Z2334,Z3691⟩,⟨⟨(R u65 Z431 65),Z6448,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1558,(R (R Z7761 u28 28) u92 92),Z1558,Z1558⟩,(R u99 Z2651 99),Z4847⟩,⟨⟨(R u7 Z719 7),(R (R Z6754 u28 28) u92 92),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u99 Z1802 99),(R u57 Z3034 57),Z5481⟩,⟨⟨(R u84 Z947 84),(R (R Z7217 u28 28) u92 92),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2030,Z3422,(R (R Z5757 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6236,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u121 Z1271 121),(R (R Z7592 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2412,Z3739⟩,⟨⟨(R Z514 u3 3),(R Z6518 u108 108),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1603 u127 127),Z7836,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u56 Z2831 56),(R (R Z4889 u50 50) u114 114)⟩,⟨⟨Z758,(R Z6835 u108 108),Z758,Z758⟩,Z1836,(R (R Z3121 u92 92) u108 108),(R (R Z5545 u50 50) u114 114)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z7283 u108 108),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u121 Z2115 121),Z3471,(R (R (R (R Z5803 u50 50) u53 53) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z6312 u28 28) u92 92),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1363 u28 28),(R Z7674 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2452 u127 127),Z3859⟩,⟨⟨Z551,(R (R Z6566 u28 28) u92 92),Z551,Z551⟩,(R Z1653 u92 92),(R u56 (R u54 Z2894 54) 56),Z5340⟩,⟨⟨(R Z807 u78 78),Z6873,(R Z807 u78 78),(R Z807 u78 78)⟩,(R (R (R Z1894 u5 5) u38 38) u53 53),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5625⟩,⟨⟨(R u86 Z1108 86),Z7364,(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2212,Z3546,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6026,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z7457 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2258,Z3615⟩,⟨⟨(R u71 Z369 71),Z6400,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1495,(R (R Z7743 u28 28) u92 92),Z1495,Z1495⟩,Z2504,Z4800⟩,⟨⟨(R Z651 u69 69),Z6680,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u102 Z1739 102),(R u121 Z2963 121),Z5424⟩,⟨⟨(R u86 (R u84 Z891 84) 86),(R Z7023 u108 108),(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,(R u7 Z1993 7),Z3357,Z5678⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6180,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 (R u84 Z1209 84) 86),(R (R Z7525 u28 28) u92 92),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,Z2346,Z3708⟩,⟨⟨(R u74 Z480 74),Z6472,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u63 Z1571 63),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u99 Z2659 99),(R (R Z4864 u53 53) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6770,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u99 (R Z1814 u67 67) 99),(R u121 Z3058 121),(R (R (R (R Z5495 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨Z958,Z7242,Z958,Z958⟩,(R u102 Z2057 102),Z3428,Z5772⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),Z6252,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u121 Z1279 121),(R (R Z7596 u28 28) u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2423,Z3756⟩,⟨⟨Z522,(R (R Z6534 u28 28) u92 92),Z522,Z522⟩,⟨Z1614,Z7846,Z1614,Z1614⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z5314⟩,⟨⟨(R u14 Z774 14),(R (R Z6842 u28 28) u92 92),(R u14 Z774 14),(R u14 Z774 14)⟩,(R u99 Z1845 99),(R u126 Z3195 126),(R (R Z5562 u53 53) u117 117)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z7314,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u121 Z2123 121),Z3495,(R (R Z5819 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6332,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R (R (R Z7693 u28 28) u92 92) u108 108),Z1384,Z1384⟩,Z2461,Z3863⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z6584,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,(R Z1657 u92 92),(R u57 Z2947 57),Z5350⟩,⟨⟨(R u1 Z814 1),Z6911,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z1902 102),(R u126 Z3306 126),Z5633⟩,⟨⟨(R u86 Z1119 86),(R Z7392 u108 108),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R Z2238 u108 108),Z3564,Z5974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5988,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u86 Z1128 86) u118 118),Z7418,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,Z2247,Z3575⟩,⟨⟨(R u7 Z342 7),Z6348,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u92 92),Z7720,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2480 u46 46) u64 64),Z3880⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z6600,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u1 Z1678 1),(R u121 Z2952 121),Z5390⟩,⟨⟨(R u65 Z847 65),(R Z6942 u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z1963 102),Z3321,(R (R Z5641 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z7476,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2264,Z3633⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z6416,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z7754 u28 28) u92 92),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,(R (R Z2556 u114 114) u117 117),Z4833⟩,⟨⟨(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R Z6698 u108 108),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z678 u10 10) 14) u30 30) u46 46)⟩,(R u102 Z1756 102),(R u63 (R u57 Z3019 57) 63),Z5435⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7182,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2013 71),Z3378,Z5691⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z6196 u28 28) u92 92),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1235,(R (R Z7568 u28 28) u92 92),Z1235,Z1235⟩,(R u126 (R u102 Z2388 102) 126),Z3725⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z6492,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨Z1584,(R Z7783 u108 108),Z1584,Z1584⟩,(R u56 Z2683 56),(R (R Z4872 u53 53) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6787,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1829,(R (R Z3092 u58 58) u64 64),Z5513⟩,⟨⟨(R u84 Z1003 84),(R (R Z7255 u28 28) u92 92),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u102 Z2071 102),Z3446,(R (R Z5790 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6276,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z7637,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,Z2434,Z3763⟩,⟨⟨Z535,(R (R Z6550 u28 28) u92 92),Z535,Z535⟩,Z1634,(R u56 (R u54 Z2881 54) 56),Z5328⟩,⟨⟨Z794,(R (R Z6847 u28 28) u92 92),Z794,Z794⟩,(R u99 Z1854 99),(R u126 Z3203 126),(R (R Z5575 u50 50) u114 114)⟩,⟨⟨(R u86 Z1050 86),Z7338,(R u86 Z1050 86),(R u86 Z1050 86)⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3505,(R (R (R (R Z5839 u50 50) u53 53) u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5998,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),(R (R Z7447 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2251,Z3595⟩,⟨⟨(R u71 Z362 71),(R (R Z6362 u28 28) u92 92),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R (R Z7733 u28 28) u92 92),Z1461,Z1461⟩,Z2489,Z3885⟩,⟨⟨Z615,Z6656,Z615,Z615⟩,(R u65 Z1695 65),(R u121 Z2956 121),(R (R Z5403 u50 50) u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z6988 u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R u102 Z1975 102) u118 118),Z3333,(R (R Z5666 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z6080,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1174 71),Z7481,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2316 u46 46) u61 61),Z3663⟩,⟨⟨(R u65 Z427 65),(R Z6434 u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z7758 u28 28) u92 92),Z1553,Z1553⟩,(R u99 Z2645 99),Z4842⟩,⟨⟨(R u7 Z713 7),Z6710,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u99 Z1796 99),(R u63 (R u57 Z3029 57) 63),Z5441⟩,⟨⟨(R Z943 u3 3),(R Z7198 u108 108),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u99 (R u71 Z2021 71) 99),Z3385,(R (R Z5703 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z6220 u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u121 Z1265 121),(R (R Z7588 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u63 Z2404 63),Z3733⟩,⟨⟨(R (R u74 Z492 74) u78 78),Z6502,(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1600,(R Z7793 u108 108),Z1600,Z1600⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4883 u50 50) u114 114)⟩,⟨⟨(R u71 Z749 71),Z6823,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1833,(R Z3118 u108 108),Z5519⟩,⟨⟨(R u84 Z1012 84),(R Z7279 u108 108),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u57 Z2089 57),Z3458,(R (R Z5798 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6304,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R (R Z7650 u28 28) u92 92),Z1355,Z1355⟩,Z2449,Z3835⟩,⟨⟨(R Z544 u67 67),(R (R Z6558 u28 28) u92 92),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1642,(R u56 Z2888 56),(R (R Z5334 u50 50) u114 114)⟩,⟨⟨Z804,Z6857,Z804,Z804⟩,(R Z1870 u108 108),(R u126 (R Z3210 u118 118) 126),(R (R Z5611 u50 50) u114 114)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R (R Z7356 u28 28) u92 92),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R Z2183 u108 108),Z3522,(R (R (R (R Z5858 u50 50) u53 53) u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6020,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R (R Z7452 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2255,Z3610⟩,⟨⟨(R u71 Z366 71),Z6380,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,(R (R Z7739 u28 28) u92 92),Z1485,Z1485⟩,(R Z2501 u108 108),Z4791⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z6672,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1712,(R u121 Z2960 121),Z5421⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z6999 u28 28) u92 92),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,(R u7 Z1986 7),Z3352,Z5673⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1191 56),Z7486,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2336,Z3692⟩,⟨⟨(R u74 Z469 74),Z6452,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u63 Z1560 63),(R (R Z7762 u28 28) u92 92),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u99 Z2655 99),Z4859⟩,⟨⟨(R u7 Z720 7),Z6758,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u99 Z1805 99),(R u121 Z3046 121),(R (R Z5484 u53 53) u117 117)⟩,⟨⟨(R u84 Z948 84),Z7221,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u56 Z2038 56),Z3424,Z5759⟩⟩,⟨⟨⟨Z247,Z6240,Z247,Z247⟩,⟨(R u121 Z1274 121),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u63 Z2413 63),Z3750⟩,⟨⟨(R Z515 u3 3),(R Z6520 u108 108),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1604 u127 127),(R Z7839 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 (R u56 Z2833 56) 63),(R (R (R (R Z4890 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u14 Z770 14),Z6838,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1837,(R (R Z3123 u92 92) u108 108),(R (R Z5553 u50 50) u114 114)⟩,⟨⟨(R u84 Z1019 84),(R Z7287 u108 108),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u121 Z2117 121),Z3472,(R (R Z5805 u50 50) u114 114)⟩⟩,⟨⟨⟨Z334,Z6316,Z334,Z334⟩,⟨(R Z1364 u28 28),Z7679,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2453 u127 127),Z3860⟩,⟨⟨Z553,(R (R Z6568 u28 28) u92 92),Z553,Z553⟩,(R Z1654 u92 92),(R u56 Z2897 56),Z5342⟩,⟨⟨(R Z808 u78 78),(R Z6874 u108 108),(R Z808 u78 78),(R Z808 u78 78)⟩,(R (R (R Z1895 u5 5) u38 38) u53 53),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5626 u50 50) u114 114)⟩,⟨⟨(R u86 Z1110 86),(R Z7366 u108 108),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u99 Z2226 99),Z3547,Z5964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6028,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),Z7458,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2259,Z3616⟩,⟨⟨(R u71 Z370 71),Z6404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1496,(R (R (R Z7744 u28 28) u92 92) u108 108),Z1496,Z1496⟩,(R Z2505 u108 108),Z4813⟩,⟨⟨(R u14 Z654 14),Z6688,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1740,(R u121 Z2964 121),(R (R Z5425 u50 50) u114 114)⟩,⟨⟨(R u84 Z892 84),(R Z7027 u108 108),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1997 7),Z3359,Z5680⟩⟩,⟨⟨⟨Z141,Z6184,Z141,Z141⟩,⟨(R u84 Z1213 84),Z7533,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2377 126),Z3710⟩,⟨⟨(R u74 Z481 74),Z6476,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1574,(R (R Z7766 u28 28) u92 92),Z1574,Z1574⟩,Z2661,Z4866⟩,⟨⟨(R u71 Z733 71),Z6773,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u99 (R Z1815 u67 67) 99),(R u121 Z3059 121),(R (R Z5497 u50 50) u114 114)⟩,⟨⟨(R Z969 u67 67),(R Z7244 u108 108),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u102 Z2058 102),Z3430,(R (R Z5774 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z6256 u28 28) u92 92),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z7599,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2428,Z3757⟩,⟨⟨Z523,(R (R Z6536 u28 28) u92 92),Z523,Z523⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z7849 u108 108),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z5319⟩,⟨⟨Z777,(R (R Z6843 u28 28) u92 92),Z777,Z777⟩,(R u99 Z1847 99),(R u126 Z3198 126),(R (R Z5566 u50 50) u114 114)⟩,⟨⟨(R (R Z1044 u5 5) u22 22),(R (R Z7322 u28 28) u92 92),(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,(R u121 Z2125 121),Z3498,Z5821⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6334 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R (R Z7694 u28 28) u92 92),Z1385,Z1385⟩,Z2463,Z3864⟩,⟨⟨(R u74 Z573 74),(R Z6588 u108 108),(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1658 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5356⟩,⟨⟨(R u1 Z817 1),(R Z6913 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1923 u69 69) u117 117),(R (R Z3315 u120 120) u127 127),(R (R Z5634 u53 53) u117 117)⟩,⟨⟨(R (R u86 Z1124 86) u118 118),(R Z7394 u108 108),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,Z2243,Z3566,Z5978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5990 u28 28) u92 92),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R Z7419 u108 108),Z1129,Z1129⟩,Z2248,Z3589⟩,⟨⟨(R u7 Z343 7),Z6352,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u92 92),(R Z7723 u108 108),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2482,Z3881⟩,⟨⟨Z599,(R Z6614 u108 108),Z599,Z599⟩,(R u99 (R u65 Z1689 65) 99),(R u121 Z2953 121),(R (R Z5391 u50 50) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z6961 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 Z1968 102),Z3323,(R (R Z5643 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z7477,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2267,Z3635⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6418,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u126 Z1539 126),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2613,(R (R Z4834 u53 53) u117 117)⟩,⟨⟨Z705,(R Z6700 u108 108),Z705,Z705⟩,(R Z1762 u114 114),(R u57 Z3020 57),Z5436⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7184 u108 108),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u99 (R u71 Z2016 71) 99),Z3380,(R (R Z5693 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z6200,(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u57 Z1239 57),Z7572,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 (R u102 Z2391 102) 126),Z3727⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R Z6494 u28 28) u92 92),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨Z1585,(R Z7787 u108 108),Z1585,Z1585⟩,(R u84 Z2701 84),Z4874⟩,⟨⟨(R u71 Z745 71),(R Z6789 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1830,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5514⟩,⟨⟨(R u84 Z1006 84),(R (R Z7256 u28 28) u92 92),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2074,Z3451,(R (R Z5792 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6284,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u74 Z1322 74),(R Z7639 u108 108),(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2438,Z3764⟩,⟨⟨Z538,(R (R Z6552 u28 28) u92 92),Z538,Z538⟩,Z1635,(R u56 (R u54 Z2882 54) 56),Z5330⟩,⟨⟨Z801,Z6850,Z801,Z801⟩,Z1857,(R u126 Z3205 126),(R (R Z5577 u53 53) u117 117)⟩,⟨⟨(R u86 Z1051 86),Z7347,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3517,(R (R Z5841 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6006,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1139 7),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2252,Z3596⟩,⟨⟨(R u71 Z363 71),(R (R Z6364 u28 28) u92 92),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7735 u28 28) u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2490,Z3886⟩,⟨⟨(R Z625 u5 5),(R Z6658 u108 108),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u99 (R u65 Z1698 65) 99),(R u121 Z2957 121),(R (R (R (R Z5404 u50 50) u53 53) u114 114) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z6992 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u102 Z1976 102) u118 118),Z3337,(R (R Z5668 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6084,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z7483 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2318 u46 46) u61 61),Z3689⟩,⟨⟨(R u65 Z428 65),(R Z6436 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R (R (R Z7759 u28 28) u92 92) u108 108),Z1554,Z1554⟩,(R u99 Z2647 99),(R (R Z4843 u50 50) u114 114)⟩,⟨⟨(R u7 Z714 7),Z6725,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u99 Z1797 99),(R u63 (R u57 Z3030 57) 63),(R (R Z5467 u50 50) u114 114)⟩,⟨⟨(R u84 Z944 84),Z7209,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u99 (R u71 Z2022 71) 99),Z3386,Z5754⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6224,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1268 121),(R (R Z7589 u28 28) u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2405,Z3735⟩,⟨⟨Z493,Z6512,Z493,Z493⟩,⟨(R Z1601 u127 127),(R Z7833 u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2825,Z4884⟩,⟨⟨(R u71 Z751 71),Z6830,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1834,(R Z3119 u92 92),(R (R Z5526 u50 50) u114 114)⟩,⟨⟨(R u84 Z1015 84),Z7280,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u57 Z2095 57),Z3469,Z5800⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6308,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,Z7654,Z1358,Z1358⟩,(R Z2450 u127 127),Z3854⟩,⟨⟨(R Z545 u67 67),(R (R Z6560 u28 28) u92 92),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1646,(R u56 (R u54 Z2890 54) 56),Z5335⟩,⟨⟨(R Z805 u78 78),(R Z6870 u108 108),(R Z805 u78 78),(R Z805 u78 78)⟩,Z1871,(R u63 Z3231 63),(R (R Z5613 u53 53) u117 117)⟩,⟨⟨(R u86 Z1103 86),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u86 Z1103 86),(R u86 Z1103 86)⟩,Z2189,Z3524,(R (R Z5864 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z7455,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2256,Z3613⟩,⟨⟨(R u71 Z367 71),(R Z6386 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,(R (R Z7740 u28 28) u92 92),Z1487,Z1487⟩,(R Z2502 u108 108),Z4792⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z6676 u108 108),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R Z1734 u38 38),(R u121 Z2961 121),Z5422⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z7003,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R u7 Z1987 7),Z3353,(R (R Z5674 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6172,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u56 Z1202 56),(R (R Z7491 u28 28) u92 92),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2342,Z3696⟩,⟨⟨(R u74 Z470 74),(R (R Z6456 u28 28) u92 92),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1565,(R (R (R Z7763 u28 28) u92 92) u108 108),Z1565,Z1565⟩,(R u99 Z2656 99),Z4861⟩,⟨⟨(R u7 Z722 7),Z6764,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u99 Z1808 99),(R u121 Z3047 121),Z5486⟩,⟨⟨(R u84 Z950 84),Z7232,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u56 Z2047 56),Z3425,(R (R Z5768 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z6244,(R (R (R Z270 u5 5) u22 22) u38 38),(R (R (R Z270 u5 5) u22 22) u38 38)⟩,⟨(R u121 Z1276 121),(R (R Z7594 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u63 Z2415 63),Z3753⟩,⟨⟨(R Z518 u3 3),Z6524,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1605 u127 127),(R Z7844 u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4892 u50 50) u114 114)⟩,⟨⟨(R u14 Z771 14),(R (R Z6839 u28 28) u92 92),(R u14 Z771 14),(R u14 Z771 14)⟩,Z1838,(R u126 (R u121 Z3156 121) 126),Z5559⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7302,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u121 Z2119 121),Z3475,(R (R Z5812 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6328,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z7682 u108 108),Z1378,Z1378⟩,Z2454,Z3861⟩,⟨⟨Z555,Z6572,Z555,Z555⟩,(R Z1655 u92 92),(R u57 Z2940 57),Z5344⟩,⟨⟨(R Z810 u78 78),(R Z6878 u108 108),(R Z810 u78 78),(R Z810 u78 78)⟩,(R (R Z1897 u5 5) u53 53),(R u126 Z3302 126),Z5630⟩,⟨⟨(R u86 Z1114 86),Z7367,(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u99 Z2232 99),Z3548,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z7459,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2260,Z3618⟩,⟨⟨Z387,Z6408,Z387,Z387⟩,⟨Z1498,(R (R Z7745 u28 28) u92 92),Z1498,Z1498⟩,(R Z2506 u108 108),(R (R Z4820 u50 50) u114 114)⟩,⟨⟨(R (R u14 (R Z673 u10 10) 14) u30 30),(R Z6690 u108 108),(R (R u14 (R Z673 u10 10) 14) u30 30),(R (R u14 (R Z673 u10 10) 14) u30 30)⟩,(R u102 Z1743 102),(R u126 (R u121 Z2992 121) 126),(R (R Z5427 u53 53) u117 117)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z7031 u108 108),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,(R u71 Z2007 71),Z3372,(R (R Z5681 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6188,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u86 (R u84 Z1219 84) 86),Z7540,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨(R u74 Z482 74),(R Z6480 u108 108),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1580,(R (R Z7767 u28 28) u92 92),Z1580,Z1580⟩,Z2666,Z4868⟩,⟨⟨(R u71 Z736 71),Z6774,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u99 (R Z1816 u67 67) 99),(R u121 Z3060 121),(R (R Z5504 u53 53) u117 117)⟩,⟨⟨(R u84 Z999 84),(R (R Z7251 u28 28) u92 92),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2061,Z3433,(R (R (R (R Z5775 u50 50) u53 53) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6260,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z7619 u108 108),Z1288,Z1288⟩,Z2429,Z3759⟩,⟨⟨Z525,(R (R Z6538 u28 28) u92 92),Z525,Z525⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7851 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5321 u50 50) u114 114)⟩,⟨⟨Z783,(R (R (R Z6844 u28 28) u92 92) u108 108),Z783,Z783⟩,(R u99 Z1848 99),(R u126 Z3199 126),Z5570⟩,⟨⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z7326,(R (R (R Z1046 u5 5) u22 22) u53 53),(R (R (R Z1046 u5 5) u22 22) u53 53)⟩,(R u121 Z2126 121),Z3500,(R (R Z5823 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6336 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u92 92),Z7699,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2472,Z3866⟩,⟨⟨(R u74 Z574 74),Z6592,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1659,(R u121 Z2949 121),(R (R Z5357 u50 50) u114 114)⟩,⟨⟨(R u1 Z823 1),Z6926,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u102 Z1951 102),Z3317,Z5636⟩,⟨⟨(R (R u86 Z1125 86) u118 118),Z7405,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,Z2244,Z3569,Z5980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5992 u28 28) u92 92),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z7438,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2249,Z3591⟩,⟨⟨(R u7 Z344 7),Z6356,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z7727 u108 108),Z1393,Z1393⟩,Z2484,Z3882⟩,⟨⟨(R u14 Z606 14),Z6622,(R u14 Z606 14),(R u14 Z606 14)⟩,(R u65 Z1692 65),(R u121 Z2954 121),Z5395⟩,⟨⟨(R u65 Z851 65),Z6965,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R u102 Z1971 102) u118 118),Z3325,Z5663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6064 u28 28) u92 92),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z7478,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3656⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z6428,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z7756 u28 28) u92 92),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,Z2620,Z4839⟩,⟨⟨(R u7 Z707 7),Z6706,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u99 Z1792 99),(R u57 Z3021 57),(R (R Z5437 u50 50) u114 114)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z7192 u28 28) u92 92),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u71 Z2018 71),Z3382,(R (R (R (R Z5694 u50 50) u53 53) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6212,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1242 57),(R (R Z7578 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2401,Z3729⟩,⟨⟨(R u74 Z490 74),(R (R Z6496 u28 28) u92 92),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1590,Z7788,Z1590,Z1590⟩,(R u84 Z2702 84),Z4876⟩,⟨⟨(R u71 Z746 71),(R (R Z6808 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1831,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5515 u50 50) u114 114)⟩,⟨⟨(R u84 Z1008 84),Z7259,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2081 u120 120),Z3454,Z5794⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6292,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1336 u92 92),(R (R Z7646 u28 28) u92 92),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2440,Z3823⟩,⟨⟨(R Z540 u67 67),(R (R (R Z6554 u28 28) u92 92) u108 108),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1640,(R u56 Z2884 56),Z5332⟩,⟨⟨Z802,(R Z6852 u108 108),Z802,Z802⟩,Z1860,(R u126 Z3206 126),(R (R Z5592 u50 50) u114 114)⟩,⟨⟨(R u86 Z1054 86),(R Z7349 u108 108),(R u86 Z1054 86),(R u86 Z1054 86)⟩,(R u74 Z2171 74),Z3519,(R (R (R (R Z5853 u50 50) u53 53) u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6008,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R (R Z7450 u28 28) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2253,Z3608⟩,⟨⟨(R u71 Z364 71),Z6368,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7736 u28 28) u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2495,Z4785⟩,⟨⟨Z641,(R Z6660 u108 108),Z641,Z641⟩,(R u99 (R u65 Z1700 65) 99),(R u121 Z2958 121),(R (R Z5406 u50 50) u114 114)⟩,⟨⟨Z859,(R (R Z6995 u28 28) u92 92),Z859,Z859⟩,Z1977,Z3341,Z5670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6086 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1177,(R Z7484 u108 108),Z1177,Z1177⟩,(R (R Z2320 u46 46) u61 61),Z3690⟩,⟨⟨(R u65 Z430 65),Z6440,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),(R (R Z7760 u28 28) u92 92),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u99 Z2649 99),(R (R Z4845 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6727 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u99 Z1799 99),(R u63 (R u57 Z3031 57) 63),(R (R Z5475 u50 50) u114 114)⟩,⟨⟨(R u84 Z945 84),(R Z7211 u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2023 71),Z3388,(R (R Z5755 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6232,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1270 121),(R (R Z7591 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 Z2407 63),Z3737⟩,⟨⟨Z503,Z6516,Z503,Z503⟩,⟨(R Z1602 u127 127),Z7835,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u63 (R u56 Z2830 56) 63),Z4887⟩,⟨⟨Z754,Z6833,Z754,Z754⟩,Z1835,(R (R Z3120 u92 92) u108 108),(R (R Z5528 u53 53) u117 117)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z7282,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u121 Z2112 121),Z3470,(R (R Z5802 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z6310 u28 28) u92 92),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1361,(R Z7656 u108 108),Z1361,Z1361⟩,(R Z2451 u127 127),Z3858⟩,⟨⟨Z546,(R (R Z6562 u28 28) u92 92),Z546,Z546⟩,Z1652,(R u56 (R u54 Z2891 54) 56),Z5338⟩,⟨⟨(R Z806 u78 78),Z6871,(R Z806 u78 78),(R Z806 u78 78)⟩,(R (R Z1893 u5 5) u38 38),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5619 u50 50) u114 114)⟩,⟨⟨(R u86 Z1105 86),(R (R Z7360 u28 28) u92 92),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2196,Z3545,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6024,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z7456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2257,Z3614⟩,⟨⟨(R u71 Z368 71),Z6392,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,(R (R Z7742 u28 28) u92 92),Z1490,Z1490⟩,(R Z2503 u108 108),Z4799⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z6678,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R (R Z1735 u38 38) u50 50),(R u121 Z2962 121),Z5423⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z7010,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,(R u7 Z1992 7),Z3355,(R (R Z5676 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z6176,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z7518 u108 108),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,Z2344,Z3707⟩,⟨⟨(R u74 Z476 74),Z6460,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u63 Z1566 63),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u99 Z2658 99),(R (R Z4862 u50 50) u114 114)⟩,⟨⟨(R u7 Z723 7),(R (R Z6769 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u99 (R Z1813 u67 67) 99),(R u121 Z3048 121),(R (R Z5488 u50 50) u114 114)⟩,⟨⟨(R u84 Z952 84),(R Z7234 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2052 u38 38),Z3427,(R (R Z5770 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),Z6248,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u121 Z1277 121),(R (R Z7595 u28 28) u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u63 Z2418 63),Z3754⟩,⟨⟨(R Z519 u3 3),Z6532,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1606,(R Z7845 u108 108),Z1606,Z1606⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5313⟩,⟨⟨(R u14 Z773 14),(R (R Z6840 u28 28) u92 92),(R u14 Z773 14),(R u14 Z773 14)⟩,(R Z1842 u35 35),(R u126 (R u121 Z3157 121) 126),(R (R Z5560 u50 50) u114 114)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z7303 u108 108),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u121 Z2121 121),Z3491,(R (R Z5817 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6330,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R (R Z7691 u28 28) u92 92),Z1379,Z1379⟩,Z2459,Z3862⟩,⟨⟨Z564,Z6580,Z564,Z564⟩,Z1656,(R u57 Z2941 57),Z5345⟩,⟨⟨Z811,(R Z6879 u108 108),Z811,Z811⟩,(R u102 Z1899 102),(R u126 Z3303 126),(R (R Z5632 u50 50) u114 114)⟩,⟨⟨(R u86 Z1116 86),(R Z7388 u108 108),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u99 Z2233 99),Z3563,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z7474,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2261,Z3619⟩,⟨⟨(R u1 Z398 1),(R (R Z6410 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),(R (R Z7746 u28 28) u92 92),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2547 121),(R (R Z4822 u53 53) u117 117)⟩,⟨⟨(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R Z6692 u108 108),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z675 u10 10) 14) u30 30) u46 46)⟩,(R u102 Z1749 102),(R u126 (R u121 Z2997 121) 126),Z5429⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z7032 u108 108),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,(R u99 (R u71 Z2010 71) 99),Z3373,(R (R Z5687 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6192,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z7553 u108 108),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,(R u126 (R u102 Z2382 102) 126),Z3715⟩,⟨⟨(R u74 Z486 74),Z6484,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1581,(R (R Z7768 u28 28) u92 92),Z1581,Z1581⟩,(R u56 Z2671 56),Z4869⟩,⟨⟨(R u71 Z739 71),(R Z6775 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u99 (R Z1817 u67 67) 99),Z3071,Z5509⟩,⟨⟨(R u84 Z1000 84),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u102 Z2067 102),Z3437,(R (R Z5777 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6270,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7620,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2431,Z3760⟩,⟨⟨Z526,(R (R Z6546 u28 28) u92 92),Z526,Z526⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2877 u117 117) u127 127),Z5325⟩,⟨⟨Z790,(R (R Z6845 u28 28) u92 92),Z790,Z790⟩,(R u99 Z1850 99),(R u126 Z3200 126),(R (R Z5572 u50 50) u114 114)⟩,⟨⟨(R (R (R Z1047 u5 5) u22 22) u53 53),Z7327,(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R (R Z1047 u5 5) u22 22) u53 53)⟩,Z2131,Z3501,(R (R (R (R Z5824 u50 50) u53 53) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6338,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u92 92),(R Z7708 u108 108),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3868⟩,⟨⟨Z577,Z6596,Z577,Z577⟩,(R u1 Z1666 1),(R u121 Z2950 121),(R (R Z5376 u50 50) u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z6928 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u102 Z1954 102),Z3318,(R (R Z5638 u50 50) u114 114)⟩,⟨⟨(R (R u86 Z1126 86) u118 118),(R (R Z7413 u28 28) u92 92),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,Z2245,Z3570,Z5984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21903 ok21903)
