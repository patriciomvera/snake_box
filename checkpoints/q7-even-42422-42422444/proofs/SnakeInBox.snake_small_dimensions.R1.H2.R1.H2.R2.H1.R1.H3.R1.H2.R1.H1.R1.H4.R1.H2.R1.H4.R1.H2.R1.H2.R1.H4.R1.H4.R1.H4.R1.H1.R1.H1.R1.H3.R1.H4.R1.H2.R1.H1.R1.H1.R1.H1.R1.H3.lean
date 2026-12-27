import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41483 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227941) (lf 130851279847436) (lf 155653)) (node (lf 12819095703) (lf 864774695634042904) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 131953475846196) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1130494775330652172) (lf 6913024067) (lf 6913024067))) (node (node (lf 9740205143287027277830) (lf 3244363) (lf 91269531746326) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 8634112137980363456536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 12885426234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407546245347) (lf 16442982432) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1204243) (lf 3408255) (lf 7453232293481722200100) (lf 1204243)) (node (lf 1433647) (lf 13422362652) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 1053947874377547840) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 1103512762401538096) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 119856096297018) (lf 7305793455477668479024) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 8855301941074556616748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438467608) (lf 9150666042126304673878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249018097) (lf 6272631650169745866760) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204359) (lf 3440941) (lf 7231817312605183361044) (lf 1204359)) (node (lf 123708011454623) (lf 819738698957897752) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 963870381587251254) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 1103473178103300116) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 7453340372176197894166) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 1008900880973791260) (lf 1450151) (lf 1450151)) (node (lf 14564270279) (lf 15435874362) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 1103486373316771876) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 963853892201398296) (lf 7453376408669798318116) (lf 14161240211)) (node (lf 12819226795) (lf 1026938369496236060) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069697294480) (lf 8855473093253559795784) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 119307817394313) (lf 1080973870792310856) (lf 111063962566726) (lf 119307817394313)) (node (lf 65424633159703) (lf 8486484153190006341676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454455960) (lf 8855473106447699329120) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326211) (lf 130851011411976) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 93468420816916) (lf 2483134469)) (node (lf 11476967587) (lf 8855301930079440338968) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 109963377180726) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1130500273559961622) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187979) (lf 3359083) (lf 7305649328194964455450) (lf 1187979)) (node (lf 129204361732267) (lf 1116991671687872540) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979639883) (lf 1080990361923141690) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 1103489671985922086) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 810731505810817156) (lf 1105948) (lf 7969849215037097885734) (lf 810731505810817156)) (node (lf 91882494649641645491191824) (lf 1053968763756265500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 128657491050586) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 138001997611078) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 16107044875) (lf 8781541996272953114686) (lf 120407194820755)) (node (lf 32439015923739) (lf 7084369478396991160372) (lf 32439015923739) (lf 32439015923739)) (node (lf 794653) (lf 1130484879457419272) (lf 794653) (lf 794653)) (node (lf 3260685) (lf 6493929530858903093260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7969903248337021779988) (lf 1105927)) (node (lf 12148056227) (lf 8265105198911463276568) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 8486466144289054965814) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 16442933274) (lf 2040039) (lf 2040039))) (node (node (lf 1140957193) (lf 3359091) (lf 972862188216320026) (lf 1140957193)) (node (lf 1351106279510409228) (lf 119852807700508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1941707) (lf 131954281152576) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 1103500667370799146) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 900818886352863239) (lf 7969849217236121141290) (lf 118209782161559)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 972895731106496662) (lf 131956831289446) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105595) (lf 6493884492663606050824) (lf 2105595) (lf 2105595))) (node (node (lf 1302559) (lf 1035947770123173978) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 1053941275965210676) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424395685918) (lf 1103489669972656136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7969849200743446724620) (lf 155659)) (node (lf 53328528793629) (lf 1026904284635299864) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421873) (lf 963869284760207412) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 16845471756) (lf 15772459235) (lf 15772459235))) (node (node (lf 10268844169) (lf 3195219) (lf 96767089967126) (lf 10268844169)) (node (lf 11745419427) (lf 9150638986443679940632) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 1080969471201902650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411765419) (lf 1130511269347491872) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 3539327) (lf 7969786163542802956324) (lf 1812127763)) (node (lf 7449485359) (lf 109959619084316) (lf 7449485359) (lf 7449485359)) (node (lf 1843407) (lf 119860189937736) (lf 1843407) (lf 1843407)) (node (lf 2007267) (lf 16443277380) (lf 2007267) (lf 2007267))) (node (node (lf 10330573015638421454868) (lf 12886007872) (lf 972874282844225584) (lf 10330573015638421454868)) (node (lf 99517816152213) (lf 8633977040986658373676) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 9150593986731289870426) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952513) (lf 7453232278088559411208) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3211569) (lf 693635712783958036) (lf 1335435)) (node (lf 864779649745617040) (lf 8412535036313332006936) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5033746499) (lf 1053942375476838454) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 16442884116) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3514795) (lf 7453376400973216923670) (lf 11611021453)) (node (lf 1351817) (lf 94566456066076) (lf 1351817) (lf 1351817)) (node (lf 119310502125705) (lf 1032250) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1103490771363348516) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 1053925885017407512) (lf 7453250308979743342630) (lf 29138736029715)) (node (lf 16040583343) (lf 1117012562409111580) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1080973870188331080) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 138001460740158) (lf 2007221) (lf 2007221))) (node (node (lf 972861642219094152) (lf 14362001419) (lf 118760812511306) (lf 972861642219094152)) (node (lf 11437512780695877238806) (lf 8634103141776224976940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 1053967665586847844) (lf 6107586635) (lf 6107586635)) (node (lf 3514795) (lf 8781505937789120135176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 107762072190996) (lf 4630814725)) (node (lf 12013887651) (lf 8265042148516679974936) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715013) (lf 9150485880549023481910) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 1130511268676403222) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695889) (lf 3539307) (lf 7305676349792728727578) (lf 1695889)) (node (lf 8633859947400709554314) (lf 900819985864507420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328519692063694858) (lf 128651317035066) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110620845065368920025317422) (lf 1130514568285077542) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 123154631229468) (lf 7969903258232626429990) (lf 47832447000599)) (node (lf 12953460911) (lf 128651317035036) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 125359358771296) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1130522267282505802) (lf 16577781943) (lf 16577781943))) (node (node (lf 119857170497674) (lf 16644137080) (lf 972881979425620030) (lf 119857170497674)) (node (lf 1414162721943142426) (lf 8043600170231632674868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1103472077786349576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 5903651734897633214476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3162439) (lf 8781623037976501747732) (lf 581639)) (node (lf 15369347237) (lf 9150548914451132366872) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 8486484158687564480566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 1103490770692259866) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 3375481) (lf 104464342564896) (lf 3288473609)) (node (lf 95119232770189) (lf 131948912001052) (lf 95119232770189) (lf 95119232770189)) (node (lf 1613965) (lf 8486484164185122619456) (lf 1613965) (lf 1613965)) (node (lf 1974511) (lf 16443113520) (lf 1974511) (lf 1974511))) (node (node (lf 6715326495144419672198) (lf 1116991672695062580) (lf 8781623050071129653290) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 819749698637578284) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 136355146301546) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105581) (lf 5903624711100845686792) (lf 2105581) (lf 2105581))) (node (node (lf 6375612447) (lf 1053962168901124186) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 105565196386356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510338081) (lf 1130514566271811592) (lf 6510338081) (lf 6510338081)) (node (lf 3424537) (lf 93467883945996) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 972854491634925580) (lf 548883)) (node (lf 53330676293661) (lf 94568200896536) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 981883683269722164) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 1130512367516958732) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3490135) (lf 104463671476246) (lf 221195)) (node (lf 15503581351) (lf 810742494416699420) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 981894675969933370) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224435015574619766954) (lf 137999447474208) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10134659219) (lf 83572212072472) (lf 118758262374436) (lf 10134659219)) (node (lf 4228243495) (lf 15301640220) (lf 4228243495) (lf 4228243495)) (node (lf 1843401) (lf 128656283091016) (lf 1843401) (lf 1843401)) (node (lf 2023651) (lf 16845979722) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 1053947873035026439) (lf 111063425695806) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 123156845821996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930377) (lf 8855473103149164445786) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 7969759126551875895304) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7305631310497920057364) (lf 1597603)) (node (lf 8265006124671624741008) (lf 963853888912834584) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13356277955) (lf 7379562420672666271798) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1130534358286712852) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 139271) (lf 3457381) (lf 909809594409762838) (lf 139271)) (node (lf 58827831877675) (lf 900818886352863260) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 1035947767908483130) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929839) (lf 1103500666968145956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182728842672787832836) (lf 94560953008139) (lf 104464745218086) (lf 10182728842672787832836)) (node (lf 62126769446959) (lf 1053965465221333020) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 126458199326806) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 1103500669115629636) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 15033491552) (lf 130856380121176) (lf 32437673631771)) (node (lf 135802505322647) (lf 9150620983040286703660) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 9932881940) (lf 13221568645)) (node (lf 55528357404707) (lf 123155503644696) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 123157516910646) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 1130522263792844822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 3309935) (lf 111061009776666) (lf 1302663)) (node (lf 1417261) (lf 1026920777309929500) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 8633977051981774651456) (lf 14698504387) (lf 14698504387)) (node (lf 131407411994831) (lf 1130534359494672422) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546404981246148614) (lf 136348502523932) (lf 7969786166841337839658) (lf 84023517546404981246148614)) (node (lf 16174686381) (lf 810742494819418156) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 136354475212896) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161176) (lf 1103512765085892696) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830107) (lf 1138814) (lf 8781560015069509140550) (lf 2214830107)) (node (lf 105565801316524) (lf 819754096684089396) (lf 105565801316524) (lf 105565801316524)) (node (lf 69825364451415) (lf 1103475376321282056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3293511) (lf 7305604289999667413014) (lf 1630343)) (node (lf 125906229502117) (lf 8412724187497681911832) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 1008906380545622070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040009) (lf 137999044821018) (lf 2040009) (lf 2040009))) (node (node (lf 11879456909) (lf 3473785) (lf 118757993938976) (lf 11879456909)) (node (lf 103915460010125) (lf 12885426204) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 8634085138372831739968) (lf 5302214727) (lf 5302214727)) (node (lf 16175177905) (lf 1103489672657010736) (lf 16175177905) (lf 16175177905))) (node (node (lf 7896026205551422750854) (lf 12214919222) (lf 111062486171696) (lf 7896026205551422750854)) (node (lf 12148170915) (lf 981879282807029804) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 16644030584) (lf 53332287348761) (lf 53332287348761)) (node (lf 1941693) (lf 82472499068936) (lf 1941693) (lf 1941693))) (node (node (lf 4228112407) (lf 1053968763756265479) (lf 4228112407) (lf 4228112407)) (node (lf 864796144030826654) (lf 8486403092794760036404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101272225) (lf 137997836861448) (lf 15101272225) (lf 15101272225)) (node (lf 3244315) (lf 7305703363693911605260) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 7969669061156398088212) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 6715425574329711493144) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231151776) (lf 1035926878798266420) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8634112179769926238370) (lf 1130534357749841932) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 3178845) (lf 118757322850326) (lf 1269899)) (node (lf 11879637157) (lf 900814488306286620) (lf 11879637157) (lf 11879637157)) (node (lf 1477229061188665352) (lf 14362001466) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1941739) (lf 1103478676735262756) (lf 1941739) (lf 1941739))) (node (node (lf 10403111059) (lf 10200743943) (lf 7453340379872779288612) (lf 10403111059)) (node (lf 11879702695) (lf 16643981340) (lf 11879702695) (lf 11879702695)) (node (lf 1974417) (lf 8265105225299742343240) (lf 1974417) (lf 1974417)) (node (lf 2056403) (lf 2056286) (lf 2056403) (lf 2056403))) (node (node (lf 119307280507017) (lf 1026930675532202056) (lf 111063828348996) (lf 119307280507017)) (node (lf 34638307680295) (lf 131952938975276) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008925627905540248) (lf 1053962168028708954) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3252619) (lf 108860778528776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 738671709057744916) (lf 1409359877)) (node (lf 2885984291) (lf 105563317338136) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8265006136212335362102) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1130493676490096662) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 253963) (lf 3408231) (lf 7010483408616565243930) (lf 253963)) (node (lf 90068884478223274941366282) (lf 1008905279020367900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 123153758814266) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574799) (lf 1130500274633703462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 98965375057948) (lf 118758396592166) (lf 99516071190661)) (node (lf 62126769446929) (lf 1035953265466703900) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 14362329174) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 15435874311) (lf 8781532989073698357310) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 9150666019036560490540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 137453651968154) (lf 1117021358905032810) (lf 137453651968154) (lf 137453651968154)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 882786897133862932) (lf 11074183301)) (node (lf 55528894275589) (lf 131951596797976) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 131953610063926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504023753) (lf 1130493676758532122) (lf 15504023753) (lf 15504023753))) (node (node (lf 1695903) (lf 3441009) (lf 7969849208440028119066) (lf 1695903)) (node (lf 26941055082509) (lf 100064014286876) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 123158187999296) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1130507971483648042) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615582834835) (lf 1035922481624170540) (lf 111062083518506) (lf 100615582834835)) (node (lf 16174817457) (lf 810742499382820908) (lf 16174817457) (lf 16174817457)) (node (lf 135804250415255) (lf 131956697071716) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 5682227753418909384712) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888187405) (lf 1035945571368353878) (lf 1071975465952723032) (lf 18143888187405)) (node (lf 69823350956091) (lf 963869282075623476) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418591) (lf 16442785800) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277077) (lf 7231844329804901122060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 6272631657866327261206) (lf 9739988966106397196292)) (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1053942376819408950) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 1130494776672829472) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187977) (lf 3219847) (lf 7969849211738563002400) (lf 1187977)) (node (lf 8707655931444491223180) (lf 1053947873035026460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 8634112159970596012096) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130514568956166192) (lf 974947) (lf 974947))) (node (node (lf 48929945346069) (lf 100064014286859) (lf 7231979457584931782704) (lf 48929945346069)) (node (lf 1482805) (lf 94566456180780) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 9150593984532266614870) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 84671522357256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 136348771008632) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 123157382692916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 108861046964236) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 7231979437793722482700) (lf 286725)) (node (lf 855771900802187414) (lf 900803493189877784) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926223028256) (lf 136351522422836) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 1130496974353940492) (lf 6913024035) (lf 6913024035))) (node (node (lf 9731907717) (lf 3260747) (lf 6494019608349008805910) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 9150620972045170425880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 981890277923356730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900334283) (lf 16845635616) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1543675923) (lf 3441023) (lf 7969759141945038684196) (lf 1543675923)) (node (lf 3288719403) (lf 1008916274136809500) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 1080969472141819968) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 1130534360165761072) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233365) (lf 126452897726522) (lf 7453376415266868084784) (lf 48930482233365)) (node (lf 169328347742228) (lf 864785694911365164) (lf 169328347742228) (lf 169328347742228)) (node (lf 12691900407449987498008) (lf 1080981566769725526) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249018081) (lf 6493992579054663139336) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3457325) (lf 7305604288900155785236) (lf 1335431)) (node (lf 106113677861009) (lf 7084369463003828371480) (lf 106113677861009) (lf 106113677861009)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887580933094851559428) (lf 3277151) (lf 7969849206241004863510) (lf 9887580933094851559428)) (node (lf 1368201) (lf 1035922479140667420) (lf 1368201) (lf 1368201)) (node (lf 1646791) (lf 15704342586) (lf 1646791) (lf 1646791)) (node (lf 1941733) (lf 1130507971080994852) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 981868290710913048) (lf 7969903257133114802212) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 1008926169741606940) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1035937873914544200) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1130512370872401982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 720660063086346376) (lf 109960223506504) (lf 118760544075846) (lf 720660063086346376)) (node (lf 11437260579116744491030) (lf 8634058105779951190060) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 1035951068054077536) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7231979435594699227144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 7969759133148945661972) (lf 4630618117)) (node (lf 12013838499) (lf 864774699795087384) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8043681236124437119030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 16442900502) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187975) (lf 3391851) (lf 91269800181786) (lf 1187975)) (node (lf 129204227498147) (lf 98964502642716) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979607107) (lf 126452293746746) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130511269750145062) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 98966046916740) (lf 229387) (lf 8781505954281794551846) (lf 98966046916740)) (node (lf 11216124835161333678096) (lf 1080990361923141660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 131956025983066) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1103512763877933126) (lf 16712130775) (lf 16712130775))) (node (node (lf 86871821664394) (lf 16643981319) (lf 7969903271426765963326) (lf 86871821664394)) (node (lf 1414164371814629418) (lf 7379517383576880857140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 191321466421276) (lf 1130485978969063432) (lf 191321466421276) (lf 191321466421276)) (node (lf 3293453) (lf 82472767504396) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3178821) (lf 909808494898135060) (lf 73735)) (node (lf 15369281699) (lf 8412679151501408124952) (lf 15369281699) (lf 15369281699)) (node (lf 47834057990211) (lf 9150548930943806783542) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892553) (lf 16845586458) (lf 1892553) (lf 1892553))) (node (node (lf 2214731789) (lf 3391859) (lf 8781623041275036631066) (lf 2214731789)) (node (lf 97318390292645) (lf 123151745237020) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663117) (lf 136352327729216) (lf 1663117) (lf 1663117)) (node (lf 24696987758) (lf 1130522265135022122) (lf 24696987758) (lf 24696987758))) (node (node (lf 100615985488019) (lf 12080701492) (lf 8781505956480817807402) (lf 100615985488019)) (node (lf 3959857203) (lf 8264961094718503436332) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068054) (lf 136354877866086) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056429) (lf 76974940848136) (lf 2056429) (lf 2056429))) (node (node (lf 2214846491) (lf 1035947770391609434) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 1080962874132086836) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 1103490769484300296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 7969732107153134878732) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 8781505939988143390732) (lf 286731)) (node (lf 35736342749209) (lf 1053925882802176024) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 8265123228703135580212) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369789635) (lf 1130507969470382092) (lf 15369789635) (lf 15369789635))) (node (node (lf 13490135177) (lf 3277139) (lf 7305703369191469744150) (lf 13490135177)) (node (lf 12282290339) (lf 1053925884144992280) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 1116998268757737530) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498250) (lf 1130512368859136032) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3422740499) (lf 83571943604235) (lf 104464611000356) (lf 3422740499)) (node (lf 3154468903) (lf 14362001436) (lf 3154468903) (lf 3154468903)) (node (lf 1974479) (lf 123158724870216) (lf 1974479) (lf 1974479)) (node (lf 2007251) (lf 16443293766) (lf 2007251) (lf 2007251))) (node (node (lf 10330573011789929414664) (lf 12885426187) (lf 8781623053369664536624) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 900814491930394668) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509721) (lf 8634103167064992415834) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248821441) (lf 7969741112153366380552) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3244337) (lf 87970862596116) (lf 1597579)) (node (lf 1008894837821472912) (lf 819738703521300504) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5570617411) (lf 1080963973643714614) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 16845537300) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11610988677) (lf 3375461) (lf 7969885235038023893014) (lf 11610988677)) (node (lf 1450121) (lf 819754091852234780) (lf 1450121) (lf 1450121)) (node (lf 13490512009) (lf 981902372551442490) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 1130512369127571492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004465171) (lf 1080947482513244184) (lf 96768163708966) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 119855223881756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 119861129461846) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1130534361105285182) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134344) (lf 14362435670) (lf 13556760650) (lf 972865490711134344)) (node (lf 11437512784544503480342) (lf 1026915281496997932) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107586587) (lf 1080989263351119972) (lf 6107586587) (lf 6107586587)) (node (lf 3547567) (lf 7453367386077380771848) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3162431) (lf 108861583835156) (lf 9463472261)) (node (lf 15235113123) (lf 900803496814116888) (lf 15235113123) (lf 15235113123)) (node (lf 1459205866317692932) (lf 900819989488533558) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 3162479) (lf 7453250302382673575962) (lf 1302667)) (node (lf 1053937981860438154) (lf 12214255644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99740291233317385788735498) (lf 136347898544186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 1103500667102363686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447049751) (lf 125353654517788) (lf 909818390502785062) (lf 47832447049751)) (node (lf 16174686383) (lf 131949851967516) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151174) (lf 126458870415456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 138002266046538) (lf 16577650871) (lf 16577650871))) (node (node (lf 981871590588432522) (lf 1032199) (lf 8781623061066245931070) (lf 981871590588432522)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 84671790792716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3211591) (lf 5903651740395191353366) (lf 1122439)) (node (lf 12148056197) (lf 963853891597418520) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 8855419040162426601526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 1130512368456482842) (lf 1876169) (lf 1876169))) (node (node (lf 3288604689) (lf 3408249) (lf 107762877497376) (lf 3288604689)) (node (lf 103915460059277) (lf 136347495383068) (lf 103915460059277) (lf 103915460059277)) (node (lf 1941645) (lf 8634058116775067467840) (lf 1941645) (lf 1941645)) (node (lf 16175194289) (lf 16845766704) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 98964502642695) (lf 104465416306736) (lf 7895918115861830975622)) (node (lf 3691405347) (lf 864785690750566444) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 15704506474) (lf 1777753) (lf 1777753)) (node (lf 2105533) (lf 81372987424776) (lf 2105533) (lf 2105533))) (node (node (lf 2080595991) (lf 119855828156506) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 8043645206227906461748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1103500665089097736) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490073) (lf 7969759128750899150860) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 8781623033578455236620) (lf 548899)) (node (lf 35736342700049) (lf 7895981166252251250712) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 9150593965840568942644) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130514566540247052) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3178841) (lf 107762206408726) (lf 352267)) (node (lf 15503646887) (lf 819749693805658140) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 1035937872303685690) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 1130534359092019232) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403094675) (lf 810731504870522904) (lf 11006623780) (lf 10403094675)) (node (lf 7449468967) (lf 15435874332) (lf 7449468967) (lf 7449468967)) (node (lf 1974473) (lf 131954818023496) (lf 1974473) (lf 1974473)) (node (lf 2023635) (lf 16443441240) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507029) (lf 105561572507659) (lf 118760007204926) (lf 119307280507029)) (node (lf 9002857884217955877012) (lf 125355869110316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622395033) (lf 1035947769519194202) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195139) (lf 96766150443016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7453205263087864905748) (lf 7158066364012550996100)) (node (lf 1008911880453030032) (lf 1053925882802421784) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13624713411) (lf 105565330604086) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 1130488178931875862) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 253969) (lf 3506533) (lf 8781559988681230073878) (lf 253969)) (node (lf 58827831894059) (lf 12080021532) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564270277) (lf 1053962166686400570) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574823) (lf 137999715909668) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182836929063844724740) (lf 94567328481308) (lf 107763280150566) (lf 10182836929063844724740)) (node (lf 35737416605713) (lf 1080987063388209180) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 1130522266879852612) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 15033524320) (lf 15972810846) (lf 50031738724379)) (node (lf 855784546461073558) (lf 1035922480751755308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 50033349713947) (lf 1117019159881777254) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 81373255860236) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 130851816718356) (lf 10000375941)) (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 125356540198966) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 137998776385558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 3342703) (lf 118757591285786) (lf 1433735)) (node (lf 26941055131685) (lf 1035927976698888220) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246211) (lf 900825487046672448) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994799) (lf 1130500274902138922) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 136348770959388) (lf 104465013653546) (lf 84023517546408279848181766)) (node (lf 132504104607917) (lf 7379508371979579588652) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 15033417824) (lf 119311441748119) (lf 119311441748119)) (node (lf 25233924214) (lf 1130534362850115672) (lf 25233924214) (lf 25233924214))) (node (node (lf 15944730714125) (lf 981902375571374166) (lf 972888576495386698) (lf 15944730714125)) (node (lf 1564735) (lf 864790088797077556) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1130496974085505032) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 7453178237092054122508) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3342663) (lf 87970996813846) (lf 1122313)) (node (lf 125905692565637) (lf 8486511163792654336024) (lf 125905692565637) (lf 125905692565637)) (node (lf 113812943986883) (lf 1026920779055136822) (lf 113812943986883) (lf 113812943986883)) (node (lf 1117024664420122824) (lf 1130534358689366042) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1187981) (lf 3506553) (lf 10738188320) (lf 1187981)) (node (lf 130303739076749) (lf 1008911876090232860) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1008911878103760960) (lf 6375989323) (lf 6375989323)) (node (lf 2105585) (lf 1130511270421233712) (lf 2105585) (lf 2105585))) (node (node (lf 1253401) (lf 12214255627) (lf 118759067680816) (lf 1253401)) (node (lf 12148170899) (lf 1035922479140782124) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 8634058128869695373398) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058959936815292) (lf 7453160220494521352200) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 6375596055) (lf 1080992560946429959) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550638) (lf 900818889976905780) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821409) (lf 1103512759717183496) (lf 17248821409) (lf 17248821409)) (node (lf 3277083) (lf 7969786150348663422988) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 675621314274443284) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 810731499703140376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 1080962875072053300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3195229) (lf 10067099670) (lf 1400971)) (node (lf 11208532105) (lf 11543085084) (lf 11208532105) (lf 11208532105)) (node (lf 1477229061188648968) (lf 14630469690) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15906726061) (lf 1130500274499485732) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 10201653272) (lf 7969849213937586257956) (lf 12013723795)) (node (lf 12819243183) (lf 1032220) (lf 12819243183) (lf 12819243183)) (node (lf 16175079625) (lf 8486466154184659615816) (lf 16175079625) (lf 16175079625)) (node (lf 2056371) (lf 16443621486) (lf 2056371) (lf 2056371))) (node (node (lf 88520954912905) (lf 1035937874518523976) (lf 118760409858116) (lf 88520954912905)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 1080983765792981082) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260675) (lf 111059801817096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 91269397528596) (lf 2483101701)) (node (lf 2886000675) (lf 7896071238244798824472) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8412580088802280210486) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1130494776001740822) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385031) (lf 3424615) (lf 7231844337501482516506) (lf 385031)) (node (lf 90068884532267570048622602) (lf 1026919677798285340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646729) (lf 1053967664244621370) (lf 1646729) (lf 1646729)) (node (lf 69826572574767) (lf 16443031590) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810731505810817156) (lf 100059182235655) (lf 11140841510) (lf 810731505810817156)) (node (lf 11215908654132681342992) (lf 1053967664244621340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981902380672499858) (lf 123159932829786) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798679) (lf 1103492972668338246) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 7453376422963449479230) (lf 85232590831888008332066826)) (node (lf 1107989974220062870) (lf 1080958477025542188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1126020317460381850) (lf 1117024657439916144) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178765) (lf 666609716973174796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7453376399873705295892) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 136349643374616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1130494776270176282) (lf 1892581) (lf 1892581))) (node (node (lf 1695919) (lf 3457393) (lf 7305793443383040573466) (lf 1695919)) (node (lf 1351106279510458404) (lf 105557411708956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 125357211287616) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913600174) (lf 1130511270018580522) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118207768879251) (lf 1053936880133685292) (lf 118758665027626) (lf 118207768879251)) (node (lf 16174686353) (lf 819749694074175532) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 136354743648356) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 5903588682303826657288) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214830101) (lf 1080981567373705302) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 981883680853540916) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 16845438984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760533807327459983364) (lf 3490121) (lf 6493992586751244533782) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 1008889887871205400) (lf 56628540137507) (lf 56628540137507)) (node (lf 118211393151171) (lf 1080963974583681078) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098570) (lf 1130496975696117792) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879587985) (lf 3416479) (lf 7453376406470775062560) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 1080969471201902620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 8855473088855513284672) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1103500667773452336) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 105557411708939) (lf 7453340386469849055280) (lf 18143619768329)) (node (lf 29140480991253) (lf 7379562415175108132908) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287234073) (lf 1026938371241181270) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 7453178234893030866952) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819112095) (lf 774702701744455704) (lf 12819112095) (lf 12819112095)) (node (lf 105015575691422) (lf 125356405981236) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130491476795719692) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 111060070252556) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7305766414088694906892) (lf 548869)) (node (lf 1318945) (lf 10200776728) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 12080627764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459523) (lf 1130500272888872972) (lf 7181459523) (lf 7181459523))) (node (node (lf 10268778629) (lf 3293515) (lf 93468555034646) (lf 10268778629)) (node (lf 10847144912193109417990) (lf 1035911485635477528) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466154191170060422) (lf 1026926274868150330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411962059) (lf 1130507970812559392) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 3473791) (lf 7010555471708161441828) (lf 1812111379)) (node (lf 3288719399) (lf 1035937872303685660) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 1116998269160849472) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 16443228222) (lf 2023669) (lf 2023669))) (node (node (lf 48929945329673) (lf 128652189450298) (lf 7969903263730184568880) (lf 48929945329673)) (node (lf 103915996995749) (lf 109962706092076) (lf 103915996995749) (lf 103915996995749)) (node (lf 103972048137830297584074776) (lf 1117010363788755030) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249018049) (lf 90169080578056) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3522861) (lf 7453178241490100633620) (lf 1597575)) (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 1103478675661520916) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 855766398881218582) (lf 9887652990688889487364)) (node (lf 11879620745) (lf 1053936877918584860) (lf 11879620745) (lf 11879620745)) (node (lf 13490512009) (lf 16107044922) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 1103489671851704356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 1026904287253135384) (lf 972867685774458916) (lf 1220629)) (node (lf 12819226791) (lf 1035947767908483100) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8855491107652069310536) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 7969714099905612644488) (lf 14362001415) (lf 13288325190) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 981879285223211052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087627) (lf 1080987064327864416) (lf 6376087627) (lf 6376087627)) (node (lf 3449251) (lf 7305766411889671651336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 96766955749396) (lf 2483200005)) (node (lf 15235063971) (lf 109961363914776) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8486403093894271664182) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 16845553686) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 3441003) (lf 7305658335394219212826) (lf 1302673)) (node (lf 129204361715875) (lf 100059450884124) (lf 129204361715875) (lf 129204361715875)) (node (lf 12175256455500754599946) (lf 1080992560946430010) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438324271) (lf 1103490771497566246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 98966248267908) (lf 1138716) (lf 7453376409769309945894) (lf 98966248267908)) (node (lf 11879702701) (lf 126452293746716) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 136354072559706) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590588432522) (lf 16644104312) (lf 909831584642318398) (lf 981871590588432522)) (node (lf 1414164371814629402) (lf 100067638165556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130488177992351752) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 7305586270103599759372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3195205) (lf 8781559987581718446100) (lf 188423)) (node (lf 125906229436579) (lf 8634040080386325397528) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151012419) (lf 963870384271835190) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175112393) (lf 1130507970409906202) (lf 16175112393) (lf 16175112393))) (node (node (lf 3288473613) (lf 3424627) (lf 91270202834976) (lf 3288473613)) (node (lf 103915728511147) (lf 125351036928028) (lf 103915728511147) (lf 103915728511147)) (node (lf 13624713357) (lf 12885934144) (lf 13624713357) (lf 13624713357)) (node (lf 202317723713584) (lf 138000118562858) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 118209782145171) (lf 12080021515) (lf 7969903260431649685546) (lf 118209782145171)) (node (lf 3557187619) (lf 8633895976193365557292) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 15436071014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056381) (lf 7453115184498247565320) (lf 2056381) (lf 2056381))) (node (node (lf 2214846487) (lf 1053962166686400519) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 98964502691892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 1130512367248523272) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 91268860657676) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 7453367388276404027404) (lf 548875)) (node (lf 35736342732825) (lf 1080947480969052184) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 8412697181293080428596) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1103489670241091596) (lf 15369789603) (lf 15369789603))) (node (node (lf 7379382255801213173892) (lf 3342675) (lf 7453277321781414592534) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 9150666008041444212760) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 105561572507706) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498218) (lf 1130514567882424352) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5570224147) (lf 117656804573195) (lf 107763145932836) (lf 5570224147)) (node (lf 4228243499) (lf 14630469660) (lf 4228243499) (lf 4228243499)) (node (lf 15101190345) (lf 125357748158536) (lf 15101190345) (lf 15101190345)) (node (lf 2007219) (lf 16845946950) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454856) (lf 963875882433953856) (lf 107764890763326) (lf 10330573015638421454856)) (node (lf 1098981675319574692) (lf 117659287601196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441666201) (lf 9150612001129799385178) (lf 119311441666201) (lf 119311441666201)) (node (lf 1157561459784024256) (lf 6494019600652427411464) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1335443) (lf 3309873) (lf 7010483405318030360596) (lf 1335443)) (node (lf 1008911880453079192) (lf 864774695634288664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6644359235) (lf 1116992771199549494) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1130507970007253012) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3391845) (lf 891795195900248086) (lf 774698310208405636)) (node (lf 96768164659336) (lf 98959939239964) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564270277) (lf 117656200593466) (lf 14564270277) (lf 14564270277)) (node (lf 69826572574827) (lf 1103492970386636836) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004497941) (lf 1116976279532273688) (lf 7305703377987562766374) (lf 29139004497941)) (node (lf 1450033) (lf 1026943867054456860) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 123159664394326) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 1103490773510832196) (lf 8523817079) (lf 8523817079))) (node (node (lf 972865490711117960) (lf 14630838362) (lf 130855440597066) (lf 972865490711117960)) (node (lf 105015642841239) (lf 8634112148975479734316) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107521051) (lf 9150639029324633423974) (lf 6107521051) (lf 6107521051)) (node (lf 3383707) (lf 7453376393276635529224) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3211583) (lf 111060607123476) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 117657945423896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 117659958689846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 1130512368188047382) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3244399) (lf 7453277323980437848090) (lf 1433739)) (node (lf 1053936882281627786) (lf 981884780365135900) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698537163) (lf 109964048269376) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090855) (lf 1130522264866586662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 126453166161948) (lf 7010555475006696325162) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 136347898544156) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 128657893703776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236565) (lf 1106046) (lf 7453376426261984362564) (lf 18143888236565)) (node (lf 12953559213) (lf 8412535051706494795828) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 1103473177297993736) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3227975) (lf 84672461881366) (lf 1237127)) (node (lf 15369412773) (lf 8265123213309972791320) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 981884782781349942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040049) (lf 1130514567479771162) (lf 2040049) (lf 2040049))) (node (node (lf 9731940489) (lf 3424633) (lf 108862389141536) (lf 9731940489)) (node (lf 97318390243469) (lf 8456192028) (lf 97318390243469) (lf 97318390243469)) (node (lf 129755929673868) (lf 981890280339488832) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194289) (lf 1103486374122078256) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026202252887867526) (lf 864791188308672523) (lf 107763951239216) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 900814488306401324) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348809) (lf 136355548954736) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007277) (lf 7453151213295266594824) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 119856096591962) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 864790092957876276) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288929) (lf 1130522262853320712) (lf 6510288929) (lf 6510288929)) (node (lf 3162395) (lf 96766418878476) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 82473304375316) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8633850929201975492632) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305052832) (lf 1008905281033994292) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442819) (lf 1103500665357533196) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3277145) (lf 108861718052886) (lf 614411)) (node (lf 127005875298467) (lf 94561892663324) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477229061188665412) (lf 1117002666804314170) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16175177963) (lf 1130494776941264932) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 819738704125280280) (lf 130852890460196) (lf 12013707411)) (node (lf 7449600047) (lf 15704342556) (lf 7449600047) (lf 7449600047)) (node (lf 1974497) (lf 136352864600136) (lf 1974497) (lf 1974497)) (node (lf 2023603) (lf 16846094424) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 13422878792) (lf 130854635290686) (lf 88520954929289)) (node (lf 1098981675319459988) (lf 126455380754476) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 136904298930329) (lf 8855491117547673960538) (lf 136904298930329) (lf 136904298930329)) (node (lf 3219847) (lf 104462731952136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3473717) (lf 720657310548230164) (lf 1089541)) (node (lf 1335331) (lf 1116976278525132824) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 7896071254737473241142) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1130491477466808342) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 3539301) (lf 8781623039076013375510) (lf 385041)) (node (lf 58827831861283) (lf 963869282075574300) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490495625) (lf 119855223881786) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897103) (lf 1130534359360454692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182836931262867980292) (lf 98959536390151) (lf 108862791794726) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 1117015860944044060) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 138001863393348) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 15301640199) (lf 7305793463174249873470) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 8855491092258906521644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 137453652033738) (lf 9150666053121420951658) (lf 137453652033738) (lf 137453652033738)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 7453340371076686266388) (lf 11074117765)) (node (lf 55528894341157) (lf 126454038577176) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 126456051843126) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1130534358420930582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 3375473) (lf 10335535130) (lf 1695879)) (node (lf 26941055131661) (lf 1080963973643681820) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772377291) (lf 117660629778496) (lf 15772377291) (lf 15772377291)) (node (lf 1080995317913796814) (lf 16443064362) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517546408279781031942) (lf 9329164316) (lf 107763548586026) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 98967589650476) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 126459138850916) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161176) (lf 138004682096734) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946378261) (lf 1008923973335646294) (lf 8781623067663315697738) (lf 1946378261)) (node (lf 35738356244535) (lf 900818886352912436) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451359) (lf 1103478674856214536) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 87970325725196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13745036271621) (lf 3408201) (lf 7010483406417541988374) (lf 13745036271621)) (node (lf 125906229436549) (lf 8634085116382599184408) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497987) (lf 8855473083357955145782) (lf 118210990497987) (lf 118210990497987)) (node (lf 1925227) (lf 1103472079396962336) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 3539321) (lf 130852622024736) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 1026926274868150300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8855464081656258527296) (lf 7449731147) (lf 7449731147)) (node (lf 1974449) (lf 1103490772168654896) (lf 1974449) (lf 1974449))) (node (node (lf 18143619768341) (lf 963870384875814966) (lf 11811930160) (lf 18143619768341)) (node (lf 12282388643) (lf 1053936877918699564) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 9150566962934502342742) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826975227967) (lf 7969669054559328321544) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550622) (lf 117659824472116) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589619360) (lf 1130534357481406472) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326235) (lf 104463000387596) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 84672327663636) (lf 1335429)) (node (lf 106113677910169) (lf 98966247473176) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 900819985864540214) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 55531981545509) (lf 1130491477332590612) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1663115) (lf 3342685) (lf 130851950936086) (lf 1663115)) (node (lf 1368229) (lf 963864884028997660) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 15033172026) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 16443015204) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 10200743947) (lf 8781505953182282924068) (lf 14161207443)) (node (lf 16040468655) (lf 981902372551442460) (lf 16040468655) (lf 16040468655)) (node (lf 15101141137) (lf 981894678385999944) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 16846274670) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394325) (lf 1053952273028038728) (lf 13154107460) (lf 119307817394325)) (node (lf 34638307581975) (lf 11543756844) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1117012562812010586) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293443) (lf 118756383326216) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 7453232284685629177876) (lf 4630585349)) (node (lf 6644129827) (lf 8412580072309605793816) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 8633941017687197483062) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 1130496975025029142) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 3457383) (lf 7305631313796454940698) (lf 647199)) (node (lf 90068884532267569981440010) (lf 1035926877187244060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270217) (lf 125352782102586) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324327) (lf 16845684774) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83572884127876) (lf 3892543499) (lf 130853024677926) (lf 83572884127876)) (node (lf 11216124835161333678124) (lf 1080989262411497500) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 125358956118106) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1130514570432561222) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 15435874315) (lf 7969885257028256448574) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 1116987274044571692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1103458883646619656) (lf 794715) (lf 794715)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7969885233938512265236) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 10201579544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 12214845494) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712081639) (lf 1130496975293464602) (lf 16712081639) (lf 16712081639))) (node (node (lf 7600842271574581133446) (lf 3482023) (lf 7453376403172240179226) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 109955995090972) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 126456722931776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317645164718) (lf 1130512369530224682) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 100615985504407) (lf 1116987274916986924) (lf 130853293113386) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 7084369473998944649260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804116066455) (lf 15301853284) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 6051162634893771505672) (lf 2056427) (lf 2056427))) (node (node (lf 2214830093) (lf 1117010364392734806) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 1008905279020417076) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424664186910) (lf 1103486371437723656) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3211543) (lf 90169349013516) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 7453223278585886048278) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 8855464059666025971736) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1116992771602710582) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 1103478676466827296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1319057) (lf 3359103) (lf 909815091967901728) (lf 1319057)) (node (lf 8707709974640019669132) (lf 1116998268757737500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695947) (lf 1035933475868033088) (lf 1695947) (lf 1695947)) (node (lf 811091) (lf 1130522265537675312) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 475147) (lf 7969849220534656024624) (lf 48930482233367)) (node (lf 169328347856932) (lf 105564659515436) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769369) (lf 9150621006130030886998) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 87970057289736) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10671579287) (lf 810731499300290584) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 126455917625396) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 1103472078054785036) (lf 6778806339) (lf 6778806339)) (node (lf 3277089) (lf 118756651761676) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286727) (lf 3326245) (lf 7453340366678639755276) (lf 286727)) (node (lf 18144022470681) (lf 981868287690506264) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926222913568) (lf 8855401024664405458996) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 16442818572) (lf 15504023779) (lf 15504023779))) (node (node (lf 13490004101) (lf 3342667) (lf 7969759134248457289750) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 8855491081263790243864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 1053947873035026490) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411962027) (lf 1103489671583268896) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570207763) (lf 3506559) (lf 7305703376888051138596) (lf 5570207763)) (node (lf 4228259887) (lf 1053952271081603100) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 117661166649416) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 16845881406) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233353) (lf 136348770959418) (lf 909823888060923952) (lf 48930482233353)) (node (lf 103915996995733) (lf 8486403088396713525292) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 8486511200076538052698) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248952545) (lf 91268592222216) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3178801) (lf 7969687075554907602964) (lf 1204363)) (node (lf 123708011454609) (lf 7896026202248525037592) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570601027) (lf 1026920777309962294) (lf 5570601027) (lf 5570601027)) (node (lf 15369789637) (lf 1130500273425743892) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652997286160605194) (lf 3342687) (lf 7453367393773962166294) (lf 9887652997286160605194)) (node (lf 1450149) (lf 1080958476085461020) (lf 1450149) (lf 1450149)) (node (lf 14564270279) (lf 16643981370) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 1130511269615927332) (lf 1941677) (lf 1941677))) (node (node (lf 15944596496403) (lf 1035911486239457304) (lf 93469628776486) (lf 15944596496403)) (node (lf 16040452263) (lf 1053962166686400540) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1053952272424058952) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 1130522266477199422) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711134356) (lf 14362402902) (lf 130855172161606) (lf 972865490711134356)) (node (lf 11437512784544503578646) (lf 8486511174787770613804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087579) (lf 1117015861346893920) (lf 6376087579) (lf 6376087579)) (node (lf 3482023) (lf 7969849198544423469064) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 104463537258516) (lf 4630683653)) (node (lf 11476983971) (lf 7896107267041817853976) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 8633977046484216512566) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781959) (lf 1130507970141470742) (lf 16577781959) (lf 16577781959))) (node (node (lf 1433745) (lf 3457387) (lf 7453232287984164061210) (lf 1433745)) (node (lf 783720904639398026) (lf 864791188308672540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094792527882) (lf 1117021358502264890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826438291535) (lf 1130512369261789222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 119856096296988) (lf 8781541983078813581350) (lf 1237015)) (node (lf 132503030849709) (lf 1080992560946429980) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 14630764634) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1103500669518282826) (lf 16577781975) (lf 16577781975))) (node (node (lf 119857371897994) (lf 16643981323) (lf 8781560010671462629438) (lf 119857371897994)) (node (lf 1414164371814563866) (lf 7896026217641687826484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1130491476527284232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 7453160222693544607756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3342661) (lf 972858889681436692) (lf 319495)) (node (lf 12148121765) (lf 8855401009271242670104) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 8265123229802647207990) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974501) (lf 1130511268944838682) (lf 1974501) (lf 1974501))) (node (node (lf 2214731785) (lf 3252619) (lf 7453232291282698944544) (lf 2214731785)) (node (lf 97318390292621) (lf 128649974464540) (lf 97318390292621) (lf 97318390292621)) (node (lf 1941701) (lf 8486466149786613104704) (lf 1941701) (lf 1941701)) (node (lf 24696987696) (lf 1130534359763107882) (lf 24696987696) (lf 24696987696))) (node (node (lf 118209782210711) (lf 12080734260) (lf 972870984309342250) (lf 118209782210711)) (node (lf 3557187603) (lf 9150404810258172526636) (lf 3557187603) (lf 3557187603)) (node (lf 1108004270018969750) (lf 131957099724906) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105589) (lf 5682263782215928414216) (lf 2105589) (lf 2105589))) (node (node (lf 4228128799) (lf 1053962168632688730) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 7379562419573154644020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338137) (lf 1103492968507588616) (lf 6510338137) (lf 6510338137)) (node (lf 3408153) (lf 7453232280287582666764) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7453376395475658784780) (lf 286739)) (node (lf 53328528777241) (lf 83571339657240) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 9150566944242804670516) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772475619) (lf 1103490769752735756) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3359063) (lf 7969786155846221561878) (lf 106507)) (node (lf 12282355879) (lf 1116976278928293912) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 13422362682) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1130522264463933472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570256915) (lf 123154362793995) (lf 111061680865316) (lf 5570256915)) (node (lf 7449468971) (lf 15033171996) (lf 7449468971) (lf 7449468971)) (node (lf 16175079631) (lf 126457259802696) (lf 16175079631) (lf 16175079631)) (node (lf 2056439) (lf 16443326538) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929301) (lf 1035933476740448320) (lf 108864402407486) (lf 88520954929301)) (node (lf 1098981675319574676) (lf 119858310889516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043033) (lf 8634112174264247173210) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162371) (lf 93467615510536) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7231844334202947633172) (lf 1597587)) (node (lf 1008911880453079184) (lf 10201022488) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5570650179) (lf 100064014319670) (lf 5570650179) (lf 5570650179)) (node (lf 61029808365607) (lf 1103492969312894996) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 3424613) (lf 7969903249436533407766) (lf 139275)) (node (lf 1400875) (lf 864790088797028380) (lf 1400875) (lf 1400875)) (node (lf 1646789) (lf 1008926169741606970) (lf 1646789) (lf 1646789)) (node (lf 62129856929871) (lf 1130514568150859812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29139004465157) (lf 83571944439832) (lf 7453277330577507614758) (lf 29139004465157)) (node (lf 35737416622125) (lf 1035951066443415580) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470404365078690807826) (lf 125358687682646) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 1130514570298343492) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 14630871130) (lf 14496284760) (lf 1269787)) (node (lf 105015642742935) (lf 8855473077860397006892) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1053968765098475622) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 972852292611670024) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 118757188632596) (lf 11074084997)) (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (node (lf 1459221259480481796) (lf 119858981978166) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 135805726941383) (lf 1130514567211335702) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3285391) (lf 108861986488346) (lf 1695883)) (node (lf 1053937981793255562) (lf 1008906378532012060) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772278987) (lf 8486403099391829803072) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090799) (lf 137999850127398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 131950724382748) (lf 7453277332776530870314) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 6715425585324827770924) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 131956428636256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 138003205570648) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1032203) (lf 909835982688829510) (lf 18143888236557)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1130494775062216712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 7231817308207136849932) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3260743) (lf 7010456384819777716246) (lf 1368199)) (node (lf 15369281669) (lf 8412697165899917639704) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 8855446061760190873654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974473) (lf 1130522264061280282) (lf 1974473) (lf 1974473))) (node (node (lf 10805715085) (lf 3449251) (lf 111061412429856) (lf 10805715085)) (node (lf 103915728511117) (lf 900825483422728220) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1130507971886301232) (lf 1974509) (lf 1974509))) (node (node (lf 7896026205551489900678) (lf 900819990092513334) (lf 108863462883376) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 11543199788) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 16107159664) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007229) (lf 666607517949919240) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 109963242962996) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821465) (lf 134699301978120) (lf 17248821465) (lf 17248821465)) (node (lf 3195163) (lf 7010555458514021908492) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 7231799298206673846292) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 9150359763266782461976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231151792) (lf 8855473082258443518004) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772442787) (lf 137998105296908) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3342681) (lf 111060741341206) (lf 1155211)) (node (lf 8486322024707295297670) (lf 864785690750451740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460469257547055112) (lf 109959619084346) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726117) (lf 1130496975964553252) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161191059) (lf 900803493189845003) (lf 7231979450987862016036) (lf 14161191059)) (node (lf 11879702699) (lf 16107044892) (lf 11879702699) (lf 11879702699)) (node (lf 1843345) (lf 13422805064) (lf 1843345) (lf 1843345)) (node (lf 2056419) (lf 2007134) (lf 2056419) (lf 2056419))) (node (node (lf 119307817394327) (lf 1026930675263766600) (lf 108864805060676) (lf 119307817394327)) (node (lf 1499191) (lf 128654404042796) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 9150639022727563657306) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3522869) (lf 90169885884436) (lf 872488965)) (node (lf 2617548835) (lf 83571339903000) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8043645207327418089526) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1103472078725873686) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 3359079) (lf 87971265249306) (lf 647185)) (node (lf 90067113590792198824411146) (lf 981883680853491740) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777865) (lf 1053965465221333050) (lf 1777865) (lf 1777865)) (node (lf 62129856897071) (lf 1130496976098770982) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190675) (lf 98959536390155) (lf 111061815083046) (lf 99516071190675)) (node (lf 62125695672337) (lf 123153758814236) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 136353804124246) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 1103512763743715396) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 15301927012) (lf 7969876249829001691198) (lf 50031738707987)) (node (lf 1107989974220161174) (lf 1053936879261270060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 137453652033690) (lf 1080992561886003306) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7969849205141493235732) (lf 13221601413)) (node (lf 55528357404677) (lf 128653061865496) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543813) (lf 128655075131446) (lf 15369543813) (lf 15369543813)) (node (lf 16175128805) (lf 1130491477735243802) (lf 16175128805) (lf 16175128805))) (node (node (lf 1433759) (lf 3408241) (lf 130852219371546) (lf 1433759)) (node (lf 24741897609229) (lf 1116992771199516700) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509461699) (lf 119859653066816) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796782) (lf 16845717546) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301523) (lf 900814492802809900) (lf 108863060230186) (lf 87421443301523)) (node (lf 12953460881) (lf 8855247897879028072492) (lf 12953460881) (lf 12953460881)) (node (lf 119311441649815) (lf 128658162139236) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924184) (lf 5460866824533992112136) (lf 25233924184) (lf 25233924184))) (node (node (lf 1946378253) (lf 1035945571099918422) (lf 1071967769371328586) (lf 1946378253)) (node (lf 35738356244527) (lf 12080070708) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418639) (lf 1130500272620437512) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 7010483400919983849484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 7453205264187376533526) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 8855446045267516456984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 1035927978309894198) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076801067) (lf 1130493677161185312) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456905) (lf 3187075) (lf 7453340377673756033056) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 1035933474257109020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1026926276613275712) (lf 6375989319) (lf 6375989319)) (node (lf 17248952497) (lf 1130512369932877872) (lf 17248952497) (lf 17248952497))) (node (node (lf 13745439023113) (lf 1116992772206690358) (lf 130853695766576) (lf 13745439023113)) (node (lf 12282388627) (lf 1080958476085575724) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 981902374967394390) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826975096895) (lf 5903651732698609958920) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805829787) (lf 1117024658312331376) (lf 10805829787) (lf 10805829787)) (node (lf 105565935485086) (lf 119858847760436) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 107761535320076) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 7010456383720266088468) (lf 1597573)) (node (lf 123705863954585) (lf 8633886957998994522136) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620096835744) (lf 12214288438) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 195719848542276) (lf 1103472078591655956) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1155085) (lf 3211615) (lf 7305766419586253045782) (lf 1155085)) (node (lf 11879637129) (lf 981879282806915100) (lf 11879637129) (lf 11879637129)) (node (lf 13490512069) (lf 15301640250) (lf 13490512069) (lf 13490512069)) (node (lf 1974509) (lf 16845668388) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 10201686040) (lf 7453367401470543560740) (lf 12013756563)) (node (lf 11745452199) (lf 1008923970718318620) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 8634112164368642523208) (lf 16175079569) (lf 16175079569)) (node (lf 1859763) (lf 1103489673596534846) (lf 1859763) (lf 1859763))) (node (node (lf 119307280490633) (lf 1053952273296474184) (lf 130855037943876) (lf 119307280490633)) (node (lf 65425170161703) (lf 8486466138791496826924) (lf 65425170161703) (lf 65425170161703)) (node (lf 9150593986187843141784) (lf 9150612004428334268512) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3318163) (lf 9127575560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 7969741118750436147220) (lf 1409392645)) (node (lf 11208532131) (lf 8633941001194523066392) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 9150449851752004452406) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 1103478675795738646) (lf 15504007367) (lf 15504007367))) (node (node (lf 81605370723245044590002182) (lf 3539303) (lf 7453205266386399789082) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 1080962874132037660) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 1053968763756265530) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 1130507971215212582) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 98966248267922) (lf 229383) (lf 7231979452087373643814) (lf 98966248267922)) (node (lf 11216124826914795126800) (lf 125352782102556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 126458467762266) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 1103500669249847366) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 15704342535) (lf 891817186132803646) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 819754092120686644) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 1130480481410842632) (lf 745501) (lf 745501)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 891794096388620308) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 8043744270026546003992) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 8412679167994082541622) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 1130500273828397082) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 3539313) (lf 7969885237237047148570) (lf 1187857)) (node (lf 1351104630041640972) (lf 475164) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663173) (lf 128655746220096) (lf 1663173) (lf 1663173)) (node (lf 1076488969238724782) (lf 1130514568553513002) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171548823) (lf 94567329153068) (lf 7231979454286396899370) (lf 118208171548823)) (node (lf 1466419) (lf 7379517379178834346028) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 128658296356966) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056411) (lf 6272523563778688778248) (lf 2056411) (lf 2056411))) (node (node (lf 1946329101) (lf 117656804900950) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956087) (lf 1035926877187293236) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1130507969201946632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 7010501415318493364236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 7969732112650693017622) (lf 9740205143286557491204)) (node (lf 10846928735012479320070) (lf 1026904286380720152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 900825483422728250) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 1130500274231050272) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1450129) (lf 3383707) (lf 91270471270436) (lf 1450129)) (node (lf 8707709976289488437388) (lf 105561572507676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695943) (lf 8855491103254022799424) (lf 1695943) (lf 1695943)) (node (lf 811059) (lf 138000521216048) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 119855827861562) (lf 8781505959779352690736) (lf 48929945346057)) (node (lf 169328347856916) (lf 8486367059599694495788) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426767385) (lf 1035945570495938646) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563509310) (lf 7453205256490795139080) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12819095707) (lf 83566776254488) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 128654940913716) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1130493675819008012) (lf 7181492323) (lf 7181492323)) (node (lf 3178789) (lf 9396011020) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p41483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c40480bf050a4c7a991c811114a21c2990c06700d23b1a98fc1b51cb54c761408f33846a0b3a058cf1901620c247998ebd263708ec1404f33816e02c4408879f10e23c34245846b08de108c29f84b109723cca98cc42908d54c4e25d808ca5d719e42d884c8a5cf1d943b0871b0e1e0ee420f83f2a5c310a42a4847097773be491b8ef6839702640e5495f8852131a4acc32512b207841fd83af03c24a74973495b8eba2ebc5dd8bb492b33c7498992e125a64aa4192806f25d607ec1fb83fb075e0a4c7758e0907fa0b5498b84ef12b203f406e49598eba257c4ad86bd12b12eee35e8bbaa5d70c943b28761083e0fcc1fb8397075e07fc77580931c8a0a8c975531781260b540728006a62b48dc7a05313a5c24b4c9548ed6a6231f7c0a6530f89f63b92986c079000205321a0c341017d4c2e050833b26131ef4983c8f910514c1604e930389fa0372980d2fb017d4bfe47387dea5fb1d746818cff0d7a33ea97dc7df25f3239c3e552eb9bb6019418480e91d06398c975817b02121f34910814ca5c30a7497043418f9e0d04416c79f10594b9e9738e7103e638ca973c1eb03de394a972c00508d5001e184875f0eba0cec94a8827000e019403487911c7a393440a9237057219e472752e38122024c72e52e1864a025c970806f1e3a1d943b1871b0e320bdc97292e707ee0fec1fe83af25c6037494e92f702464be476b8e451dd6398c18781eb012213bc38c871700ca4a540748ddb009613f427f824509d2110a97cceeb25eb4bd474f52f7812e4a2297ac2d31dad4bce43f84c6a5e323dc3ed52e79d3e4b9c77552c380ca4b0a977c0650076039c0bd92ed80f24a4605f92910f5d4b9e78e8325012e4b8476b823903f607fc10081e10eca1d8c17b82d325cd4bae7228f1900ca13ec05f52e79c8a019497384e31e214ba646787f2a5cf0c3c049875f0eba13d433c8ba30572205c3ca87c9017e03ac72b85b11d214b963b283250ec20a2c1f983fb03f6107a971c7650ec20314077927c9d4f3a9c6e5848f1d554b863ae8247059d4b7e3168470a5bb157c0b552db860a019c05f92950f960ff43cc83f3101a0e5c13f52afa55e202296cc1eb02994b5e47b8808a5ab23e43f752d38eca1d8c3ae82fb05fe026c19092cea5a30bfc967c241059d4b3647b8868a59723e43e452c983f60c6c20683f6a58f1fdc10c52c182120194960528ba516073c04b8e18a5071c6c387806d00de0ee494152c58f221ebc03c52c3821202fc960c7c70f921f2c3c887950f321fdc3f787df043206ec2e2814ea57f07fc8f552bd80aa02b295dc11102d14ae613f92b78fc24ad6467880ea567053403c92b18fb64abe47b87aea55b23e43ea52ab91fe2382954c75d253f026c94f52a789c63862952c79f10214a8e48088c391f6230a950c811017e1e7c3e741cb8ebe072a94fc32105954a763af929b8132071a94cc09903954a5e11d827e839704640e5529586764a4e05f8827252323dc3e3528f8676209c3c887c7017e4a1c7aa528d854e107a945c1cd039e38c470c928980a602b2943c75f0eba13dc27992859e8a48dc7a6528381a2034c1fd5281818a49fe06383fa91b7241437287a78f4e236a93ec41f07ed1eb639687ad0ef949ee1369234a3d71d7c41fc09903950fd639691ea87e70fd406b83f28f571eac41f5259a4b2210293cd2630f5b1eb447e527782c20ee293ac72f0ea149ce396877ea4a3494442052718eaa49be1bf926d91d620c647d8830a4d71ca493547a591da1e9442d84008f5b1eb447487548a971cec230854aa4d70dbc1c752698e8a494a933c72d0ea949963d68856a4c71ce43bf52618f5a215c201525f88060e9c92ec857107323fc41c48339066100c3d2885aa4b723f492cc8ff105d495e1b0837ea4ab05241d352538f0a2396392875a8fd7239438147a98f521faa928c8ff11d1493e3d2883d074d223e47f888ea49b23bc419524b805a00bc30c524986420b1a923c3390426101a922c31f059114b629692438896005443188f70f1d49063bd86e3247f23f447f88d4a47b1ce41ef83a4a477026c1208321059148e61c48115027548de04e85030872137291ac72907960e32919c18f2463044409d522f867e48b6404922b91ee209a425c8f7109548a61e68772a44f032406c822aa44b01c424187470901488e03580f503360232437c86f2443233c3f0521f890618fc3238722848b033c06a80328487090c12287228ac31d1c2b080710a06120a90ec0710a06120290dc06b01fa068425c808ca43303d40fc8195045114ee08b853aa42f1c4438e8562a42b03d40fc81950455484e0ce85a0a423063c119c111027908b611980c50459483e06b822ea41b1d74664520b8822482607d835ca40f0c7436e45678ace1c4c2b052058be61dca901cde90b6237c2900c4ff23ff01c424e8431090509d627f8274a3fb01ac07c84b1011947ee27f84a5090109d6252852084cb14cc29a87210e160e3413a8265006547e612382c6a3ef1d4c31091f591d622b647d88aca3e71c6438591f18d4e1dca8f7c7210e260a4c1dc450d8a1a147406e51ed8e5a195435491eb8ea61df447491e991fe23f20e2c1210389479e6a7856f1a69479639987548d631abc35880bea3c70cd437351e186d20f541e151df848e0c7c14b51dd866a0b6a8edc4610929) (q (ReplayFast.packedGroup 6 0x25643af875d1d6e397403386351dba48dc4668edf1dca13d40f785b1017e1f1c3e487cb0f221e543cc882710fe2034383827f072e0fcc1fe83430d661aac6cc47078eba1d7c31a8edd246e3b7c27a8ba6816308040e58f1d1dd60c244ac875f0eba02c491b870713e63adc7728e5d1dbe13ec04a88cd00ce3b940f78baf017e4a543e583fd0f320fcc40683970509233603680df01d603a40728e7b1ba623347014baf9dca16c40f7809500ce0b445d780bf01be03a40728dd32632380a5d7c09500ce1f243e587950f3221fc4068281174f004c26249f38eba026c19082cb264e279625592d3040201b43b287630ec2012c07682a9011a0bdc0ca832124f91c1e10080b103963c74775830912b21c1c4f98679173e396c4f28ece973f024c033823b26360ae45b9c80b168b23e440b49e59e3a256477580b104021c1c4f9867909ea0abc04983090eca1d8c3af875d03de16c44f28ba305ee0aa45a280bf0f961e6475e880d26352d160748dda93e7024c100875d0ebe48dc0e5806d1cda3b247a581ef047613ec96d80df01d603a40728e8d1bd2384c466c19500961294046470781261d743af923703960c2416882d305aa1c1c19b88cd1cda3b247a581ef00ce4c6c27d92a092b74be440648cd8ebe1d7427a8679119a27cc033895b13c927ce27a8679119a024c98f809713e61e64406931b12bf257c74a49f3812e1f2c05f81ef1cb2257e02a8208919b024c70b8ecf00ce4c6c274880b1e6a1e5421292f28e0f072c184870709ea19e436488cd0f3220344af8ecf13e3019c98d495f8ebe1d744f9865f13e2257c6c749f38ebe1d744f98d9512bf4c6c4adc5b11cb51c1e16a82d305a21d743af92371c263abc02a85d5812e082607980ac816308040e58f1d1dd60c244ac87170e1e19540588b4504121c1c16985d509c6256c33c82b11e7a3abc64982a91bd213a42478f2e92b74cbc990875f0eba363c36488cd0f32203498d8e5b0b5a3b222eac09326420c243af875d19860cdc1588daf1b1e1ae4271895b017e06d42ea8e7092b7024c99087c90f961e543cc887f101a4c6c763895f1d911c1e1048b4501262564990820103963c7477583090e0e396c11d931b10161e5440b82b90cf2138c736475b8d5a364a383c7650ec62d14157870705ee0824049895926421c3c38b86551e3a3bac18484e3265e1d6c4ad8ec904764c6c4058795102e0ae415b8cc10ebe1ab46c982a9036a37a407492da92b71d7c3ae895a8eb71d943b182af05ee0c243af875d0dc20aa43ad895b8cf216b46c7475b9d9237a498d80e9245d1c1e1048b4512b21c3c38b86550402072c78e875f0eba2e845b98bad0cf2138c73681b3154508265a2809312b24c8438787170caa08040e58f1d1dd60c243af875d25a61c1c5cf895b05aa03945d08b73175a2a8c15a81b30eb6396c72b8ba704124b6a4adc0931c0237e46fd931b01d6078c950475b8a2a1d6a383c0b104023bac78e895b0e0e2e7e27d84f91e81256e03687190e1e037c07480e51b7e06540469215003617c496e4707a5a62d14049895926421c3c38b86550402072c78e8eeb06121c1c0638baf05aa4c7a383d2d3168a02c44ac870f0e2e195477587071e391d6e3ae8bad17661ab44ad4707a64208040e583090ec21d7c38c870f0e0e4c7c16a8ba117662e1c99c875b0abe2ec45cf85d10ae63d3a98fc0931c0237e470b932b26352ebe184875f0eba2e845b98bad17661ab498f4b4592b24c8410081cb1e3a3bac1848b45264e3adc76e8dd309f203a49968e03006e2ebc2488ee3266e03f499c53379c06397497193371cf54ce610081970be208aa99bc1e3039e4cd605f80a326671f1c47b87baa65b2d144ac93271ba63b74996848f09d23b6a993c75d01360c84165932725a52d16058820100da1d943b0875d168a026c19082cb059e0fdc969801d01da02340ca841e968b2564990870f0e2e195410081cb1e3a3bac18487650ec64b8c75b8e5d1dba13e407c8b4505520bdc74b8237050220243c888272632380c998c0e505b20cfa98cc097009602b259ccaa3157a095459c4b4586121d943b1875f0eba0aa417b8e97046e0a0440687990f96330c98c8b410d5a2d1298cc1b1036602fc19b8ba099871d7466186ad197d33063af8cc0816325649908f1d1dd60c24245931925a64aa40588e031d6e3b7407284f9175e12ec6e94cc19b2233040d98b42975f00dc972807d05021ebc009879110d211aa058d31925a6122c4ac870f0e2e195478e8eeb06121d7405884bb0a264cc416a8bad17661ab45d75331a64238047088dbf263613e497240b181d203940588dbea633122c4ac870f0e2e195410081cb1dd63c7425d932725c64cb427183090ebe1d74997931901d237146f492030cf2363a997c4f509f23cf298cd3210ebe1d7498c8ec71cd63cf498d8679101a32fc6c78799036a4ca298cd32f26362044972879f1bd221c498c532f8ebe1d7472d8ec90cf210a465f8d8f08d606d443980bf0f461f42972c80910221e443cf87af10e24b92996c959264e4c8478e8eeb06123adc76e8dd309f203a42718edf085211ac43488710f221e7c3d7881100fa000c140532b901a07bc3cc93298f9602fa993c0970eba0c8416582e905594b96972807ca64b239c436531f8402072c1fb83fb07fa0e5c1a188270f22) (ReplayFast.packedGroup 6 0x4b3e3ae8e9b1da6026c96753a5a74a39ca9c9c24127254e961df8ee6a7470c5c75b487390aa21ca9d0c0970eba0b9c165539f863a4982999d333017d4e763e480bea737039c9a48e78a7333b4c1df8eeea72f026c9b95395a6ea101a704c1cf26ee38229c9c75d01360b8c166537b82ee4dea747d22f042d39467478e50a71f018c070938ea723039c0708e7f1cee4ddc6fd538f814201ec9c6c8cd0f7d4e2e084814ca7130efc15b538786360fda9c2c093056d4e0e1ec8400a6e71d749b953819202210e47d8842a6ff018c07381e5042e053497f87faa6fb233c40d537b830238d29bcc0a1103a22943e15377812e03c417692bca6eb23b442d5373848e0c7c167537197fe4dbe52b812d16294db62478e66a6d7207400a9369914a1e729b3c1cb0eba036436d8e530ef239529b2c569032e157a747ce8f1c6a061c6e14e8f82fe05f46e34e519ca23a3c0bd8deca4c31bb436d4841a4c22102476c8ef11d9241e3e780be912322444548906a6c30d8c1bf535f859e3b62932c3b724570ff43ae926526be483240ac81524560cea9a8c75d24ca321a9a5c0670eba4a5c13f8f331cb94cf6406827ea4cb1d7493283d507c63402932c75d18f20f6461e4bb38802499442041c78e361c3c3ae934b241a2ecc0e3933f1cc6072c9a881ff07ee0ee41ac8293198a32fc36b933c838f4d2c0e38e62a6bf0f7c614498585320ed20e3d20d0e361c3c3ae81cb076e30a40e3935f190d071e3ae89850ebe1d943b081c697674d2c5d993611cc54d8e936837ca6c3072c90687650e361c3c3b0875d082e0edc6438c2926bf0f7c783535d86861b8436a535b84020ee29a5cbb326954d6639b85cb0efd4d2e9a58f06a6af0d8c1be53558c5e3c929a9cf2509ea3caa8f5c0990eba47aa9a8d33f269f07fc1fd51eb859a0b2c01680d723d54d363968752a697398c1e9875d26960f8c1ea8d010eca1d849a48418a697072c1e9934b07b2072c04c87650ebe1c6c38787610eba0edc61e81c7883207dc0e3534b8e361c3c3ae83b718f14d260fb929c839707f40e5534781324d163af9340a68702643af80391c5a4d0608981c897672ecc731533f86520c6c058533d8d663c7299dc36907c60f1299cc0ef25ed23f647f88fd24e54cde1b183c5265b210447f88e90ea54cae72e86791cd9480e9018dc4a64f0cb4058931f86524c7a990c6430dbd4c7e28093178eba4b9a97ec50101b94be618183051d6d1c1e27b84f30e0d4bce0769318a51303140659288a5cf1b7c32f86da97632ec471981e31c694b7615c92db817e4b2c40b526f91ee20524f9d26f13e6380a969c17b00f14afe3af875d1dbe48dc76e52ab8c5e00dc051529380ce4a5c14286351db94a0605f895b252d49f6473880ca4df0b6416a8e96a45f1fec466c8e70f651ef603388cc8f3f19e476447079d9248dc763433d80ca02fc97d81548163256478e8eeb01620cf43cf8ec90eba1d7c91b8ec709f238ec38d870f07724b9c1f981fb036a0ff419087bd1d6e4c5c383479f81623c74775830912b21d7c3ae871b0e1e019c94183b925ce0fcc94081b5019a036c190922f246e137400f802f084210cc95f926f1c9a392471e84f90c6a4c6c408879f10e211ac245848f091a370c72881a1011949be3ae875f246e0ff476b8f0d1cc613e40f5931709c63822917c33d1e21488e47f88409e5f03f4118c5f1046136be04782d9014936a606c83fa8c5f1d7c3ae92370c5d365e07580e91b8d330e3ae8cf925fa1acc6804cc1a4da1d4a5d9c1ff25392ec60f281eb1cad2e9640b9307067d0cf60588e4512b202c497381fb067a07ac94e8e62867b256405892e7036a0c84066870f0e360ee41f983fd03f64a0419e8f1d09ea0254775875f0eba1c6476b8679262e382494e8e631e3216c45d280e91bb6012c90d8f150ac62ebe2a08d72974b08ec96d82d105a64af474f49f385a637fa4f2c04d2445233601c80788f7b07ac94e8e5a8f4749bc3a941b58e361c3c0fd83b907f502c64ac8f1d016206d44f98f0d0c6a3af23cccec90c6a3cf20dac1b506791e5647c87bc8f234a4c19f470789c6380219ec9591d7906d678e89590402072c058833d0b661c1c971875f0eba06d491b8f10836b3c7431a823b00ce3bac1848f3d0f3206d415c8815102e1e443ca882710164a5c1cb83f307fa0cec072862e836b3c7431a8eeb0ebe1afc35e84e325a638445d28b7901ca06d496d47999e3a18d477582d50c5f138c70845b38ebe1d7472d8e6d0c6a48dc735433d8e0e08040e592e3016218b477589591e3a13d433c85b31cb6019c31a8e6b067a0b4c72c82a91b8a03a403684a309fe480424184871cce10842ab803d1cde131c249888700fa1e8c3dc433d8402072c31a8e6b0476019c184875d0572205440b87910f2a209c4059297072e0fcc1fe833d06761acc0748bb713ca37122d9cf1d0e0e25642d986790f323b3a2d9cf1d0e0e19e410081cb25c602c477583d30c5e23342d982d30b5a1d7c3ae8d990d66365433686671b2e362c31092730c6747a445545b38c5e18cc11d80670cf20c243b287630ebe1d7415c8815102e1e443ca882710164a5c1cb83f307fa0cf43598bb71b32483417b82690b660f041278da90c421c0c95588aa919b3c7438386790f3316c43af875d1a811c1e10081cb25c602c478e8eeb0612))) (q (ReplayFast.packedGroup 6 0xfcc7164e9581ae032c3ae823504764d7a716c205028e08fc101408180c60202383c17b01ce08fc0f080630d62396c048938b0fb61f8447b88cf0f5e1f3438380bf1c5a3a54969c03b00f138b607380c50196018c03c8035006e38049bb80ad1d720ba497c4e23806e4b4a383c7071d9d1ac60bd80e7047e078498886b11cbe38b472c93931c463972716c17b01ce08fc0f080d901ae018c3ae823725664c3418988a51ce6204498046b183c24c44358817b01ce018c9c587db11ee1ebc7168e05006e01e2988c17b01ce0c149594e2d80c605ec0f0938b0fc2233c40787db11ee1ebc07380d901ae1d7471692b300f20c4c001803b258a4c06141862d0dbd4b4e0e780a0a58b3b9c9c98eb49c5b05ec0f080e71c470c2c95946b180c605ec0f086b127161f6c47b87af0fc2233c407817b01ce078406c80d700c61d749598079060a0c2c189800300764b3c14193a10c5a1b7c77346b182f6039c11f81e101ae4acc182830b1cbe4e8472e423f81ae032c3af875d0d6208fc7118ece847f4e5c71692c510d208fa962c093011e02547018e1b89c63b7a11fd397047e4d040fb81ff03c2018c70d8ed91cf6039c0bd92d3017e1f2c96288e700024c42969d39701b2035c3ae8315060e3b9c9308ed2a58b4d040fb93971cf605ec07392c49c374d040fb81cb1c364dec0bd8e1c9c374b4c11f934103fe07840318e1b00024d0c0a6830d2601386e969823f2682078406580630ebe386a969c1f700e6039c6cb80e125a639fa9cdc06325d94d1618683031ddd4b1603192c49c3b4d1c70e52d3835e071c0fb80d901ae1d740738dfb09c64ebc7464e2da72e08fc9a081f703fe07840318f291d223b940738093061a4b4c05f87cb11ce1f7c71652d381b2032c3af875d25a63d2c26e802f039108fe11f8f18a5a7036406b875d09e213d47a08f551d57194436f4ea38cf23d2a11fc6b101ae032c3af875d047e388e71193451d6d388e3588e230e0e4d040fb8e7902f607fc75f939b03c2018c049830d25d9388e01c93471c451c1e3af875d0e0d08fe11f886989f625ec943423fa68207dc0ff8063047e21a447b87af1d4600ec75592d31d093aae751803b047e21a447b87af272e4d040fb80631d5639ec969c0e725a54ec618a8ee69d5708fc43688e70f9607dc0f080931d554ebe33c93c29d4708fc43688e70f964e5c0fb81ff03c23b5c14e80931d463aae031830d1d06039c05f4ea787fe0d0a11fd341047e4ebc14e80d90196018c039875f0eba3abc91b84dd1d56108421985491d4e11a29d7d34100c607fc1cb823f25be4e5c9d78ed6a5bf036406b80d101961d7c3ae8f25246e137479180310842152496f8296a75f024c9a081f703c20c349778e82847f4e5c0d781c7047e4b8633c8ed6847f0e5c9a08063275e08fc31692e11e3a1944786423f81b2035c068875d052e1b7c11f8eb4a75f02549cb934103ee07fc0f080d901ae1d749d886df012a4e5c031862d25c219447918e8b275e3b729d8cf2b1d263b9c9d7c30d25dd392606c80d701a2032c031875f0eba48dc26e8e4d0062108421982971c9218b49b3c48f08d54d060e58e4492f7036406b875d12db191436f46b183ee07fc0e581e101ae018c4bd86b11c6a391c72980e706224ebc4b693b1017e1f2c473880d01ae032c3ae929704fe3ccc71e496d839607fc3588e47062207dc71a80e712f61c6c3878279077a06bc0e380630eca1d8420d8e4107fe25b49b346b183ee01cc358934101ce365c73f534192f607dc0e581e101961d7c9e0831125664dec0bd93411c394f1606b80cb0eba4a5c13f8f331cf54ace031930d114a204413f800f00064aca358c97b03ee078406b80cb00c61d749e08311278a1ac4748817b261a2294408929704fe3ccc772530d80c61edc3f1930ca78b4f04188897b03ee078406b806301ce03846fd93472742387473d817702064a5c95b814c8d634f04188897b03c2036406b80630eba1ac446787cd101e09fc142800b0c5a02fc36f93bd89f64a1a358d3c1062225ec0e581ff0e361c3c13c83bd035e071c0fb81e101b2035c031875d277a4f144bc93c706a21b6c63d8e930d561ac44adc95b05094f1e61791eb16d20ac473d53c583ee036406b875d0ef24f0e9308e92a78325ec0ff81f703c2032c031875f26863a14073817b1c3701e43d788f70fb6386a9dfc75f18da0f6461153bd8fc238b29ddc77907d14ee605f83e9276f1f349dac8cf10a14ece73d93931ced38b60f080cb00c61d7c0bd8e1b829a04040e4497b9c5a06bc0e381f703fe072c03187650ec238d472380e70622386c20d93ad07fe4d9c4bd83e313254d9e0e581f71c6a07fc72383ff1ca64ebc0f080d7017e4a543e382d111ee47ac4138e3d06860ac4370936719194b1696287c69c37072c72993af03fe391c18881f71c6a039c0f0806301ae4ec405f87c711ee1ebc9a38e1b0072060403c53b18126023c71e93a11bed4ebe3af875d09e613dc72792371c9938b60fb81ff01ae032c031875f0eba0e749a18e8501ce05ec03c87af11ee1f1c3ed8e2d06163b649a2c2cf005a0722716c1ff03ee3a140bd80e71e520784031875f0eba4d147168103029e152479192371e4a025427980bea68b032c9a253ad9dde0e7472053aba5fe1fc2965c015017e4b2c3c953a9914a20729d3c2010769) (q (ReplayFast.packedGroup 6 0x7e420d87e104fe18d41cb8e510ef239147118e8d0b6230da728c62d09f6078406c80d701a2032c3ae8f251e463b6477785b1059e0b2c01882d109120cfc29e86b30bc539163bc8e2307fe37fc61b4e23812213ec3af8ced255237fe2d88ef893271d843b28075040207e420d84fb047e078406b80cb0eba396c7328e571cbe39743bc83ff059e264c11a92a88d631d843b28075040207e42d9841b09f608fc0f080930d62396c7328e571cbe08ec1ff92a88b6713ec633823f03c2036406580630ebe1d746ff81c71cb6388c9718e5d265602fc33c923709ba1f2c2d98e6b084210cc4738e6710da4d9a711c23f03c2036406b80d10196018c3ae82cf274200c411a8df9011e00dc05f87e10f8e18b431a88f71cd638263d78e509bff13ec633807503f208040f080d701a2032c031875d012202fc3e387cb0f9a23dc47388cf0f5e21b440688a30d6220246ff8e791d0a3a3473d93b30ef216c416792d30bc600b49e281730a7a0e5c0b64dff89f6319c0f08063012202fc3e588e710da1ac440487cd119e228c3e388f70f5e1eec03a820101ae032c3ae8e091c8a1de46ff85b11dbe0b2c9d082d11c46384a722c09101ae032c3ae8ed905964e841688e231c1537fe63381e101b203142ef85e50bd637fc76e8ee30942384637a85209bff035c3af93a127262cac10781cf25a637fa704c4fb18ce07840318091017e1f2c473886d0d6220243e688cf114601d410087170e1e116c32a8e091d7e3b243bc85b10bd2177a704c4fb03c2018c04880bf0f96239c40680d701961d7431a931d0ebe3b6476f87790b62364a404c0d901ae032c031875f0eba12fc26e8031084210cc1678edb1d6e202495f46b189f6319c0f08063012202fc3e588e7101a21b43e488f910fe1fbc3e388f70f7601d40fc820101b2032c3af875d0d6248dc26e84210866138c7048e7f1c8a38440e792aa9cff02447618e01007a073c0514e4580c638b631a931a9c13018c73c8e8b1d12202631a93668d63024427d81e11012382479285b10cf21ac2704c75f0ef20efc2d38cb490131d7c3ae88091d0937ee33c8cb298cf01d40fc8201047e035c3af875d01ce03a40708e571d0a3a447498e7f1bf64e842718e7b10133a341df86790b6232ca3f0d2a1050101d603a8e448d63132c00881d1037506d63ae926080eb1c6c38781471d7a1f840da83d3073a0ef440480750d6203841e98147047e080c78c8109073a0c4406b80cb00c61d7470483bf18ce09fc11a8237059e4b3c74b93771c05319e0f0875f1022203445288e70fc6213c0aa83e90b961744383822118cd1ac61ce88090212024418883d3028e08fc0f0806304063c6474f823704fe204440688a511ce1f3c3f1884f017e05542eb83e880eb1ac475e87e1036a0e740a3871b0e1e0f4c1de88090622018c0748f1500ea3d5404883110eba4a3c77283bf185e38b4614528f83c2036406b80cb0ebe1d7416782cb00620b4426e929509ea3d2a03ac06306220e740748f151012024411f81e101ae032c03a8e09251e1de427d93b8a61b4edc05f528f8eba4a3c9d282d105953c5606c80d70eba1b7c36d862d0dc23c541424809862208fc0f080d901ae032c3ae8e712696202440688f711ce209c42783e90ef239cc36d86e12582397c07483429d3f035c70483bf259e3b5c9c98e9e9c131d7c7048c22836b06d478352c181b21d7406b9260a56b19e476c52a98626018c07480bf0f8e1f2c47b88e7104e20341a182810dc21aac3168cc29e2b48b41a141b581ae051c35881b51d0525e61678e7a8fc31ac40a3823f01ae25e43f08e65036a395a3f0c0d7028e1ac44bc8f1507fa1f847834e518906122c03e48e391f6238c38147e19d7a1ac40a380d901ae1d740da83f3072e01d4182830b062639fc73d8e9325520d4436d407580c604243f08e8d09e602440a381e101b2034403993c5102222943e7879d0fc602fc9c581551b2e01d4728853d0a923a2c9c884a1046e120421080148fc3078406c80d701961d7c3ae923709ba3a2c0188549059e055473d87e106164ad494b4f159e5206d474849799d7a051c38d870f07a60ef44bc8f189c5b078406c80d71c5a0a1440888a50f9e02fc36193171ea938b606c80d70eba18b435e86df1ea925e6915839d277e0c441e98147047e036406b870f0eba1c641018e2d12f21de41ec85d11ce6308436f86430ad125e611f81e101ae032c0318979258215042a485cf1cde39ac78a80bf0f96239c406934aa58325e40a3823f03c2018c3af870f0eba1c6463285630ad248dc73684f31e2a02fc19e87cb001e239c99e4f158eba1d7c91b823f01b2031406b80e901c2397c6fc93a10be2128499585210dda39ca716c3d3028e08fc10193bf1c120f640d98ad89c130424048814703c21c3c38c8c2f0ba617242e8833d184a308410f85630b0e288403b8c1c986f1d7c9df87db87aa0f7c65a47078ebe30dc67683e319051ac63838e2d1d7a1d84358839707e61d94102841f02f6039c11f81e101b203440318e631e3202440848e091d3e00ec11b92d30f5e23dc3c787db002a053c210853d0a9215047868f1509421202704c23f1cc602440bd80e703c2018c9c98e091dae085c960830b0ffa02fc46784f309ee1f049558f10a5a7018c9695301877e0f9297cc8cd10551c1e1fe8707072e) (ReplayFast.packedGroup 6 0x32cc6558cb51e2a19e43bc8cc3047a394a78acf550a923952744c7190e1e116c2b4875f0eba3ca47238f2b1c1615242718d031ae539ae38c870f08b615a43af8ed91c7a3b9477385490ef235da70dce510e32483438781f908b615a40fd800701c203a403a93971c3637dc73583bf047a330c2d88e891dfd08f6953823d1d67138c70b4cc39e9a3d2c3bc8cc29d1301d49cb800701c2483470d81fb1cd60efc0fc8df70212394405a823f25c610a42d88f550cf23c5414c8eb29cd73ca470585b11d1137de73584e31bed386e7728e030b62386a6ffc6ed1c0a3bfc2718dfea41b001c0738e829e2b018c01d823926d60af2761ce551e5604241df81be9d574e5c76b4ea3a46e3c94264c67909913a4e3bc8ea29cff3a4c795928b077e0b440df800f056d1f463e880be9cd7394c2d88e4e99ff3d542d88e5c90d321a467f4e5d8ebe1d749424e498ebe1d747918f29246e16c47924e45a57e16c47724d038cf23c9267fced9061e3caa663c0bf0f8e23dc3d7807c998b018c0bd814e800f01d4150800690a3018c4284cc38e321c3c22d85690ebe32d465685b10a92393a646c075272e08fc644c1c7265639ca595c679099525ee3af87790b622caa434c30d2761214605f87c711ee1ebc0318809807a123c03e47758eba3aaa1a0c30d077e004400981bf09860af2003c0071dd508f62a487791959001e03a897b068208fc03a939725c6078403189591cce21a411e8075272e25647338341047e4b8c0f080630eca1d843ae8f1d0eea02fc00387cb1cae39ec20d88e7077e3234643886d0cf220223bac4f51989001e78e80070ef23c62003c23f00ea4e5c97189591cce078403180bf0f9a233c428823d07ce07e478e8ed7047e01d49cb92e303c20efc0e382b1000d08f603a939712b2399c1a0823f25c6078406c80cb00c61d7c3ae8c89047a39cc74993a503f239547aa8109250e02fc3e487cb11f2239c3f7886d037e16c47a6923709ba3d1421084330a9211a42478f38847b018c11f8075068225649cb8e6719124b8c0f080d901961d7c3ae823d0eea19e466280bf0f96239c43688091986395c7388e6d03f248dc26e8e331cd61084219854926da11a2404ccc50ef21af406c80cb00c61d7c3ae8f4b246e13747a0842108662022662c75f0eba13ec7224cc3877e1d7c65a8341047e01d49cb92e303c2018c05f87c90f961f3447c88e7119e1fbc436885107d60e5c74181f9198604242df81b8998701d47248e4e8eeb4b8c0f0875f0e1e1d7438c8e7b1cba4c3c0fc80bf1c7a3b943e487cb0f9a04243bc88f911ce233c3f787df11461dd476f92bf246e15242b4815507aa32b23bac779021216c40dd85c10bbd08f697181e10ebe1d740e3922b072e08f473d930f03f238f47728109067a1de42a48d990b624afa11ec1e10ebe1d741df920d0eea1de4661823d102e23e43e48e45017d32ee91b8f4a847b1d7415e82bb047a08e419a8cc50cda199c66391f71975330e3af875d0b5a32ca644d39725c60784434ce851cca3cac76c8f2903f2319c72380bf02121f2447c887f25d6078463380bf0f96239c436875f0eba3c9496f9237072e3c8c2a4833c868301d406c80d70eba21a436d89591d8621a403a80d90eba035c36d89590ec21d94102841b068232249cb8e67047e4b8c0f080630ebe1d8c67f8cc31ce63b9c9d28e7f1906321c17d92950982138c7a64cc3847e01d49cb92e303c2018c6614cff847e01d49cb92e303c2018c7958cc3a52a1d7435786b91a013226783833501b21d7406b86db00ea4e5c11f8c89190e4d449d282931985322619a80d90eba035c36d8c89191a1ab478e4c8980ea4e5c1588ed686831d843b2820500ea03643ae80d710d21b6c4ac841b272e0d047618d03191233fc1588ee71db21de47724ec387fe3c1a1a0c075272e03643ae80d710d21b6c4ac8e670ec21d94102841b047e0784031876306820ffc7618e65013e073c17d8aa686834b8c3ae83411a06322467f86c3274a3caa761c3ff1e563b0c27a84f926a93b0e11f8075272e4b8c0f080630f2121a64348f189d3f05ec9c54e97a65e3d142788f4c9d2b1f1c05f4e8989c63c9273fc3ff077e2daa434c07510d21b8411f8075272e4b8c0f080631ca2256473380bf0f8e23dc4138ea71e0d399e9a283071db139464bd807492f3035c065875d046a08ec4bc407581b21d7406b92e700e9319e3af875d09e613dc7928993a46e3c8a2d9c351059501d603a82010b661ac63588313062a3afa358ced106223caa2d9cf1d18ce01d4100823f0ebe1d742d98ecf1e5239c43588ee5077e264c27a8e4589f2388e98a8f4a93271ac4772823b047e39c404881e101b2032c031875f0eba02fc3e487cb11f2239c40b886d057a19e47a5923709ba3d0421084330c6a20269b38f348d6308fc738809103c2036406b80d10196018c3af875d059e00c411a824109ba3acc7a5803b09ea1f8405f862d0c6a1f1c7a088f71c1116ce633807503f208040f080630eca1d7c3b084fb0b66106c3588993012202fc3e588e710da20247118e791d7e3b2475c87791c8933b61ff8cec9c47388c3b08765040207e420d80d701961d7c3ae8235046e3a5416792cf0ef239ec76f8e4587fe16c46764e2389f607840318091017e1f3446788a30f96239c40687c711ee209c3b087650402)))) (q (q (ReplayFast.packedGroup 6 0xd54794835501fe3824048800700c61d7c3ae81ef0f32386c3588f1d017e1f2447c887f068e3c8c03892371e4a27ac06e8317099127ae3af875d01364ad44f443479e3a3afc3af87170e1e1d7422d86350caa27844f18d8f1962364c06e86ad062e364476c834705622e823ccc3551d7e38243af87170e1e1d7427f85011e46195478e86351b1e364c35686f51b210d56704800706aa13bc3af875d0f324ef47aa84f909ea32ec7a7479989de386a1aace09000e1d7c7668e1b06aa3b3c768877901fe32d44f589ed01ba0efc9d1435583da02440318ecd1c361ac405f87cd119e228c3e488f910fe1f1c47b87af1c121d7c3ae835508b648dc7358799077e32cc7498cb48f331d743af923708b601c40f68091000e39fc70892bf062e1e6273fcee501fe4832708c1ed1c121de42ef85e501fe39fc2458e109cff38240488e8892f7073c4bd4e6b83da024403180bf0f9223e443f88170fde382473583411cb90d563588e09000e1d7c38b870f0eba19547a78e7f0c6a27846c78cb11b260efc3bc86ad1dca0d546c84e7f8f9223e440b87ef03da38240488e6b01fe0efc11d81bd037e0adc73f810505a238c40eb93391c313b3628086b11d9a13fc2d94ecd83da024403180bf0f9a233c4518e090ebe1c5c387845b0caa3ccc68ececf1da21de42f18d930a7e118476684b71a393cce0f6809100c602fc3e588e7101a036c0678e090ebe1d7493286351962364c1df83e30ef23b947998286a4cb07b40488063017e1f2447c887f102e1fbc7048e6b09fa3c441a0c34109894986435922b91f221fa906c09b062e0372744ce8909893d3e3af87170e1e1d747a08f450caa1de46c98cb51b3227ac35583bf1b363b741aac31706a93d2603180bf0f8e23dc3d7807d00061f821aac75d01360b2c1aa80dc9e7b03ec11544c989923b622f1c7790bc516ce06d80cf1c121d7c38b870f0eba3d047a286550ef232d46cc8d93077e1aac76e85b31b353cd675b8dff1c013cae7058dff1db13c9e0f68e090122004421481bf077e391278ac0bf25f6053a742c75d06024b9a5d8c1af03c62ec47428ef9875e0fea771c75f0eba137604e84dc9d674a0c06e4eaf9dce37fc70c4775864e1dd211ec0630479385e0f680911c2d3a26031800500f939ae3e588e7101a1f1c47b87af1dce026c9b98ed107a61ac400380630eba4b1418b823725a60b3c13f8173004600b41cb839d02d2395272fc39d2565394e72980751db9394e2788e449ca30c1c1888eb89c931d7419193209c8f018c3ae8ec71dba026c191931c9c8b01d476f4e1b8eba4e7a70bc109073a0cf2704c5a71e31260e704809103da0efc4c14e0981c23aca4c1cf55061e1d743af92371e8213e403180bf0f8e23dc3dd89831dfe138c6818e1693071d743af92371c123d547a084f9061e018c05f87c711ee1ebc3e588e710da20341508f55061e3d0427c800700c61c5c3878ecf0caa08ec31a8287130611ac2378397073a001429e8e5300f605cc0b74e098eba1d7c91b8f41091e137c79a4dff862e4e826fbc2bd001e06e2681c2d519fd323604e875f0eba13f407f8c8d09b920260318f4510123ce267fc03701491e66031875d01364dcc1678ec9004600c411a824106263abc05f803b0f8e1f8447b862d1c121e62661c8cd103132ae04e85050ebe1d7426e802519561b6a656c0e901c23812519c75d01360b3c0118a32995702745d74a338eca1d8c3ae809b05960b3c06e82411465324629e817302d5323601280dc975f146406e4a3381e60bfa11fc09b0eba0c8c16780310ebe141426e423d8c5a1f8203ac5010eba0c8c97340078eba035c06c823f000e03a407080751cbe37e42719261191901d600380e101d201d406c80d70ebe1d7490681fb047a18bc5198c87195a2ebc7948f4b1eaa0efc6fd4baf995a28cc00380e1047a18bc90681fb0ebe1d745d78cb3196a32443bc8d02992328cc3af8baf196a035c06c8075000e03a411e8c87241a07e472a8c91195615042e58f530be232ba648c1e1047e01d49cb92e3146648340fc81fb195a035c06c800701d208f46438ec30fe2239c3ef8e5502123d14031875f0e1e1c6429e8563029e128403b8c90975f32b406b80d900ea001c074823d190e28cc070862f241a07ec0fc875f0e1e1d7438c83bf1c8e3cac79286791986158c5d78f26998748340fd80d900ea001c074823d195a0efc79193971bfe4e62656c0d701b201d400380e9047a321c519920d03f607e49cb80d10ebe3b6476e8e3d1dca3b9c3bc8cad1aee150477184a10c92121a656c0d701b201d400380e9047a321c9cb8ee7241a07ec76c8ee50ef207e471e81091dba28cc05b81e100c61d7c38787190a7a158c2f184a11142347447380770fbe053a643c75d0db61dd43768ef69467001c07080d9047a18bc90681fb03f203a403a939701ae1c3c38c8e491c8a37dc1df8cc319fe28cc7a58779190e158c7a485411959321e11e920d01b2001c07480e10c5e28cc79e8dff1df128ce11e920d01ae036403a800701d203846618cff272e39140fd8e49077e07e46fb871b0e1e1d742d886791e82386c7a7817f146608749328c869c37001c0748eff01b237fe06284a10be23842661c75d1bfe1b6a11ed20d03f607e400380e100ea4e5c3af870f0eba1c6422d85691ca2386c7358e89077e) (q (ReplayFast.packedGroup 6 0x3c72404c70f0e2e195470480910ebe1d746598cb5130206fc658800f020a1af415b8e3110120b4416a805b041238623adc70f00ea1c5c22d86550d6213241a08e090122018c3af875d0eb63afc76c8f1d013618d46c787e11b2608d435682cd05a21e423adce0900ea1c3c38b845b0caa132404880630d6202fc3e688cf11461d7c68e8e0900ea1c3c38b845b0caa132404880630d6202fc3e588e7101a1f1c47b882706821d74436809b0eb61b843c8834305a230dc1668397046a09fa3adc70f0e2e116c32a8e090ebe1d744a386350eb621424a3ce0908b6024403180bf0f9223e443f87c711ee1ebc40484df17423d32436c45b0ebe3b9c949863519620f8c6c9423d859e21b41654075899206d4048875d0a0201d49a2895f1d7e08ec11e894692bf024403180bf0f9223e440b87ef0a020d04704875f077e32d44c081bf001e0adc16882d505a6257c03180bf0f96239c40687c711ee209c3ae9297047a0f7c9ae4075899201d42808bb11e46392476c4bb1899201d428083410122018c18380bf0f96239c4068bb1257e3adc374809100c602fc3e488f910fe1404704875d0daa2e9c11e407580ea06d49a283411c120244031875f017e1f2447c87ef102e2eec75f83bf130206fc00782b705a20b54169895f92be38025ddc7cb11ce203428080630eba4c6c31689478dd21b5203ac3411c120244031850100ea3a1476c81ed017e251c3e4848f11f23b6c3f7887f09be3c9c2628e4490db08d41688c8c868306d41a080b1263e0d060da809100c63bbc0f683411e060c5405f87cd0f9e233c45288a311a221b477b84ff00e23bbc781831503da38240038eff068e178c3bc8ed30a7a177c51985e5018e27ae4f586e10d96128c316848693d713fc251852090db06d477781ed0122018c1a08f03062a02fc3e488f910fe38244f593971da60d1c4c143418eba14041a0832725cd0d060da85011dde07b4704809100c6394405f87c911f21fbc40b887f10da3bdc5dd8e4906823b4a436c1b51dde07b4704809100ea3b4c9cc886d037e12442478101020a042477e8ef31c4e39040c989e297771d7c3ae8bba9ae70f641a14c918a7a155c70b8e54800b024403180bf0f9223e443f8e09000a1312646c09100c602fc3e588e7101a382494a827f072e30da643c8e311712ec63ae83231c921b7c3168e468eb71d6c6c749eb88b61c3c38b86550ebe3bbc75c8f031dfe256e3bc86351b2521b60488063036a4d1405f87cb11ce21b43e488f90fde1f1c47b87af055e3824003875f273225fc0df810100220004084846900f6324472049478122018c05f87cb11ce20343e488f90fde1f1c47b88270f5e38243ae8eb71db23d2403e862d0002000c36a81bf04fe1b841ea834290a31d7c3ae8d9b1b2a1af46c843479dde393c78141b59c12001c3af875d065a0d1c0378319036a13bc4288c871e3a03fc06e89ed0d8627a2428c4ef0632116c6468e1b1d2d06d61a38319000e2ec41a38319272e01bc1968e09000e1d7c3ae81b512b64b241fb83fb07fa0e5c1d78851190e3c744f580ff191a037404b89e90cf2251c74681cf1c2527ae0038e7b1c7a03fc0bd810901ba4dfc04b81cf1c052146048806310a235cc18780bf0f96239c3ef84ff1cd5256e0da834706324e5c037832d1c12001c7448c8713d63a2c4ad8e9293d73c7407f8c8d13d603724adc75f12b53a4e3af8ee71db21de407f89ed01b93a2628088511ae63a24748ce4f1bf53a2627f8f229c9f1d7c1df8779196935ce28084ff1e89214627f8edc836b0d1c18c8e09000e06d41fd8397075e35cc70d88509ae706d41a3800706320fec1d783971c121404428cf1d1ae6214478c486990d202fa428c45b0e1e1c642b488509ae706d41a3800706320fec1d793971c1202440318e3d191a0c3c72780bf1c2221a691587c890a302443af875d021215246b98d770d8a0cf20dac34706324e5c7048091000e018c42881b510d202fc3e488f910fe3a4c0488063068e4e5c18c8851036a21a405f806f1c12001c3af8e9112b70efc4c0895a90a30d1c9cb809100c621442808869017e3ca43e488f910fe14047444851868e0c649cb8e090122001c031850110d202fc3e488f910fe2144749ced91e3a32347088f2490a3024403180bf0f9223e443f87ef1c121d7c74883bf196a21440df87791e72004426f84c51e213a463e488f910fe0d1c18c93971c1202440038c8d17423b7a5d8c1ed17624b2426449eb93d63c92745d3971c1237ee3af875d1e823b947aa9237077e37ec7a54e89868e4e5c4c1ce0901223d5477289831c223d2a735ce4d1d3e3a2a708c429165532ee7918ea31e392e8621484c493c7016c09e44c983da07bc7944347800e0d1c26484ef1c360c6c78e93bd09ea32347a544c9868e0c6c00392831c121d7c3ae84c913c603fc6468e1b01ba3b2478e809b13d219e475b49e3868e38242648e1b1e3a0c6c00392830ebe1d744f18f0d246e03fc78880dd01364b844f449e389920d1c18d8007250638243af87170e1e116c70d8f1d0caa18d44f1895b81fe0372264c347259213244ad84ff1e19264e9648e8292b7140478e8ebd000e0d1c18d83fb072e024403183130c6a1e664ad80be899307bc0f18e9086ab0c2c94b43479c12001c3af875d06aa03fc26484ef1c364d4c1a389928993) (ReplayFast.packedGroup 6 0x1fdc3ef821b029a053c1cb85c5047d26060818175029901d60028075053e376a4bfc045002901d61a3934900e91016155894680eb00142028347055601d24bdc06500ce38ea03ac1af038e00146e78de91b8e019c188809503ce01d46fa84f50cf2374c8f593931bfe0b446e58dbf01c625b602086b0868f0d1c151894692bf0a7c4a3495b83f203724a3c0051bb5237e0ac812290ff10c422c486d81d6038c702485188f215923ecd2db05791dd62838774868f0d1c73147cf80a247f21a3c3471e0d1f3616c80e525290a0603382808f3f026c3b287630eba4b441654799832a198c0464347868e3c42361c06b2625177e03586c289931f3405f434789920d1c2ef46c38b16161c04645e385a24c62264c0050e361c3c3ae87190992032c06b81e10bc639947368dc51cb6025403383112582322473993931bfe0b2c16784f51cb237e4168801d00821ac40718e711cae1de40fc921b077a38cc7378563073a150463245e38d863c4438d870f0f3e0ef43cc82ab000a1d7c6e78dc31bea480c6f8839d0bc51e7e3cc84c903f20aac0028df5240637c46e38e4f1ba637fc4bd8dbe8f334b0426446c3800a1012264c005080a13243ae809b062e0b3c01187070d851d6e3558c7a8e0f03fc27f80dc8d8701d4155870f0e2e1954002875f1b9e37d46f2920312b637c2358d333014918be56283df15b5178e3bc8c6c89933b5c03a84c9191116ce1a580dc89930aac002875f0eba377c6f48df5077e19e49018cb2880b0aac6ef43478b623c6211ec8cf0fb1001e11e8e54800b001c0028e6286834d147338ed2847b19e471e4007800e4a720dad2cd0f5d01d62808e1a800b001c00280df00ea06d4656809701620ca42808eb2836b01d400280e7132501d600280e91c1201d40da823d068e3bfa11ec2a1036a001c704800501d2038403a80e701be1d7c3ae823d1c163c7404b84e31e4a19e44f3834109fe03741a2834b06922e8c6ca8ceb080a217c43088df23c50d0675f8f1d0ebe1c5c387875d0caa3c8c31a8d8e847b001c00280df0ebe38240da83bf130225fc03a823d01ba1c6c3878340847b1d7c65a875d19661c5c38784ff0caa32c435e8f1c836b382400280e900ea1d7c0da8eef1e063bfc3bc8d46836b00140708f2b054200140708f3500ea3abc0038e0901be1d7c38d870f036a08f47a780711cfe1de44f680dd06830d241da823e847b1d7c38b870f08b618d432a89e11b261de473f41b59c1201d43af87170e1e1d7427f86550b6618d46c78d930d5a1bd442840758a02386c00280e91c123bbc3b287610992001c2808e1b000a03a403a8eef077e38243af80df195a025c4bf80dd064e0d02002c1b5047a02c4002823d0eba13bc19492e6847b0014704875f0eba08f42f193bd0c5e0efc6598cb50d863d52317c0050bc64ef479445e3847a001427780070bc601bc3ba8327195618bc79184f11e4918be3ae84ef0db6001c704875f077e26045d745e3800a178c6338f288bc738240da85df8eca1d841a084c9882e08fa1a0c71b0e1e0ed215bc2290be908fe61b8706847b001411e93bd1eaa13e427a875f0eba388a11ec005047a08fc95f84f31dc908fe27b8ee4847b13bc11f8e491ca501d67698323146500160da800500ea02c2104c5010db501d698f8005868206d4704809100c61d7c3ae84c9000a4e5c73380bf0f9223e43f7881710fe01d411e85df1976399c26480910ebe0efc4c081bf001e041415b82d105aa0b4c74882088bbf08f403a84c90122018c1a081b5000a4e5c73380bf0f9223e443f87c711ee1eec70485df1e3a384479284e31a06382a2efc23d00ea13240488063068206d400293971cce02fc3e488f910fe205c3f78e090ebe0efc4c081bf001e041415b82d105aa0b4c1048e4f130508267188e191d6a0164104423d9d56001203ac005064e1d74280896c800b13241a08e090122018c3af875d00ea1ac405f87c70f921f2c47b88f911ce1ebc41387ef102e21fc406875b000a08f47918ebf1e3a48dc792931b165618b421292011e4108f670486b1099202443af875d077e32cc0df800f056e0b54317823d0f3e3b4211ec4c9012238241df81bf000204043af897f196a001c0319297263601e41cb895f02e605a476140058eb61324048806300ea1ac405f87c911f221fc704875f0eba00147918ebf246e3c9411e92011e421094262423d817e1f2447c887f0c5a2e9c3f040058eb61324048806300ea1ac405f87cf114a23443e688cf114606d47048007000a3b447638eb700e213fc7678a330bc61de42ef80c70a7a17944f540058eb61324048806300ea1ac405f87c711ee209c1a08e090ebe1d74436809b047a1e6406980db0c5a00144a3895f1b321aac6cd87910cde0b4424180310599257e3af875d0d7a1acc6b98cb2928f1f1c47b88270ebe1c6c387875d1e821de46cc86ab06860ed461b40058122018c05f87c711ee1ebc72e8f45000a480403e8f390916124c2438c911ea521b63ad8075068206d470480070eca1d7c3b0832b1dce3b7474480711bf61de44f680dd01fa106c6768e7a8f33026c05f87c711ee209c3ae87990fc20e5c11a8c37059a2026168833a847b026c1a0875d04791d6e264809100c601d435880bf0f96239c40687c911f2205c3f787c711ee1ebc1a0845b0eb620241df8ebf1c5a))) (q (ReplayFast.packedGroup 6 0xb3e04d82ce858f026c16342c981360b22165c09b0595208e04d91f8859b026c16645b78ebe16da348c75d0d2116e63af85b88b6b1d7c2da448380e2120a0b4c06d02d105be036816e82e301b40b8408d80d60232056c097015905b6036816c82d701b40b5462b8e4e18aa347c75d0d1d1a4e3ae86928d171d74345438f8e520e3a1cac72907290e36394838c838b02640e241c38132070a0e4c099039116ee3af85ba890b01c4242448780e2121a240c0710901207621c921c902f01bc8ef4815800a37c2406c0051bd920260028de48fbf00146eb47d5800a371a3e4c0051b7d1ef60028dc48f6700146ef44eb89d61dca232c32925f902fe05f9190873f205415c42bb81d604140c081cd00721ef43d888f90faa04c2080c6a30ee502fe3ef886d073e45c418380bf0202431c7e990cb217e023c16a823b12d90406080897f22b1049e74780788203024418391291f12439c7f383bf01d2073c01b82d5109d02fe8ac85cf03f20c1c0368093017e40948638f7b1fa600e4033823b01d20b5415c8819102e207447388f9114a1ecc40688290f8628cc94b833b014205cc09383dd02d200bc4f540bf8126173c0fc830700da07b41df82bb04760af440c88e7017e05a40b98b2a817f0c1c04983bf04760af440b88f90f922064473880d0f661e5c03381ed005e04043ba87ef01d202fc98d84ef0c5a20240e98039002a01f4232848b0906403a404c62d09de3ee401b801500fa1194245848320b51fbe7b681d31ec90aee0498fe7207a0b5408281d30576130c0dc45cf83f201b40c792ba873f45c41cf91588b9b185401943e791ba208a1cfc86d0fbe27cc2e7913721a208ec033817301260c1c03681ed077e202415e8819102e239c47c880d0f921fe4414884d0b9a064c8d490ef1f36039c1ff821b1d4e107498d80bf07ce17ac1cf86b5248117361df81ed00ce05cc04983071eda40cc07483ff04363a9c05f841d26360f9c1cf86b50b9a49022e7c5cf21a201b440487ef02222e8e029813c90130c1c049823b077e0af440b88f90f922064473880d0f661e5c0f68067020a1dd40e68f7f01d200e405f931b002a01f4277862d08421174245848321f51fbe183809304760efc15e881711f220a43e4881911ce20340f6806700da3db481980e907fe02fc98d8ea709de18b437086b520ca1b7406380d7101205a22e7c093060e01b47c490c721ce03a40f683bf07fe1fbc81e811102d205b4062914b174623e440b85ce9747018c3e487f9109a02fc1f384f70b9a451410d8557030e45223f7c181039a1fbc10b49f381260c1c43687df226e08ec4f98173031e2cac4738819057a2e861df90d096571ecc7cd904d146703a43de49f383f201b40b4801b0222264c86849ed89d648124f5c23b00ce024c40c881711ce23e43cb87b3101a1f2400a807d263602fc22e848b0c5a13bc24190dc93cf0f3417b499381de025c1df80ad045608a4353878b079a1dcc39487091c5e1a449b78be09013006c1df8093060e025c15e881711f202b4414880890db45c43ef913710da45624c8c3cf12f71a9c17b486d860e024c11d886d12f625fc7e990bf05aa25b615c881711f220a44b6497f84760c1c7fd90ef01ca0b540e78093077e0af440e88a50f861dd400080a092db0c1c4b6497ba1a208ec0498307077e25ec15e45c78b8e46aa4bdc0ed26320b4440b88f910520c1c877896d81d60ffc19d486d8476024c183806d01ea07e40ca816902020444436896d1fa6039416a82b9102e23e4414833b12f30ff4114496d84760c1c3ba8ffb03a64132443c2d505a63f823bac09303da0efc3ba81b890db03d490c921526321e2c1e684168fdf024c3fe87f9119e23e440d87ef1bed214e9838816909f4de415d48118f160f348f847dfa3222044866912f229e423404881ed077e0424033831104760e7415e879f1032205c47388f90fbe21340aa83eb0ba2461a408d13722b2434411d8093060e0efc15e881911ce2034033830706824a5a3f9c5bd04311fb601781428f9717c4116479f81221e7a2e7c093012e0af415d823905a24af488044c18b9e0cf40aa85d30fc613041f545cf8ba2173c98683ea8f8f17c4290448980e212223cfc1bf0eeb0af4261d37d0fe513064528852883b0c4403381ed26024a5c20ac80d11ce213a1a3c41d0ed610521a0d137047f0e7484b41cb90aa221a03ac8f70fd9001e788800726920d1a003cf07068e01d44a38095035e1c6c38781cb076e071c3b08765082e08fc26084c3272e0a6c1a0800706823bac74181f100ca03ac1ff92f52529001e04a81cb1c6a39043e383ff000d130e1a38075128e0aa426145e3811e039416c80410141130e3b087650836072c4bd871b0e1e0ef43ba8095035e071c728823f0982130c3e3929d01ae03142f18e791cee0e744bc93c5102222943ce8e1d020625fa2f1c1f11ca2072c4bd879f268e1f2c07583ff0bc64a523cfc86d0f3e25b41ff89f3252925b67028e9b1da60b5c4b64983802a4da440847cb92f63ae47138e9b275a08dc95c89808f8f072c71a8e411c72079c07583ff252a0b4416991eb1c791dd600287650ec2377c6eb9349060e106c3e34007a72e1d7403489911c9a1dd400347c7812a072c0028dd71b2e370c6e3806503e20ffc9a38dc1020605d46f884f3017e1f1c3e588f711ce) (q (ReplayFast.packedGroup 6 0x8ec18282b910324bfc65d44639b8a370c89b80b31b1e118a6e2c0ed0b8d370e07686c30322425a231c06701d6024c0f1830504760ae45a2939d10324bfc084814f0f2e14f42318421105246826e0c9f300f136fe1b183c29b3713fc2404d99829e48843cd4d978de63656377877285e70bcc178877291ff2f84075823b00ce0c0c04982b9117a20645a2862d119a4bfc9ce8079010213bc000803d0916117c27490a7239a23fc4654d93881e1eba675d2f10fa5330e45492c6996b0ca436e45c7816644dc3618173198603ac0f1823b00ce0c0c04982b910362d1497487fd273a41340e681050432171c0dd4cab829e4eac0dd4c67826208c611e879a816708c40598c67226d322620787af110d319e074823b06063fec16a82b927521f0c460488780f200dc7fd440f84764b5c13f839707e10be616a80371911096e9528cea846343bc05980e9226e08ec04980bf03f603bc443817304624ce416882f8846305cc07781fb01d200141e9904d020a061478791a904b6443c1188d1d081e13aa595c4310905221e0fd80e9110e3474595933905a232ac1fe89ed81de001478789ec9657221c02a80ef04760c0c8268a330f5e49bc5f082b8910f443c074830305a63232059c0b3196a3e6c1548303110e3fec595910e816743bc0598f9b01de05cc361c04b0d85096e11d80670606024c1698c67008a22f415c8819100249f43cb825d04b609fc30083610e7a100c42c88ad11c63646213861e92f300b40b542f992f20e7a059c2f9016632d60728ffa81670be487780b31f3527b64f6822e816702fc0fd80df016627940cd8511045502ce6c780b3226d2ec65d891ac816708ec18182b910324bfc0598cb5032a068482690972352041465dc14f0a8246aa65ac04b01be1b0a17cd137017e32ec17c90ee8fdf04440b442f98476019c1818093196a3d9416a88bd057218b440c93a925fe49f43e1827f072e0be42e78f7303d604240a789070a7a119c2778fad09121084218879d00863eaa17ccf650fde0be47b64cb583f632d4154819b01ea08ec4bc8d90996b3fec16a823b06060ae49d487c3196936460498c67073e0b547f04cb5a09a3fec65a82f9807e028217ac2f90ee20bd265dd137017e32ec877823b012607ec077933905a20e7c1fe822903363e6a5d2c303174a0ae26c7c2d125e532ee65d8f9a9ae710c424f84589a3b01540778d0385e202b267fc42711c533b634c8772997732ec661c2d3198533ae27b8906998b00b408d838f04ed32ee89b823b06060ae440c87d7196a41340828cbb19870aa48874cbb808a04c265ac1d5209932c63148458995b0ff41f84cab8606024c19d839f1056000c648c8cd00f1049e0f181cd0072049a3f9c0790f5e1ed403a87fd0fe606ea646c2390076322615c8cc300f10bee34d82fa98cf024c1698239073d2cae020823905724ea43e18b2a986f217c2014435886e10d43914be185a202b25ddc1ef115125fe03c92b112fd2ec619483f8975f07ec1144ba7900220623bac1d30ee92e861828b9f81ca010416c88f69657075c05049f38f6226063ca80a291ff14f4243484d857a2d1442648fb82d61d2c1da4775820a1dd205fd137000e02fc1cb88fb22f643348a7830d077e08ec1ddc2bd103249f413f43b387661c541dd48fba2b244dc1828007017e0e5c11d835510162d1415e8ba1232113060fa84c091f307bc961439f86060e7a3f6c01f0fd923de047930a8f9b023c3e646b1811e1ac23f0c0670fc114b639993368a5714ac29648ef80e2487a473c06925c923860f292ee8ac315842b14775861a1dd246ec09327111e66036879891a70c1c75348d1811e4e3a467c1e513011c1e03887069197079466248c783ca4c42460c08f19fd22f61858b9e80fb018c03e407980c601e203fc06300fd01ee031807a837302440dc427f80ce09fa052c08f01490ae604982b8837702440dd41bf812206fa236c06908d911ae034846a8143023c05044c7812a131a234c06908d111c6034847088df01a423741bd812206f2141c06705050a1e0338286850b019c142415580ca05520a7c065029d0546032815082a701940a9414d80ca0532262c0950989028e04780a2814f023c05342bd81260af2265c09509951fae47787ea917723bc45d487791de21da41ec8ef10791fa647787e8915f23bc457481f91f6207a3cbc8e70f2d200647388008faf239c3eb48a991ee3a523c7c8f70f1d21f647b88ca90c323dc43e485f90c2217a424c861109120de4308836904b2184412487b915221ea45bc8dd118d22c646e88bc90f3237443c48a791ba22c2381c8ff0e05229647f88c0911b23fc45b485590aa2232297c8550a5d228e42a88d2913b2154453489790aa225a433c85510cd226e45288d0900b22944024889919e222244cc8cf1145225646788948ffb233c3fe488b91f2222a3d0c8f90f411e4e47c879290cb23e4432470391c21c0a2e1c8990b85223644e85c29117226c2e1452f911a14ba444c88b0a5d1e86444852e802b1e8400a479d8f3a00523cdc79b00291e5e3cb80148f271e4c00a478f8f1e0052093c0e700c6049a4f5c3bf03da0c341f2435580ce0d524bfc10900ca4b624b6c09b248921b604d9248909f016491c482980e247ea13ac0f904e90e46394839087271ca41c9468d8eba1a3214bc06f052d) (ReplayFast.packedGroup 6 0xc849a7477580ce21c499292a52652002c14046c7812a13d4454464f812e03bc06e464b990e18e2277c46b036a01f2260c60f0d15118e01e848f08d606d403d43eb804220fa1ddc1fd0232070a1a0c6eb06b90be6050846304310bb608f81c2857b07c41ce814c857703a4185823b05f1096e29885b4847f044c0dec1f7038502be34b82ba814f070c94d81210b6902068ac8081014e44dc05780df1ba6039c07090ef21a205cc11f8ffb01f74ce402982ef05d902be86880fb1ba644dc1858067012602040b98341015e192c088820102d205ac8d590ef09820e5c2ab81e904b502be0538081226e374c07d919102e60d041dd80d9040604448778dc1061608ec03383bf015e06f415e8397103205b493e84c10aae0fac27784fb09ee4742277d1cf09f2475a1f5c6ed01b2481c3168280877737041858067012605cc1f5811102d205ac1cb83bb030e4a0427781bd238647142ab84f7237506f6185823b077e0af440c881b24fa4ed414389eb0c5a08340de86ed240d0fae6e0830b0476019c1f583bf015e0af49d487c30c9e05ec85884fb09ee42cc854831d0e0e025c5958fc68c9f0efc185823b00ce024c83b879f21f9173630b85cc87770c2c11d83bb21ed192e877817b212d130687781872351104e325864f0e450eee1df83ba87d743dc0bd90a087cb1a646e14341a09a060487740fba1a2029c07d8dd3226e02040b983e508262ebc0538081226e374c1f2841307d607840fc9191061608ec0338093077e0d048d584c1212d0fae07d8774837b0c2c11d8067077e07b405782bd1032206c93e92e9276a0a1c0de83eb0ba61b1c8eb4413861608ec20684128eeb05cc114441388264642176c2ed1b890f9607d823f82e60f940fc823f081a08a211fc3e503f203ec0028173232208a411d823f0ee9130608484c09327035c11443e593da425a11fc23b06160efc15e881b276a07b41fe83e5072e08fc0fc81690036264a4f6c1772099213617787728fb30c6c1ae479f82120e74260c4c10f3d104e1df884d1b8d103e21e843b0e4502be049830d077e1f62040d15921a202046e980e11ff602046e980e7014e02bc20790ef081a07ec99c82ef13d9103e05780811ba6039c89b80b521de08ec99c82d10572206493e8355072e173c1a09190815f02046e99137014e02bc07390ef209a0c6c0fd80970e0e02d4206840f0f5e00e403f91a1091e13a48cc40af8102374c05780b5226e413408280391bbe4642208c41308221dca6efc23b00ce0efc15e8819119a49f43cb807f13e21084245845d0c5a46846edc4ff0905364e2508486991b4ed44f54c898222064409e48878b8a0862040c08122b11fce1b7838c810344dc0538dd3010243443f992c903de078c87e47f38fe6322444387b10f2a3fec8778b2b806e2caa644c7f306360c2c20681fb19111fce646830b1b261ebc11d926f05720b4487780f10fe64132078c0f125ed373e036820101b9364e96982a7221d323618d830b081a07ec6c992d326ee443a040d0d11ba644dc0538c8d01e203ec8c88dc1061608ec1df808105791dd63ba8ffa991b374c89b830b0476029c6e781ed191a401c01b80790f5e1ec49378795057a06c40514c8d83da3704185823b191a4ce482a8105007201e43d787b124de4ab415e81b10261373e05391371ba6373c185823b1bbe020415e83bf200e00dc03c87af0f624b5c3ca8355072e376c82a85cf21ee2cae0e780a281030c2c049806710322d14466927d273a01e404089f109de00f401b848b08be18b48068b2b201d377e05391371ba6373c6ef830b191a379487b87f325ee41526f4c6990d211fce0828039039a1fca6f2c09700da0c2c049806703f24ce482a803900f21ebc45484ef01ba0c748e384fb2389377e185823b0126019c1df82bd10322d149bb88cd24fa4e749698079010227c4277803d0916117c316911f165644826edc1d301451dd63ba904c9b9f0c2c11d8dcf21420efc15e8819119a4b4c03c907d006e376a6e7c30b1b9e4acc1ce91909bb74ddc7e34c8d85a20bb464691189baf063c1144dd3814e0aac7cd495b80da256a6e7c1ed03d642826e0c1ed03c643da37bc0371b811bc637b86f10ee5372e070803700f1371e1fe89eb072e173c1a04ba784720ae45d3825c9b8b04f40a281150719370e36e86db1977183c3484bb1884611a2053c0a722e12e96088817088cb080403684648d6b05ac01784808b8f086405184638f2a1fe2053c0a722b10eb621a8458873f0ec41d687228577182434840bf8fae1efa059c6950d21029e868913704760c1405f82d505724ea43e180e50166073c05340bfa1a23fec05981e301d6024c89b830500ce02fc2318f9b057605cc0c0818702f646a48269097040204440b4816b072e155c8d5825b86aa096c8d042bb83c60aec2e3909701e6080402980eb015a08ec049830500ce0b4415c839f174a22f440c8b4507fa49f49ce83550d6a0e5c5d848ffa45e08622e3c0f30b8d1b0e3148d728b8f051c15d805303c623fa15dc2bb2099118e04b80b303c603ac89b8305017e03b4025846302e602342e386c31975363e8ea84fb23a532ee035809300ce425c100811102d20e5c1aa92a5120e13bc06e8329235a13e425291a08d8705f425e91a888c7118c6e2800101da02cc89b86c3033e370c0f191a91b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x354061852100de01b40309133212643ac79586f501ce07948cf916d00f213e41898635119a4ca4006c775001a11c2179c0c3002e00dc01d8fdd1e123fdc88686f305e602b27eec025002e116427486291fb942f629e807100da425487680e71fb6433c08488cb24421ed403c8037007a3fe427491969fb703440a24be1860a2f8419f40bf83b202fa7e8cfd1217a074c7ed4fd183b207347e851218e5a1dea88fc4d50d1541de2bc89c49eef08dc83b4f6987b249ca7b3c42909893a7e0f58e9e87d703441f543d787ae0f0a7adc66708b1205603588149eb320c41be4f578bf2187a781cf030ead1bae3758f691eae073c7b346eb8dd63d6c0e98f768dd707640e68f58817f028c05f813089df0c4c1828fa10dd63e4a009c013000613ba88cc3cd06a6107a877c06d00d643ba887c66d13b5118e2118462a20b386c71d510190ca112a87ec06b1f3d43ee7ce817d1ee143be86690ef1ed601b403590f782ea3dc2877c06d219a01ac7be50e78042005c09e50cda19a05ec0c09014a19b40ac0bb907282ab0a1c95b81549cdb39b40dd50cb82f643ca377c0d501861bba863c0d1018608aa85fc17702f640d2859d1a50c6a46ca858c071234942a620090a790be24224b1c963123541f6338907ca14301c4036806b212a3e640bd90ec91a300f424788d0a11b1a941388e199c320e3283ec66d01aa030c2904f2b81aa030c7954775860a1dd283bc3050fc1239e4738280a0cb07ac0f6925ea0b71c74390824ca0ab07f481ec557033205aa819c423091a11a2816c23706260a02076c04b01da0232812c50709053be61928ef891370c240729328910b131c364889b1109407e2d881bea01f07ac0848154a01b03bc05650078a663fbe2208722831f063c0b54fe186160a1a7efc4cd04b532ae0f58109039a05d465548a38c6a025433c823b0fc20a0445e8813066e228c3644fd79b821d5a286c587075614327e9cd430b7e2c5a7e6c8a5105d3f1e5fd8b11025a294a4b1c941025a258a7dcc06d02d6009c06e4fb591d622b430f4fad8e961c8a7d5c78b24513e262fd861e9eff14c42da8e230ad13dee0fd8e669ee713542764f6d8e96157a7b2c5fb1156229433d4f558d5617fc33d4f53811606a27a7c3df080532ee04e809b19753d3620b8f4b865a1b927a4d19f1f42123c8d34f459f0e44cc2479134915f22bc46c4f418bf6188470dce1b11693ce604b809b0d4a09c417e4f3584ce0e52799c42925953cae37485209e53198414b46ef8dde1482793c5891d7d3c9611281a69e47089420f49af928a16fc4b389ae9e4347a43be4eff813a026c05780970056006434c8efe9e330f8c722469d8d3a1dca78ac6910d261a5436e4f118d521df2786d02b203a073c7d94f0391d620c49b04eff89da144422c4efd8c423bde45388349de723ac3a94eef86c204b41bf48518e8e2142365c4f50d96226c4834eeb87c60fd2773c2d705a63fba772c8eb10624d5a76fcfdf05aa44124b3c09d013216e248fc945123e04b44b34edd8e7e495231ec63d0e453ade1e78eb69db722dc423458f8b1e3afa76bc5fb0c413ade13382fc9d6b3ad475b4ec99d923b5a767c7331d9d3b6611285f49daf032c01381711d6626ba769d05703a6402275aceb5205a074c7eb4ed1a49e240a75bceb721713b3e1d387550f5623d2766c2a5083d38063948e009d9316fc4a24ec7a1b243e40e790089d67027404c8eb29cb300dc72c807a9d871ccc1b483d524bd3afe3a188e49c670f347194eb98e86163c9294eb7a03e07647e64eb5839a073c7da4eb38a6216ea757d04f21a6074c7fe414da5620532755c24904961c8a753c0930606241a751c067046e1e3a74fc1091cad3a6e71684dc9d2f025427988a89d2b04e41ca4e9383fe070a748c67505913a3e39a877c9d1b07ec06e4e8b8a0e121a744c241058d0f061e088e2809f013c04648fd91fa23a2742d1f50ea50eae03683aa8c4717ec3114e8393da19f273fc6e51cf71e9c4784e799b82479273bc585112e1ee2739c1cb00290eae038856687470e8c37d83aa9ce316c42624e6f8cf2131a736d2e90f82028a0dcc1eb021206e2727c0411c9d02869c680a09cd7011c0984e6781360c8406e4e658d321a3272ec0e900f1396e3c987b09cb31ec43ca88c09caf019478a4e5580ba00ca729c0f50342023220ac6110e921c8a1f4c30d04760e74143841507d1394621284232305214e181833b10a64e12727c2d9014a4c2419f4e4d83fa04640b84e238a06388a724c74511c9391e926885a9c8b0ac435691629c830f8c93c4e3d86360fea46dc8db0ef938ee2fc86209c7318e471ac88d115538ce1a6841e9c63099c1c64e2f8f0a1dca716c5310b6d051608981c2827f051400d813e9b2b1ab43be47818e4a1e046ca4e278d2a1dca711c4390905387637f86229c3720dc1be4e198e3e18aa1e3c3d9078d385e0b08e138e9615a2708c74b076d382e1e5826d072938263c387729c0b022c0d64e0386c20f7c1d34e0187961dca6ffc36f072137ee1e5838e9bf313542dd4df7908a49349b04df58e9605841db4df18c121a2a6f6c4d50b6937963c48359083d377e19083f69ba71c9c0804dc78c1a182c0194dc1a6ea100a643c36307912ebe12082c89657025404987c293db23b446249eb869a105a40dc8ed0ea91f0e2fd867e8f3f) (q (ReplayFast.packedGroup 6 0x360068005085601ac2f88f7c801b0034002802508560bcc038806b03d2251c6ec8f6b1f323e5c27b84230dde1bcc7b184eb206a0f3c7b746f38f8a01ac0308021011e038c02187d106223e5405181cf1d263de2377c06b00e23e640368f710a9213dc06a80d310e611c431686350dde3e82275c5ef09d51bc673d86e28ddf1ba436e400d800a01bc0358f86800b01c4037800d226a1bc401e800d000a10ac17980d100e201b437786f30bca17c42f7890b01ce07a482590951e161dcc7b783cf028a40d447f90cf039e3fe2485c07121d91bce379800d085601c482590ed033a431a379c0d50186122c29086e10de200f400682f300e2018410280e703d2428479586f500f2469c37987af09f60c4c48788a891ff05ec47f80788ddf1bc401e800d08560bcc24580d300e201b40308023212a138437781f32342428487686a70d32025427980e70592455c18592ec8ddf17c437746f1801a00940389196873723c43ab400d873600342478025085601b42f886f1202e05ec81746f193de00321cdc00d091e00940b9806d2126431c485400d891e0bcc27b80250856122c06a80c300e201bc03580611a3a07cc2a491330736148479586f51e9245b431a80e9001a00021cdc06f226615240f984f70ad6018428a85f1123643ac2c5859501ce276c48686f113ba0e6c73f87569fb7176c72fc89d0fc934760369092996317c487549e1856247824e9c6b30c6d248e3888568885b1acc1ef8e8e804b0bcc03884df004a412c7ed80712342433c2dc85b11359009624584df00d610ac179806d004a3dac7b88f9b0a9210b48738fdb0b163de42dc85b113a510b603580d50186148465886f51fee3e12012c9230916009400b84df08b210ac179806d085a347423085491fb6425c83685b90b62196c4f0442d81aa030c2164d1da1ce162c4d34923891613a426f806b08560bcc06a80c300de01b40309015207641347d981f30a9200dc0708cb1206e40a482286f50a4217c40d190ef1242096c1f589230b6240724ebc9d51f32124c8cb49d5892212347cb4775891e466a378c4f700c207cc2a4890d000303a418288a91cae1ebc00080788857275417983ab09160354061807100da10ac2908f2b0de2124484a85410ee91bc61d5807100de01b48d19099227246c42a486350cbe275a215c9d500e2001437882f3075601bc036806b00c2397c82791a3213244e48b984f7091e10ac0f98549060a03a48cd876b121a17d445482ad0f7618a468e90631ffa0b444604e5f80e20bcc1d580d301a201bc036806b092245bc84a913501d207cc0bf8541060a4acc72f8921072e463c0d5822507e1275637882f3075601c4037806d00d627544a38f931f323e1c7b88f9d09ee14fc246830503e63e5c27387750a2a276c2748f631fba03440618021002e17cc8589077045142c6486806102e608944c6833506721ac40008e5693ab01ac7b5477589160354061852113aa1b842bc910f13b91bc603586f11ed61bc43ba8491209d1dd6038904a8de31bc43b5848b01aa034c0618021002e1bd429085f524160f3c0a146f1880a0bcc1d5848b01aa030c038806d00d61dd47cc8f711f3a376424686f11f2e148427392051fbb06ac7ee8f7c8eeb10141d5848b01aa030c038806d00d61bd4290842b2346425478584930a8205fc8cb892109ce48140d5442b8756122c036806b091e1244215909923361524273920503561dd4490505984761f82179c2f320b243f2831c01700460e2c13b442b88563cc282fc30b13e141668588491235d40e647e934ca0530c1411b82d9205140d60618017015940a635880a508be1efc93e8280a0371ccc7ddccc124ad3dbe0108017028510ae01280170e4e1162179d0fd05e6123c85842f385e610ac873819d21e510ae4f7919d01ce13a47ed90d508563ffa4f7c021002e05cc09e442d8cce14821d0c83124ad0bce038905f05e6122c1d080d5018601bc2908f2b20a640ec31a865f13dd0e8624583a1091e124421646f78cb61162216c06d20ce406c82c85f1206a42fc07384df085a418c81484f108520fac2d184c5110232c446692d3207110b607384e91f7610ae0e786f6874301ac7b7439b8c6a0c4c994932508e20044216842b067a0e841cd90bd8ea241f638188e89fbb05f42a1892085e71794179807100d63f747cc50779c0204ea7eec2f309160354061806f00d63e1c2908f2b1fba3e82820c71d0e2215927fbc24f00de01ac1564fdd8c6a197c4dd4885806e4bb2179c48b01aa034c061807100de008c179904b2076148424786e12092137c795904d20a613c421483130c6a221433a8679059e4102179c2f31fee06747ee4ff7a35e41f483b4fdd891641f42d042f3891641f403682f302e615ec2d087749eb7424c485c17b21d51dd684c817b21e10bce245907d01aa030c038806f00da01ac03082f3035624b448585792346426489c90f1091e079429080e723361d5c37086e90dea137c47491b122e646a48f484f9062618d421486cb1cbe1dd49ac847085e70bcc2458815a0fa165a379c07100de01b4030848f007a44d484a90ed22de0c4c07381e500f21ebc3d887b70d8e1e5441691a10686138c10880a31ff10bce85e848f0916205406a80c30a420bcc3794cb1804a005c65846f3891603540618521091e14f401280171eb6) (ReplayFast.packedGroup 6 0x1f1603387c49ec707bc80f479981ea1e62093c181024d237618688dc8de700fc3794f438f1244620c7c1f9031d3be61008ef89e7f046482a4f3b87be498a460c0e111813ce63af81c9005e1d7494d80d909ba07fc0034df18d2e37c2795c3cf1e713c9e3c18f2690470c7c4114ed380aa09da762c65f0cde120a009c63500253a460488093190d0b7e12a82de9cd323b43a94e5d91ae1b92728c58d0acd392e00d802f08b138e64f687549baf4abc03c4d1d8e420ee2236c42308d9239e0b78ba50359004e00988e69a0708ec7f04cb180b2050a656ced321b1324639d87310e6e36ca644ca4f0b7e28125f0ca331a461aac6934a338d661ab468f40a1806e02824f8c92f0f5a24b24f7c199097203b24edc237062209fa4eac04d191125b63098032921f10c46cd490d8c864092485c24712d9028607080a100f123fe0fc80ef1bad234e1e7908c919f1a6430a84d30d15228e01c8e5c8daf08041fc46d58daa036c36b487d8d661df4481883d11760e9437f8638902b17e471d86b31c71202602b80ac900b15c42bb8d50896b014425a808c900308ac7d582288f6f1cbc2fc8fb50ea51bbe83e87528d931efc400825c87d71c2c382856885e716dc26e4025807e0092171c80b04fd0af6405828081ab1e943ab40c383ca03ac72b40b98bde1dca030c08f012a3f9a011c3091151001606880c304510006002806b00460184000817702f23e72000c061000201b40358f7109224262030c023000a05cc09281a521dd008e03580b900de3e1c00080231f2e108c03087e50dde3e7a030c00100d6008c05c848b13aa3e7403085f101aa030c290806f1f0e01b47b8800502060af47ca8dd9128e03446cb840b045d018603580b9000a01b47b881031efa07940a7853d07d5008e002806b00da02e47b88103000213a47b1803f09be3e6c278842900461f7436481eb05e63de2011c08f00de01ac7c380d300c2008c91587950f261f1426382371f1e19d47c282c905a20b8c05280e51f251b2605c806b000a01b47b8848b00021b24081814f0a7a150c40a8f9c8d93001403580b909d23d8c01f806d1ee2040c3648f7d07d60794379853d0f7e4bfc0a746c981720004002812500da01ac2f88f9d03520eac7cf853f12410fae035806d01723dc40008005024a068c49085491f3d02e605c80e901c2000424783eb22da13a47f643eb8172039c0708001091e124424580d501861bd429083eb09d232c48cd43eb9faa17c47fe40bd900a097205cc005007201e43db88090f621e543d7887d000a00e400084910916035406980c300de01b401184e90172420484c8fc30be2148479584df0dc21bd484e80a5212e422427c863506121b2433c82d10cea0b2484240b98f5e4bc400280390002124408188a30be2137c467814f02a202e405e81eb07d60bcc86843eb8f5e218496687b100de018421484c508e21e4c2d1827b07d6430a467c48b0a7a2052451c06b00020014092806d03520eac8d78549124120260358005024a01b40d1891a8fa307cc2a4814e8f6f1ebc9788001091e1244002806d2336424c08187b70be24674875854911951ede000848f00de44cc3db882d0f5e21f496b848b01aa034c061807100d6008c2908f2b0dc21bd47a4916d09f218d4184833f13e21b241688e9122a90006002848b01aa0344061807100de01b43e88001226a42540bb88090be2148479586e10dea469c8b7830901d228cc3db882d06860ff411748098fa200140368071212a05dc0358125234606a41d5890d23491b1e19a8406834b17c4863400180e2000487640bf83ca039c47f400180020794036807103d242b2000c7d1000a060407380390916035406181a50a421b1c4518001101201c40368e4b1c1e040c05f400181aa030c2458521030201c4036806109d2138c40487251c963cb479d8493012a3cfc2cb86f50dd214f477a8f4309ea0002404c07100d620246cb48a381aa030c245852100e201ac404806f1d8a365a363c48b01aa030c0d285210fa20014038806f0d8e44d437a86e10302039c01c80d301a201c4036806100f21ebc3d887b725e21e5441686f31f8a3fc446788d3060a0d0c1cb8cad20091b1e06a80c30916069429087d1000a06040738039002e13a427180790f5e1edc4168d030dea1b84073803900e201bc03086e91146242c8a2914706121b1a485c0e70186005c5f048a380e2460c04a807100de01b4896908b2302441c0818e511d4506963e880050302039c01c81a50ff732443fd41a58bca1f44002818101ce086403880050fa206940ec8ff8834b07340c080d1004213a427188a31216069441f490d8a8224820d2c4e300e201ac40481a509d71c2c2da41a5824a01b403584eb034a246a485c07100d6202473490db09d6124c86f48a38186005c05681cd0302039c01c80d100e201bc036806100420bac17881c321ba430486490db218a41c421292d302061f143d847d180e201ac7cc46f383b21bca3e2c09304761e4a379c0e3014513be01f81d3026110ae3eb87f085e7034401081c2804b07642e3400d807e038c05f400581aa0034061848b0a42001401282f300e201bc036806b00c2251c6ec8f991f0e3dc47cb84f703e615242118f2b0dea13bc7a48f930c6a11c4439842b1ec6138c6cb8f9b206a228c1758f8e8857023c18280e50fa1))) (q (ReplayFast.packedGroup 6 0xddc1da53919dca4d329c7c3d91fed4e2e03680d107ee0eca9c4c72f1afd44868029120a7030f7c3d6537f8d361d747d5537d9a7229742ba8d16a6f70a9c1c6537987a636529b9c57714b14db666a857714714dae52785771a554da61ef83f4a6cf28742bf8beea6c72e142bf8a10a6bf34442bf8a56a6bb15fc5265355971a15dc50853539a2215cc6995351999a15cc66a534f9a5615cc684534b9a66295c2ba8d10a69334dc52d85751a29360e39687311b054d1e396873318f54d0615793409afb1cd46be534586ba0ab29a1c31705594d0625f867ea67b031c06283f8a66f10c424253338bf619ea997c14921314cae988838ca6430f7c200531f8d5a39fc93350558d56415298ec3352151318e39b873918c54c6e853877ca6331e0c2ca88e4a62f145c28480dca62b15bc697528f84aa4a3a37dc6fb0c414c4e3a3872312db18444b64d9f9b3e00ca448c8910a994abe80292ae91fb1cb447e439b8736188270dc56f1719188e70d8622a62309841358032a61f47dc1279234a61b0d8439c87eaa4ef1d2c93b530b8a661052975d2eb23b94c2643087ba8737229c1cd530784d60e4a85ec73321794c0627a84c4a3eb1d448fa8ed69e433c8446a4da5899222642ed4da3853a0ee26d0cda11b46369297dc6ad20394bd63198ed69e5316f45c74a5f9e520ab22e4c5c90b96297a80ed01d25df17ec33e52eba5d63b5a60bcc170d563062975c82511694b9e1b092e584aa3d02971c33523c64b8c2004e479c8e0dfa3f3c8310fcd4b8626685b88ae34b84683857114894ae639892b88af715ec68a52e38f4e2172951c5330e4542c695190b0a5c315b42bd8a4ca5bf1ab48794d1b8e6a346a96dc3350dc94b6638985baa5a3223446a4da38d56368a967d2e90f354b2e35686e2a58f0cd43d24e839d061d4a962c7390ef9354e6a985791a2d4b0e6a9857d14b921f639c887ca5830d8439983a4a57703040678520a57317fc35591f0a10b4aec84292b8a57f4aec68c8a5b257b201469b52bb9a5a35442b98d0aa57334dc2b68d1498ef1cb4399872f18ed4ad60b583b2a56717fc355867c9a3315f42b78579148d292652485770afe3462524ca490ae6298261ac7330e6230d28aad15509d94ac63969270a55f1ab489052ad8de2499a8d9c749236542a6854877ca557174489052a99cfe4d32953c6b30dc54a8e9a688e923d2169490f52a18ba21dea94ecd4d0b822c5294bc12d07054a5623089d2a5270954396928fa39e4d3237dc6fb1c354a2e2e08ac2a50f04b410690be9b3f1d2430987229b1b36342de8d9e9af317442e48d78a50b0c841644c0ba50a2ae42df8c0aa50b16f42e08ab6a5071884940d1f50ea1304e60985c1158149e60758f76a4e70f7c8f2912f11d217a48f49262a4df16fc5fb526d8d7a461c9518e8e8f4b1e943a95245a48a351a932ccd724bf16fc57852599a8a16fc58c524f9a7a16fc5885249a49216fc2de8b0ea49334ec2e08b0c9d0b3a147c452458b7a354a91cc05d08b142c68589186a43f1af439a877aa17b0d8485e521d8b961dea905c745076947c6230857323e1480e46291fd917618da8fdc8ed235947c68f88754a3f3223447451f191e222c431b4efd84aa17e477e91a0a3d717e439791f6a3bf0d8439e8702a3af17fc35e9054a3a317046a851cf91d620c41be86ff23ed47362e08bf8a38f17046a951c5851e0eca8ddc7490771458e8b191e48b671d2c0b0856286b70d6c2d944798e8e11e42af51b385260ed28d6c72f0ea546ae12a91a186c20df27f7c43f1fdd461e2ff86bd0cf5460e000896ea30313ec3c8517b865a0bda85fc3df217d45c62208618a2df1af47474c37986e24228b6c26905ed1f6e3ed8c4ea2c70d849b151598e8219528abd36106fe0d846134a7184220834538504d879a41328aac4fd09b928f651e8af494170844505514f841a44ba40dc8450e5a206a8a5c3cd1c5d40a60729028a28f08448a2c3d51cf1268e00089a2a25f0f7c73c512d8366321a894c1ff07ed4466017801f0281443e2998032a20f4e543a850fd86a20bfa879c73907be1df2875c7470abd1bbe2ff872f0ddd437e1ec934d24a236fa86ed36124da4d3286dc50506460b3c01884dc9c731cbc71c8f54a1a34284802d0051205433e2c5855ea1931c74388855ea18f1acc3d650c583fa4a62860c0fd0a4142fe4199256a1631cb473488c4a15b230c46b86e29fcf0d347f350a18e6a1acc3bd50979ace1acc6af4d218d5a1af4690508d843a10626d0c6ad0d7a3682845c6ad0d7a3582844c5c90b9634aa60bc6ad0d7a305a842c56f0af2341a83ec5350e4541de9ba875291cf239c0d54e2f8e4a38ba838cc8724b24d5a831c6ab1ac923f647e8754a0ab118431b504d869a0bfa692ca331a4940d635687aca03f20dc92b501d916e24143be427388ae09cc3155017a08e414c3bc9050a00b23b49a64ff78d663a3a7f8c1f701b93fb639691f69fcf09a417f4a3d841e28f24cac00113293f86697856d1a193f762b68d329f8b091c18f82ce9f6b044c0a14f9b8ade29327c9c34f05fd3e3e1f1933b27021df27c2c6b31dd53de619186da9dcf1cb43998bd09c831ce472042f981c60be2662c111198923de07288f6804b038c01249d38e6a274a76fcee71dbd226e047889a87d307c41f444ef820a13ba6d7c0411b5d) (q (ReplayFast.packedGroup 6 0x3d0e3a483b492931bfc1af930e8f332bcc58f8b33166a1cb458188e9107247a447888eb108620c44a489b1079a0d347a1904d05ee0abc8fe8b3105862b8c3cc83f51fee36fc3548b2f1572183c2608e310fe60e541af871506e62b3c02983a5006609e421c86548f332bcc1e983e3159e0d1c37886b3165e0a4c15683b300961e6299cc7a70dc547f635693e89e87093c1339452963f2c0c4758831163e2a848fe8ab91e86093c9ab8ae29e872c7c55083cd06b226c482682f701520f343c48f43082e142c7bd51fd879a0d643c48267283a264420b87f303f60c841fd4b1f960623ac4568b350cbe2cbc3c4872d251e38ec55c824f246a1c6c7004b03a83e2ccc9a68b350cc219a43388b2f165a2c0c2fc86b3163e0cb415586e511ae236445688bb0c3e274c222845b1e9214049034b1fa83e2ccc9a68b350cc22cbc3598669165a17e43c28b1f15425144a2a86e51fd247f431083cb116a2b8c55c883726ad3fa6550825505b20b4c55c83cb246a0e5420b841f06e24ce44368fe8a8ab235c46a88ad23d238ec7fb825507a62ae41e58416a8a35144599941f8cda507aa28d451165e093c359934d166a1e143348b2d1c7618cc45a88ad07a620dc46b86e5065a105c1e5945395c64d5c55c54518cc2507a58fc3cd069a51445968b1f049e507c8fec6610f0a2cbc20b83d30c6619b459946339fee18cc71d4b1fa8a22cb41a683cd05fe4d3459a86610f0a2cbc20b841f0e6a17e41e980ef03f608ac75c8b1f0cda19c45998b031fee1acc23091fd12055146334941fa69a2cd29f4c5fb114e22dca0f862088371ab49f4841b065a4aa2a27c75f1c0142b6856867aa89b16c48614ed18e723b44931530383ee026407e9302a8971094024879a998f018c66342e585ca1dcaa24c039020a073407381bb22a201eaa23c1f30a824f72819c4f72065511604d831f01b9510e278842908d1510608281e303750b2e16582c704961a2aa1fc423091a112a7bcc6891ef150f6304868ca86b50d442c543ba2720e748c9543981d201f2a1bc363256125d61ea942e92df01c4036897512de394448a50cb84fa18e24c6c98d07be25d27cfd09b21963e7aa1ac843285d50ce4d894318b822502a17c363078948be0738217245e01eaa16c1af267550ae4218c86a853093c71d4e7b9cf61d4aa13c06f00da1c7c38883b8a84b0d8c38154239f0e18d47cc4e5b9cb601f2a10c36907aa0e92a0fd2ef049e0abc17b49db865a105a4c1c2371306276a7f3c3cd1fcd42363c2908c902b1cd440a541982ea5062881c695220550761e58de484e71a9c13950db8d12436a6d7c0e51b5d3dce34c8f72831f04440c7541b8e8a4c62814c06920511b2e04a86caa0cb078c8324341863a0d0247cc09111f150660f293dc800701e400182809d3f024474f54178b3a3c4aa0ac04d011938c61e78e30a8271aa43715411879e1dcaa07c373071d503607e92fc9b8337043a9540b86c6502609692709c8f391c9e95407811605842c681a8a80b34442bc8d4ca807413c7ce81772131500606380c90db54ffe06b80d90db54ff634688230ca92e868b991111ffa2e8489c53fb812e027427653f9813202742dd45c98b9249129fbc1650ac54ede84493b6a7eb05641dc45b382c216cc3908e10a7c31fc497f900ea7af0f645ea53898c1a098c145837504994c9e38f8711076d4a8e145824ca2a34b543d84d7d8e5a35f2510c3d9144145369eb8c5a9b1307dc41f4d7980b60502682c377107d172e6bc85cb1b11332e6658d04a2131d2c9514c9199224e2287bc36f08291b3e367868c85b70ac416d50cda19a3df487b8f6a9f9b3f3433e47dfa64e1f7a881c6cd0d1941f63a3907c9dbf3b7c8a64ff3a2b645cc16a8ffc9fd702749f04fe39fc645447f982d722113f8e7f182d305b23faa7f1cfe305aa440a9f9c3df07b22d6a9f8c3d907894fbe18b82ca9f5b14c47d653ed862e0c7434653eb862e0b1a9f4c3d307e945ae0fe816aa21745ac7fa82d922154f9e12082cca7cb07f408c8168a7c707fc41f53e1886600ca9e2d3c519394f7e06d82c6a7bb040c0a753db86420b3a771cee3000d4f661dc83b5040205aa9ebcc510af23102419c83306f94f5642188e30b5e0f126becc911af94ee619486de977b4ee45de4e038e72380a665cccb07aa31f29e9c3d908054f461b78fac91f723ec1d953cfa3264f368d7877923614f2e08480c2918f42647ce91732272231c878539f8e9242243914c3fa73e30fa9e4c3d918394f1e1ea8cc89a3310c49d94a499a3229229e2c579191d4f0e1dc93c1823a1c8a9dfc0c7018a0fda9ded17322220b4c8ad53b99b720ac466553b78e9641f29dac6910d9e0b1a9d9c37106e600ca844c37521114e2e03780d327154ec60ad81a2a1130ddc0194c8b948a15f46854c3f99160f8c61f4d7587724ec41da45cb8b9635d2530d08914c115ee52d857b1aa14ec6190820107ed4db69b68ce2a75f1d2c29a83770e45152e29285d10a95354e6a98d70a75b3e740508ffca74b3db43a593a38e420ed2610c3d907be3082616d0f3185a1df29ccc3d9273134ee8c9917307fe43c2536c3d9078528de1ea8a3694c334b42e88d3a8b93172453685d114c14e8664083e318654e7e1ef8c2d87b230b29cccc990ba2326a9cbc74527254e5608a81170e45318e3968c62a727) (ReplayFast.packedGroup 6 0x34c46978f4d1a71133623f856b08da022c092943f035a06a40fc8223044a037494c84cd24914a6623f808b024a15ac0d4870b25320eec2dd529988fe022c2b5812508da06b41129248a04707e4382870b005a157c0b845e7894611fe23694a30ad6179c23f827513530894811447f8ad604940d6822504461c9484287270ce611fc29045e788da15ac09287050e4a1c2c2f381ad044a51fa2f3c76f0ece179c3d0c2ab083d179e2b587050e4a1c2c11281950aca4212236c46d0bce02143d094a10e4e1164219842129461c9433982a905460aac3168e9d1d763ba47858f0f046e0c142788281264611c23d0c7250bce528c23687a10e4e19cc15482a305563a7431692991e12011439387291a5e26a45fa89a5088e094c75d8ee9060a0a04585880b02561e4a94cc0450c5a15ac784848d1e163aec774827500ce08dc18294ab0502202c95287951b5e381c2718f0f04b60254212879d0206041472192991cc11e86784846d0bce528c0b987270e1a1c943948d071a2a2fbc68686fb04a618741bd867305460aac3168ebb24ee3ba462083050e660a043a9880b101e23ac44a88e30b0216f408384270f4152ee11b94b9860a0a02a5bc7b1295f1e54379547f8abe4212236cdd92946179ca5b817308da375e39387251e1219cc6eb8f0b092201fc3d784df295d375e31694a10c86192402b805d1e363aec7038e9d205a03846eb446d824a15ac0d682051bb2528c2f394b702e61c9c39287290926341c68a8bef199a343403f947f0f5e19cc62086fb259a4b5c31694a504a611b41ed8f0b0502192475d54b7807200fc0238de109d236f2a5ad48f172152cea478a9aa9630a5c15654afa59a510c78745e78bce15ac382870b0946157a2f3c51129461c946c08d2d1a6e198c69891ad11d247a469c85e7214150fea1f89a6a95b08946f254a38a2a528aa55c7672953087c2fa54a7855606a2a51c66f294552963998dc0a947197ca518e230e1616d492454a38ad61c9484287050e16157aa50c72710fd527e6a5857d14a9527639287292937300c52d812d16315266394891ea87f1c14385806d00e215928f3c047287d360639291e71b01525e1b182b107914bd697a8d94a92b1a6c307868c9d0717fc3558e82a2f70f548f08401055e45eaa49c32d27d14bae15892eaa9234e54019548f84aa1bea969c0e925a5523607a822aa76f4edc0194b8186ca0dfa5bfcb8316fe3fdc5c0548b80c603a418184c8a9130ffc1838b9ea90f1d7c3b948918e6e22443bf548587c60da41e1547f82c206a2881c6ad0cf942de30791029f9751fc85b8fcaa907202c3ca8daea903044c08b85b68d9b1b34260547f83b23f2aa3ec31105094e8e38993a2802713e400950bb81c201f2853c4ff090d2ece8f083d517653f668538f4e9fab03f42fa4fcf9f9e074c0e68fd89f9f3f3c0ec90ba9f6f3f547db50238f1617d27ead031039e408a7e5cfd5039a3f2a85bc1d3216d39ee73d86e68d93010416c86c91b5d51ee1e5841ea1f743ec0c3817b213151e696a81ba88bf01a422f88a8a8ef04240a75475821206eaa39c6d3058a1a32a38ceab058d51be0ff80a6a8db00dc05f546b89be16d2a34c5a3107d519e16a830306751fee3fd821aa0df079c83747bd9e721ef2a32c49d121d11ae21484f108d5518e01b807aa8c312fc2da43c586d20f12a2fcb5726c22ddaa2ed2d50ff1214e11c82d310a50af618582bca8b744d41ce918ea2d704648b54141809a0502a2cc16f02da031400d808c8913140c21c8488966f2cdc6798a43041e2bfa59bd459166e083453d5459842a0844507543d8d2e50f23e2c06500ce0ea215ec7c50579515e07682ac93cf1a844f35455a5fe1e5c29393dca8a704440b6535589fa16d28e7c16103551bee8e786f90df5473e8e78752a1ef14a43c94e5da76600cc09b838e966b0e941d481f1029d2cce39087150ac52c8e9aa8b9a95e71ca487b4acf8bb606ec96a889e915f1d7434c8e2e914f1b8c457861e8f332bcc3cc8acf114e2cd43368b33165e1dc43b486b328a60cb41a68aa10d461a645968b3116463972a29c41707a64de67fb8ab996062412453c7990d462bcc3cc88a7165a1a7c599874f15712b3e3cc869f15e61e644538acea51f276c6ca4b2391864bbc1588ae2959f2ccc3308ab90d462cb255ccb350e5a1dc43b4934d11d247a455c8aa1069a1a6c20b937916612ae659a934d11d6210c396928f157248d47f4872115c62b3c1f1933b207206bc2d38b22914f2bcc12786a3165a229c5978661166a1cb48fb85fb0d322cc2453c7710ed23d3459988a70cda2cd27a6c6b31c7618cc45683d311ae3d32453ce3b114e23c49a649db87a6276a591c5b71645514629084cf09d950a610e941f87de0d1a99cc3d304f20ed2987c8b112093fa61e587f296071acc99c479995e62c0c47588f111d222b43d391e90f3219843c28b2f0cd22cb4987866d16661acc7fb8e3b0dca0f4c1968417079a3fa2987cb0311d619a45968661165e22b4a1447998f322cb43338b33261e1acc32d8b2ea61f2bcc3cc8b2d1606199c3788b32963f0f2c4a4c26d0fe51e665798b0311e21e9c58f8b330f32252437151fd89b616d24a4cb350e5a2c7c5998aa1251e2ae44a48b0311d6210c35486ad0d662cc4597860f0d1a2b8c157882307860f4c1f18acf06de)))) (q (q (ReplayFast.packedGroup 6 0xf2c7f4805924d5545e1b78139072154561b78df4aa2708347eb55118eae06243d488f2aa1f1daca54550d86de49daa85c72d1a8d54263539410aa0f0f3c13387f2930b0f2c1b78fe9130a105aa82cb17025a3002a81cb0d025a2fda95ec4a70c92388a402c805257a15f46964a1fa6de287aa01c7690ee2105a7cdcf9b14b53dc6a019503202a06147b8550382fe05e47b54f9b9f362942a80c7130e420eda7d7cfaf1f621de47d350fb8c1e182433948a78bf2229a82cc30b20b13df687d8f7ca4db06bc1df85bb097e49b2a7fc36304aa525c15882df03a60e02a04c361281153f63af94118e525042a7dc6ab0dc54cfe99f83f6a9f31a9431554f78d5250f2a7ac0eb0f2153cea42933b0572130e26181baa9e30ac4a424f4b8d36525417b86a91e9553be26a8de8a3a3474458c54ed8ed253ae2ea84ec9d1b1c7c38883b4946f0ca47464a2d82e604fc8664a21944228dc1ef83e3145953a60ec9488a9cf0f2c9354e6f884a39baa72c6d50dba141434854e388621202a70c6431d15537e0cb816a80fb037c03e54dd8c1218aa8ffc64323fe243436c8673087a1a5c315415581fa1ba42808154a0e710c483954db83d23a5a97ec0ff25f9536632286dca9af48843da807ea9ab1a1417946538c9a194c39154d38d32130297ec31d25f94fce073818700f53cbe0cb8f2e8bbf177c29047c78872243214fc6ed0a410a1e75582ce82ab12dc3e3400f840205c2005c29f068d00260f88065073a0024994833d24fa003c14340098012002c0aa52b784760e7414392b7201d4f0608d93c0a757079c18388a8a35b10e44144e55886a3952438d1ad0c6a21c4952902c9ca7006c729522d83321f3a82cc09320b147e69168284a35b18d421184f908e106e680793ab037118f6320863ca0e7127c486457b8af6322e645857f0af229427e5c38d24d6016409e4f0da35a47e47e04c859f963c3261dccdb07b2327a5bccc7319ee0f5465e45558aaa30ec1f18c848aab0f7c1ec8c268aa315542a887229487290c5ae8b6b07c62e0a521d3f316d20f545bc4a37944228dc5214a21944228aa7bed0f11efa05fc83954d19c5a4922665cc3f199541ee8f28c729f8317e431d4fbd9f7a0b5c1698fc09f7b3ef416a907aa99f057c0d454cd94222a6c0968b54a99707e40b54b458fba2d1446e4803847a200a72cc0e11cb14ba60298142910f016c0a1414f83d6488497487fd029e221c0dd54c983fe048aa50c0572941004600884689443288451151598c1e4562a63c3d9293930961ec83df1849531607c9414a987123452253c987be4f22918cc5d19520f546724d1b8e6e346a4d9c05b246102ce04e809b016526ae4d5856f13652ece19a8bb2a983479492891e09d6f025c04d8eb6928b25142e0851513653f9e3528fe69fb33f6479d50bb804e006409e42fb812e026c17d4fd1812e026c3b4876b05f906d601b81b521753ede6e1868e9f0743a40bd90909ec305dc8234e4786c6391a799c4f11e65115635192bb08aa4fea7afcfd11f6d3d767af8f831eba0b4c7b04f8385aa0b5c7c152d9813a026496c54bf8f123802a5ec51308b1227e7c0889e9e2b033c066809d01363c527c6c1cf04313e0691584c493d70f344f54f5f9ebe3e0416c8f8ca94714546e1549d95be170464e54998a6e16d257bcafb15fe3fdc57b547f99b217045785281a5023e22a1fc5c1162132be64d85bf15bd2b8e5718caf0b822b82571c5bf0b7a2b8aa1ac09b013a02baa03c3cf04ce0bda98dc3d926364f4a095c36702560dfa9c6c3d9286a4f4a991c7270e121c1439286730542195294cc2e725e523069c688c0a04703d40274f599c7618e4127827905593b163938725052619ca751c6550ce538760fd8e109baf040c0f9814e9b0322b470e8f5899ff4be41a141518206054259ac733123333048d0478f8dfe0df2266d2cd112511fe0da944288db11b42b587270e0a1ca43858fc708fe13340c2949d0afe1e3c0968b010cc619bc5898b1b162e17e48d688f11162274c22d855e8f1f1ca43c744cd88da1ca450e846d140a133441dc5c114a11336236847f099a1ca44b194990ad61c14386883b05260ee41da81670ece17d47ea931707da08a241dc46d140a247448c949d025604bc39487271f8e295439785f90ea623ac4568e3b0f6e0dec12988e30b7e109c297c52f00291336236847f0e5215aca4e883b099a28742bf81850f1f2fbc382870b0f1d20eea4e856b0e0a1c2c502857f030a2c043c7cdd90956157a2f3c25522091336236812d144a0d84a4e8733025604bc39487271f8e1dbc3b684cd1d76179c6ec82a905563a7412a8a1105fe12ec07645e7923a179c245866300fe29543d785f9220a3a8c3a987b719fe23aa2f3ca450922124c2bc8f0b1e12375c52884310a1e3b12266c46d144a0d8448e89190ede1db413c82a305420a746ec8ee91d3a228c12982550f5e2844978878f05ee2cd42fe88171076198c32f88e3084e375a23fc729149a2c2c0968bf488db15ac092846d08fe022c0d481ad0bce360426692990ede1d9c33182a1082e0c948118296a5333604266846d024a15ac23f808b03521dbc3b383af0542105a6c0c1250ad611fc04581a91d92501c4d544cd88fe15ac236808b024a06b42f38663044a528c382870b099a0d24156824f0abe1c9c3b787671b02) (q (ReplayFast.packedGroup 6 0x35c45e5874b1c263dfc1dd8ad705da07fcab94bcb827e0fcc61f8a5b208e0eec8488cf102ee06f47298f948bdb565c2f4d59d079a0f3c2f685e8969b2f4c99d8bc08bdb471c5a685c123a22b7c2f68af0969b170455945e9879e2fe464e85e90e960f34ace91c719b235446288c251c5a06bc2964aeb83a2100a2f4c5310b6e14c41dd85690ac6129c2f449758e5e3c322f4c5e90a6216d41dd85690ac61dbc3b2897495af1dbc3b2959492eb10e428183bb257a23bcac683b28bd314c41dd85630ad606bcace83cf12ea304c2f48c15179650b45ee45e9879e4a2c1e783cd0bd125d61e6959d0ad62b5c6a88aeb197233cc638897524a24792575d49d103650b461c4ad78b4614f42e0927315d62b5c57e8b4d2a9a32aa939c5c12b461ccc3aa88eb108649cc576897515fd49ce2e0933b24e62b6aad1cac515b2206c56355a187aa0f122f4c5c1155a17a4557559f87b20f5456c51cda39a2acaa63d4c728fd471e8e38b1aab3b19c45bc87430cc23dfa2b0c5310ac1566e66e86bd19bd206e40d942e8ca71dbc3b286530779560e27d95829b7736ec933542d8e721d544758e2d108650b2acccadf025a28ba2b0c5610b6932ae1ea836919563ceaacbd49904b614442b055958ca60ee2678d04721d205d48484b3185423f1417a4a7586220c348934a418e5a502a505ca0b19e22cc41068a74842329dc5208211141915862988e2d07761582ac9c817052e0c9ca1e5591839a4f4aac7c3d911f956360ff82ecab173dfc5bcc3bb1c5915562aa8b78a85f0f64a1742878e2a1c3438d8721050d562608f81c8a4c70f8c931556f8e661cb46324c6398c61cfc63e4d9d8b9636727c6c1e31f1928de07e8a36a77707d49dd55398e6a55ba3bfc2150efd51260f19448a43b1cdc90e549989a25262a33c0e528cd3f063978fc0a917024ca454f6789e23d9a14fc0ff053d45b63c2916caa531d74a9454fd80d654e21f8c6a729f90ebe1d783f0ab0f03fc1a04f2f83f23cbaa6fc1f929bd51ce3099472a8c7162ca5549e781c2518a1a9c35313cd3de62828f78a88f05e4a2350338a7e40caa20c1cd28815116037944499231d3c648551f8972547a366c6950d994f0e1bb93c2a76b1a549da55858e6247c2727c0e51c9d331600d8cc4a7a31ca49e84fad8ebe3eb2648c72d19214d265289348ab073f6c9ee4f8d81c63e32a3bc1eb28ed1ee643987b900f1241e03281f1120d55761559172a7770c549dd4d1d83fe399a5d7c3230d122eba57cc7131a3928fe3c2955c9417282c107821515f1282e5058a3e8eff4f4c9ba877eab030cc435b86e4aaff0f54abc551182925442abec4a712191a76393869caaf70a54126557986d23b72abbc16b283605c273fce7f0ea555d635983f4a10705cc841557385260eca997c7351e4145b63a088e49cf30f541e281cd1cf128de2808a369def15dc997405780ae40326ddd37527a536e635283cd069a45b21c0c6211dee0e026dacd9d03662d326d8d15d20020b548bb4dad9b5a36c435e8db49b5b1ab43598dac9b6736cc6dd86ab1b713e0e7c18f94910b023c03180e111090a7e280829eaae3397409c926aaadf17fc35e8638814f029c2dc556d8c1e184c167556b8b36146c2ce556989aa16d429c813d00b6014c7b955678bf24284987d30f13a54d76348868b25bb0c8c36e4e018f163802790cf210dc5229e35988a694a329442b9935c94a329142bb8d068ae315c46858a510aea34b283cc09325b93efe02d84589f7b41e47de8fbe8fcf05243f3438186c60e02ab2c3f32325558e872908102f63e1aab0c2ad2abf0c9414b42bd84760af2aaec3cb2ab70e3438a88e4a4bb49741d252a98d664aa2aacc5c11535552e111954aa9bb1a5ca6e555786d2238a7acc5f91202240c45688bb1eb15556aaa8b850ce22e6c3318b95173a47ee95391fb11b155562bc8b9b0cc219a45ca8b93173a17e435986e3114e236424688bb13a53c463308ca08f1f095445688310f1e188237cc5f70df23c443465553a9de554638e8df8aa9f0194031818c8bd30f6493388fd11ea17a4aa7477f8afa499a2f6c3d90e5a55343bf88fd121217b4aa7c85f27a532ae7688901121220c4421885f19564d82aa6c5e91c5a06bc9c64caba7a632ac9f84ee59dca499aaa5c357083d55260c18e6aa8930604a245547825a2bc2174c60929de1a8ca6e8f7300aa0ba42ea55458f0a0f2c20c4d1980e2346288cc5b5039139be27a8e6ea107016c88c8458a0f3027c7de907905b2420aaa1c40f0901550600e802d0279264e0638992aa7f016c1d6553d962629540968bfcaa771ab4977553981ea3dea435c4f70bd614fc23484cd899a160205bc86b0f6211a405b807a9843308466a43f184020c941f8553787aa0f8c669553589e617ac2ed4e7189e639c2a99c5031c46156c391860f05e53cce04a8f32aa63018c18292ecaa5f0304065822eaa5b0a2c93b552b85624aca887c117221d002e00583b29db719f476d83c2aa531a6c8a54d9f86de2bcc6cf47e7825a06243f39256aa4f1e1c7135525966e08b48785523863a0c5c73255218d22139417e4da78b96369a88fc699223d2046382870f102139b601882c7059a0c8c46740438086038c0e78e6caa3f067ca624e098d3e3822a8ec3d5041a5292713c75d1c4d496e8d0925b21e5546e1e58394aa33) (ReplayFast.packedGroup 6 0x2c341ea856b1142210c1e2881b0b4e3f6240dc56b0ed6206a43bc5ed16361ccc1ea88771de51b0e1b4873320ca06cc0e6950326363f64ac18ec28bdb1dac2b585ed1ae2206c9c68fd90d86169c59445dd877e16cc2ae83d506d205442ee8f270bd214f41e788990bda0dfc417883123d220e4911885923c20f147488db50e72391c6168f3b1c064e0c27d830f02fa4f2a44cc3bf0b6615743b581510ad62262450c76b113b216440d840291330f5440d94a48a37206c85f43bf8b660f3c2ee85e902a2146c1df876b0ad617d410288011596313c0d9938c90ef210c1e281b31a8d20065e485bf15551f8e04b82f48eef0ca41fb46c383663512329c3d90c5f100c9ba934c8bbb18bc1de816102a215ac1e68b330bb9194652e8b1b025a3012317c1510ad60f343b585f5056e059c0fd8b331c2117b660785bf1581178638f871d02ca048a07ac76f0eca1dc407a88008bbb37d493b832507ed176e36984c08b670f342f48cd7079a497a2aec5e9195d017602e86c28a37308c2df8ac4877f31b42df8ad885830c3431741518bd205441de929b0b160b0486943bd8b16543a160c1510b160ef48b9876b02a2162c2fa82c1032a05842e781af02e60bbc1688eaf27590b061de81510ed6162ca5483ab1faa05cc2f285e90a7a0f3c2b3921705820efc1a2858b0ace13fc1d580dd0032009c0a194a6877f46248c2851b211d0ef60a8876b0b1652a41d585f51faa06bc0b985e50bd214f41e683bd0aba159c90b83bf09fe0b048e990af1ef607bca3b91650fc61f94952889d07e60e5c1fb8325065245240408d8f23aa340c35e85e08abb05841f943bfa13214f40b981eb28ee1f9444e83bf235d146e0f785dc877b05442c5876b0bea05cc2f2853d079a0b441de84e305d60bc428d81ed0aba16cc2f685db22ce177484345eda24a41fc2eec5b109e63f6ca3b45db82e614f411c88dd10324bfca3b90988b67459489190af04722d14a3b455d8a7a06548d4830703da3e7403180e9235e02442d884f31b49146e8e491c322c207bc2d884f30bb6228444c92ff291651dc7d3921921450ef60a8858b077a464a1dfc5b109e6176a1dec1510ed6162c2fa81af02e617a429e83cd1ffa03942d983bd077e42642e791af1d5e16c41868ae0877f0c1c74f84f3235d0ef63b581510b1617d40d7817305a20efc2e781952352137c1de8f9d23363abc46891a2877b05442c583ab035e17a43b787650aba0ef438f843d0a2254ca1dec76b29523f541de43bf8ed605442c594a907563f542f48567242e0ef68d482c18ee24c1421c92370a220b0434686d31bb50c36acf8aff07c62b1a0dfd503149d06e643b9599143505461e7813f0bba06e432985e90a7a0f343b787650ed624d42fa82b7132603640fc81fb037e146c0488151214632b4032810928ee138c17582f109d248848e19161223646dc11c944a82a31d943b783cd0ca6177449a876b0bea264c15b80d903f207ec1e785e9037206fc28d92171666159c09f877114420e5c3a583bd22120c340a891d920ce074c80884e305d6474c34591670cf2287a0a8c53d0ef241a485a81d30206054480987dd09c60bac96a91d522d20efc7b1451ba42e2ccc2b390e121b21de451090e30e960ef4884830d8ca2120c28d86dc837f1dac2fa82b703f6081409f81bf21c2436481387770ef204b443b931b17d106fe3b585f5056e07e42b381fb03c204fc29e81bf0366540c82b83d91d7e17b20dfc87720ae40641868109190606fc1ef93e090ef04b45eb430da0ce40643bc85b120d2418486d923709a6410c2888ddb061a18b432892b7207d17760dc86530bca17a429e83cf079a1dac43b89350bea0adc0f081f903f62974096813f19ca409c82b901920ce32bc1ea81b3201e397c2ee4877837217a41e785bf182106e61e781b915650ade7ea82b683731dac3b2876f079a0f3c3298b1b140a1dc449a8fd50bea081440081f903f6159c29e813f03722bc422d93d307b2391c42d90a310ee05dc2518499160106e656d95992032415c81383df0371206e10285f48ca717a41e785890ca627fc5008ab316322814657872d0eaa23ac41893611036563c2d39502940327fc3298589079e17a45008a1d041a2f2c6014a01940208340968e47195d2806500949b2b32206c0d98a4e9403296ca1b8a2e93ff17a44fecb1b0b7e351a49bc5bf1a89194e2c483cd19ca0f341e785ed926e2bc22f4c3cf079a56742f48e2d0bda194c49a856b13fa2bfc57e8adb155e28041b19547256127f62b58ce5126f28e45f48c811482338a49ac76f0eca1dac3b88fd50bea07dc40046538bd2162cacb45ed8bd217b42c5856b1c5a06bc2f285a30a7a0f3c56b8653126a24dc50e8a5d1036566249bc12d17b924d64fe89352b32206c58d465395ae17a42f6858b0b0e15ac1e78e2d077606bc2f285a30a7a194c4fe89ff126b2b0c5568937126a499c1ec958f1b7623d43d684fb0416084c42f8da506124e0a4ffc3cf0bd238b40d785ed0ad6162c56b83bb0b0e194c4ff8f0315d927fe40d8ade93fb283c4fe881b13fd194e71681af0ca6287452e881b145d194e3298bdd980a08345e5cdbb17ad194e10685311796499c6dd90bf256223d460f835f10be1d2c70984031efe0f4c3294bcb9e0632a256bd59d0bd217b42c583cf0b0e38b41dd83cd0a62))) (q (ReplayFast.packedGroup 6 0x44c09e48ed91da2546580851512a1403e11283469fe312fc12d4feb8d5a3f6e158901c9fb30ac4a9d4fd5a63e0b4ca9d4f9b869a515c82648ed9a2a23b46478d1718822c045f783e30a5a3c8e0ea90dc9a171e2c79148ed9a2a244c68b872d191e31046898b0107c623b4685884912121df47fb8d950d52343c40d8d109a172c0499d9485035e0abc2e08d0b2aa61e2c68883f105622e12476cc4107c63334a5281d111da4cea7bfce2d04b615841dd84390acd3dee30794ee9ec70f8c1b4872d270247948a288eb11d223d472081e9108620e442f84fb290a0e949c180eb20b123b642288ed1ec53dbe35687e69ec71d4c9a6873318953d6619a93208da31b4436980dc878b0f147ac8c309ec300ec05f4f59878a54dc63f43c5878a0f549e48c4a925b24b42604eab9d560b3279ac2b125dd3c362d687c29d8708343634e9f85621f0a621cac90b7e310a741c345069e037273fc0c7241d399e0fc816e9cbf032406c82289cbb0d8c9724e55840215a2361c71d0e421b0a6a8d541072500060008d50996300046584539800214e229bc0010a6d320e0008c82887f000421f40af800202ba51bc001146d34760008d1c9ca70004ab8435b80020d6a728c001221d25b6000896c9c8f00049894d9f8002367a70bc001260938060008e549b8f000497e4d0980024e7a636c0011b8d2bf6000940c93e3000498149df800239724eec0011fd5273600093b2938b000498b49bb800242224d8c0012621265e0008f7a932b000490649778002399a327c0010c9d0996000826481bb000406e4033800200ca45cc8c3117125a63948e0892c7523c55849518b82342a4a0d48f17dd24b640e8654924f0da42fd85c385623b6a0ddcd0b0b822c0203ac3692b420f547679065080604240e881bb00ea170a490c60f27f9246e157868c922b1a9c8a549139a1216fc58047e78f4e524c37245cd91ae4b6a1d5c4d528de16e20d2c0010b990346000932a80e3000413093110c2a14e2037c2af29ed01b634d877280d704440b54021a78205aa000c9950ce2000200bc5ff20a9000600083ab286226c42c38994800301b400b802101a2250409d800121de01ac0d28f7080031f9c06889411226509c48d800100de01b41d983d3132e0d640688071124e1d2432a86a913e1244e4908731122a246c489836112c649c23f3c017004203444a0813b12a227744b480d1125a265c000806f00da01ac7b890ef0ad6081420683b30fce25da4a0c99700020f2c4a082a7072926b61898afc92830344873492b8aee5442068d433132e00040688021054e24ac91a81c30e4216dc4a085bf135924ae7b7892a936f0f2c4d3c78b044a10624d1c6a31c01268634c8e00932f265403589c500de19ac33182ad136e26ec12791ea925f468c89c8635236124ae000806d00d608940d14927925a24ac49790c7124d263634f94be931304b43d1491b932e246a4b8c6ab25b525be19880d28a5f16ac297462f82a21dca069c72f0d5639fa002cc6d21490006002891b2866034c00089a71c2e25ba069c06b00da26542c981ab040a2624000806f139a034c4b883b307a618ba4b7c9950b2601ac03681ab00e225bc728898d13bd25be1028005132a122c4c494a512dd241607380e9220d000600089c481a7262406980d1072e0f7c1fc8904933b50ec84c400582e6001487390ee800b05cc002499b8f0e386a4cbc577134d24160368e472122150c8c94001a71619b43348e530ce2262403589a30e7200044d08997133a43cc48287a70dca0cb43308f5913352676038806f0d521acc356899b22b22672723c07100de01b472349a38ce2268a729c6712305391ea2d909e9c2f01b40378af900e2385a70dc6a1282137d688f8dbb8e3a37b26dacc6d2145209645588b52446209441b94fe9b670a747514dad8d161a441919470850f0c841434d8f81b60fea6c3ce1b1721354604c8ff099e71d9c3b7841e9973032c1fb4cb18e96159482087190e42320a655c7312add320e88493b6900b20147cd4c6d98da15242a091bc98db46fc2a191c895e7149466b443f813a10fcab845398ebe1c8c29bc5390a6e00ca21fc43f15e530de2ed935c985b32c4443862a982b1d4c47588c31cfe0b4c33e4c138e5e3a0a43bc60910ed2bee1e683cf16322bec5a58ae921be2afa15cc23b06160ae2608d44122a201e2607cc0f03d607940f890b8981f303c0f181ed20e9303e837906a97d7205c3464bdd9ec23e525e5c3cf1e692f260bb88849777208c94f83b4968b02445dd4b2f8a8251da594c0e900c60c2427c92ec95fb0384009430d818a036429042c185820c3457649eda4ea27b49594ad780d60134a484ac18a62158a520c08b0ce51a0e38e86830b75287e5128c4d0aee316a50dc6710b35283e176958901a252649d940798072039c0c0807894030aa41ca49ff81260c0c994493581fe148246fcb912aaa2e6246ecdad1b6523467b392612885228661b8ff6913314fc2a0909e90ef09a4a7c48418586185c951481b89aa534a361d5430ca917b61bb88de8bd3497420145dd97d62abc0d98bd28b670f5442095a0815f114c26f80af0065157659785bf1b0d0f169e48c96877f140429040af858602ba0a8c1510bd249220a8c5e90a7a0f3c2f281510ad616cc79383bf0aba0f542ee85ed10ee228442183c50d86) (q (ReplayFast.packedGroup 6 0x1ddc32a461190a6345a040c1d706de1d2414983b5077208041e986630e52274430883cb1fd254648378cc527ce24943d6903511fa1aa450a93e3133202744f485a501012666a8c82930e9240644b6892988fa1952492cfe9049e0dbc3a48293076a0ee410083cb20de1cb41e9856b133e26642bf892925ea24924cfcfe904c25464a738e51149126664cf92f5133129263a48293203211f47b6461193a20dbc3a48293076a0ee410083d30e524cfc2bc802122d605ac38e85f70c22044475583f71bfe294406d824f24ce40d447e88eb115a16dc1798621010216946c5457986de1d2414983b50772080499f9387277e0fdc2bc80cd0b5927461b7874905260ee44e88a2787963fa46628fca942b1d7c75985311c8d284e2bf8a5c93a30dbc3a48293076a0ee4100933f07a61ca49c393bf07ee03342bc824f0b5a00842fb8a51073629fc67b9513167d16b61b7874905260ee43948165261626c22bccdff282a0ab20ebc6630c5a1d3c47685ad03ae28541e589d11956284c2bc841b88364d4a50ac9d1185215cc5d98c4c93a332ac4e883cb10a6284e3a888f10f4e352468589db865a1b9a4e8d31510a715cc69c41d78b5a198c31681d714910b761ef91e3154a544c50a41d799561d3c4768a130ea223a441c859d03ae214c1e5878b05ba351c62b48539956284c3a888f510be214c5b28a1310a63d8a0ebca13262a35ac62e83cb19561d444758843103e27440eb42dda06a276c98f41d78f1635ec53f8bab197a05241b482b11d9e0f241e98417167e0cb40eb82dc942715cc2bf8a6b1462289c5098a6314ca0da41f182b10d5a17ec76d4a498b5a198c3a78a490b3e32ac3a888e9107223ac4618c3d1aa2315c629931f2a7647d41698b609aa34acc6a3d2a514ad30f698a83cb1aba35ac62e89d1995647d469c8a5d049e3bdca2983948b5b3dfc4e885ac985330a462b8853a4ce23ac461872d206a1ab498f855514864bbc19b91f5066a0ac44294c29a4ce23ac6a88f6293a330a44e8872d1766314c60f8b6118ae30cc1ec8fea9853162c1e589af18512ece3968bb319be2e5c83b92d497671cb43568bb326d232045be93a11fb52ece2aa83f493a3162c6548d6b173a274462e82b1176633941e58c29a41e342c4db905f1c7a11f48b245ad8cc61d3c476914d0b5a499c47588ad118630a462b8b6118a63f5476b4c29a4ce23ac42192b319462c5499d85bf035e38b46a045ad98ba1ccc3a888eb1086230c6ae8d6b19522e741b482b10f860f2425f85ad04b6351a5b2cc29187a2d9298acc5d0e661d4447588f51aa2217c5db92d51a0135464218d50a5f7210c938514d8afe4d8c892935f144a28bc52e82b10e660f8c97d4f7f8c5a3dfc6a4ca9d124f49241e589af241e526482f45798e9e354c2bc93c5229a501435683e31a92249c5c84f7f8cc61d3c92485a11efd4c4e58585bf1a554c46135805b07294c1662785bf15954c0e3a888eb0bf62bcc4714b71952a16fc5b852fd88fa459a5b1ca930b822d8a61ecc3d25db0cd49c152d5866a100499093c69ec735ac6518f6319bd354693892731aa14af61ec90349e1b0da44f082b107923c3466b52b7a9324922959c7330ea24ac647887a725954a966518d3307c655e2947c6ad11ae240494786e4a5472c6c7618b9ca4c334cc0a48a5695e72bcc66a51c38066037410f91c2a0bf27349304a9d98a24924a3f949d0e66168c1ea83690ea6529447588e9108620e48f095a120be50824fdd1492b420f548a281d1153a55e44fd505b855e416a945c1290c091c0e9398d5c8c0b20e40a48edd075208dc188828110161e4c30285270e0548362c3920ca4e71ab49c052719ad632a467289e1173949864ef802d01a1497e6b38d6f173253c4652525d8d7a4e02928c225136e239e47382010355483e13581392a3535466a88ce4a41b14c423c51d998b2502452c51d5a6e634d28e9c3cd069a342a8e1c1ad022206aa8dfd09102fe3e5282fd05f074e07ac0e8810928f2202a8c4c5c114f530462d88c10a30b327c6298d571726278466d4c618e5e31822eec5dd1699460eac681ff22d305141c751678e42157a8b2c2010acd4296063822a9aa32df464094f119bd352e1b88d5098c31cc43998c60983742946a54b5797fe2d5c5f194f118354586351944ea2b30f7c6ca4c5198a2170456546c587be4e0436288fca2a315cc697514985625302362c6c523ca23d442f938109f644bc99081e929e944962bf8a52a247067420c4f299e522e42887d3950279442629b85b4a20f353c2be8a5884c709bc1318032a1df51848c343bfa8020efa873c21f0345147e28f850f1b9d438e0ae83b2a1c332642b78c9ca1b71d2c9fb50d99f3a413c0c090f0a17f16dc92445198a32142c06e422f8192036411750b9a4964e5285acd310aee2952857d24b275d42962e08b12a13f0b2c347508fa0de0ee2844cfc704aa5332843d3151a9141fe190956ca0eb054417e506f86de05ac088838ea0d728742bb8bf4a0d334e42bb8a5ca0cf04fc82750619a9e170458b505782260722658cfcb2a8205946585055844e0d5c1a34d9f8e920a4c1bb8729204e367a1bbc37727e9410e1ec87aca0330dbca73901902220ee2820c159006540fe9e193d8a04f09aca8b501993623fa2809d43f1a91106e3c58225083514ce2998e46a023) (ReplayFast.packedGroup 6 0x19ca109c65f188231346298c550bf6561435e8c5c831726448f288f10f4e1d3c09a859d04f6020419f818b042608f219fc991067e4794474883911d6210c4fd851529390cfe13d899123ca23d442f88eb10861d3c09a859d079e099c350835122f60bfc076880d0e520f3c704949c84f726448f288f10f4e22c4399874f026a167413d833f027e04a482786732a7a33142ff89710d562e148f88b8c867f1d3c2ce8a59042634d213dc74f026a16744c891e511d220e447888b111d6230c39986e10cbe199c13d91f50bf64a045958049027e413ca9e8ac719de0d84129948f217a42243e28427020e0d443ce9173105a0cfc99889051ffa03b47ce427b8e9e167452982131a5d04d64c8827b010231843a888f510be23c43d38135144a3154565820d080e0cb43378c5912e2304c5b082af0d7d09ee09a8c4d0e6219bc4c8875711ea217c47987a911e21e9c45888eb106204d462c8a25178a25cc923812915963154096940b041a544c233896f12e2304c5c0938503124ea44834135826a293409a899123ca23c43d3827b010219bc0c5cd351a6225c460980d303162e3213dc13523ca23ac4188bf51dde2c2a09ac99123ca23c43d3839b010204d4337823d94aa29644b88c1301a628440c5c2af065a1afa09ac99107360204245866f0cd6479447887a711d220e4abf823d026a062a11ec3cf16de32944b88ca08317479447488392afe3284399814923ca23a4447854d0a9e13dc47987a911e222c4677892b0dde27046ac835f23ea4a041278049072604940c5413586f2479447488390e661c0429487c5026a26f46aa91f5133e4a0209ac7330292479447488390e020ea4293852911e61ea4495827b026a27046ac839d23ea00ec4828c38826b24ac6ac87330292479447488390e020ea413d88f11162119c76e83db0f8a149c29488f30f5223ac46191f525022cac024818b0f3608f409a439b8cc626448f288f1116223ac46188310e6619bc1cd8a5514b228742ff8cef0d563d5406983612342495c85e86390c6e0ce411b80450a52151c61483dd1d9d0e6e8f288eb10621ccc663892b137a0e6c5fe492b92564792663cc012a0a495a4c8cc3319aa28e44c8874f0b3a084a61accdd19c2005c66642138426516477b49918cc619bc61a8cdd19c21d44495c8f10f4e53ea35fc2671321084e77b816f28a607e486c418b829224ac0c5820b0426331a233c5ff0d7e119c31b4cef8bfe1b048654cc584d228f21cdc8eb106223a48d0839b24ad29c617b82ff102e515a365c1db0d8d0cce1069513080e44bcaa783dd07b60ccc16987c30d964bba1cec20d2a260e740c64a3d8bfe304c35580d3055e18e419682f504f2515a10ac21514e228f46774cbd8e9e23b265cc75f19d9318e3988c6288831c7422049a18eba2682637c78513d530f608694549307019c4c14c3980c6396a614c0691e65309607495308a0f141c8ff4bb386de3f2a0a7c109029d2b3e0f78ace965b01048144af58e665022327c1e92a690c4607593aa80130c44004444188825352302d0b51ac5004e1898012802f1cec00b439b808a20e41b087c525150dee22385fd0c3d04a63318081027e1d3c316859d209e196c7e393710bf604fc8278757073623ac47488c316562b1c09481db03be07548788ffd21a6264c72f81f70c9d04a61bd8045140a2c2c565893f02521cc43024ac7827e413c5598a1d178a2fd40ea8ef727ca434a10acaf514120854596420f958e083c61c4a1997822f3c5a78a191d862aaa3bac7751f392d960299154953b016c6e24a51a8a605b41b98dfa94930d345e5826714a2371250aca390afe33322bbca2f0aee32624edc7130d8502060408a4913b638c45e58267069a26447e28287055a066c1a349db949202045e58139079e1a9c75b905f1c621c5439095070c5a276c23e90cf1539276e331808114922f2c09c83cf0d4e3adc82f9499195e541c982865f0e9e23b44ed861126a615cc77586ad1a69276e04095071492196c5e58139079e1a9c75b905f293232bc9828cab0cbe38c41af875111e21e9c50a82af1fa6099c4ed8990942b1d444758843290a478450a40a98d4e02a47c94b31a90204f253ec20d1e9d2946029804d16620ab2524ca27010124a63a3871f12522732513c6a704ce0f3c5e58e3106e2371405582ff05fa0d141674a1599ee4c0c680477f878632ba3bbd34d1ede23c2040c65b0cbe02022bcd23127420f7c612877f183d075e394953f260e0eb2040c08103ae15e43bb83cb1fd241841538d0a8eef15e43bb81d68af302049a3932d13a1075e0eb874906de0a4c1dc8a2703ae0dbc3a48293076a0ee410083d301021ca499f857902d640fc08885f71bfe093c8ea8d83250633d453e9513167915e6331857893d331644cc8b1683af02049a3874f0cc623b40eb875111d6210c4e8499993320f7c6b749d1a4be31624cfc0490c092666a898a58924b338462c8d6717324524652441b98d616f463741d78afe2962040c66303ae1d241b782930772020493b90270eee0f2c7f494e704c2063c0c981910836203421f8729101a0eb4a7682a728f5106e3a78611083642123bbc36f0e920a4c1da83b904021ddc6ff938703220ab23bbc74905260dbc1da877711fb033465c477786de1d2414983b50772080499f8377204e367c4d8896d0876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3054355842687431ccca3f81070ea623ac2fd91f7049e0e841e7875311e233843538f6f19c90e861e785fb07e22bcc471835f0719041ea3f8cdb020e4d4428a8ce125663392083c48b0e661d4c47583a117d21ccc742875311d622b476b804911862cac2fd88e910720d8412987c511c63354083852724850e861d08be888f3114c4e643a987c640d2069c3a914ae034c2be857f075234442888d4c87530ea451283a901a615ac3a7857f143e30cc62093050a62317423c8c55269a23a48f488eb11861af48c3921f07ea12fc2d2825b0fb50ea61d485470a9e1ccc3a988eb108628444f08a2e8a9f28e42a3c3a901a6151c2a787330ea623d442f88e923d223ac97d83df1e9e36541068515162d153e399875311ea217c2be8b9119162c3c10686c70cde353a2a3c0d30afa28542888cd88a5f02042a74427810233721d4c3a9084e14bc399875311d247a428a85868a5f0ea451c4427907628121d4c3a9084e034c2bf87330ea623a48f4852f0102199c3358d0f1a2610b468b452f81a619ac50a442781a615fc399875311ea217c213852f160229f468b452f81a6109c29787330ea623d442f83a90a8e08347a78ca88a8f1d4c47887a7010219bc58994fb162d109e069856b0e9e28549b6854719b50ea606983a914722874399875311ea217c475884310621d3c59a9257049e08c47e386a50cd64d240a8917b145d08c6399875311d620c492b8b35008a23a441c83610f8a230c2fd8b2b1d0a094c11888e3025616fc213879b002a2224433857308950ea606986390e661d4c47a885f07521ccc3a988e9107223ac41883610f463bbc0bc8e03163518e63998be915e20d844c4458794ba456452c45478e661d4c4758ce50bf63204aab8eeb0a4611e4acd4231808a1d4c47588c30bf62cac742825311c6041c21382311cd514be399875311d220e41b483d5074e05f4a5243f18ebe266a1c9c2af29090ad615a8c50867f0f6460f42dd8b42157a09ad547147104a60b690cc81a7034c62b81350cb6034c16e8128826b034c16e8135067e02041c9875711e21e9c62a8b6112e231621c9c0d318650cfe3ab88eb11ea217c50c8c530f1e2d8216ec51505b904d6069833f026a0204094c12918aa31643779304867f04d416e80d3056b1e1c1f89304826b1d5c47888b101a604a415a815104d204d432d8c7718aa19ac51e833e856b04a40a882dd01a61d5c47588ad1062230c15a813507261d1c6299305144a1a9c054825b1c5a3f7c25f93e50f862b04157858705ee0bf41a280ed000228b21c9c75711d6034c461812918aa4c14397825b097e3d5419fcbcf23b22b5216ec0d318a10ad612782691dae2b445e692971451062e6158c7518f60f648b740d381a60cfc0c582b50e661d4447a885f11e21e9c1c982dd176e2d247618a8a87272a1c5a3914f1b6d0ad60c580d3067e04a415a808104ce0544399875111ea217c47491e911d6210c6b386a722f632fc2168cc8867f1454069818b1416451457385c1196d0ad639980d3067e1d4211ed0b9027904d632f81348317337c069c7330726020415a875111e21e9c069852f0fce151a069c2b50726020411e86a50a5e151c9398d6513da062c06945479332151a297c733056a1d4447887a7072602042974393847a0e4c36282b50cb61ccc3a888f10f4e18e43f3d2730d411bbe7f88e388d8b0e4c399875111e222c44758831047a04a4134865b02a204d436292731aca19ac51e46c58d7e495c60046bfaa0a2962350cb9d12e2359231ccd6f24ba35822d4cb7d19c23374a958c808a5f3384a7d8cdc87371b548d843338cb6337215ac667047904d63378134847b0ad48f288eb10864614094839b01020ad429791e511ea217c47887a7047a1ccc8fa91e511ea217c47987a911d6230c42186e124e249745ca8b130666295211ec23d13d249cc951454f972a2784650452f99b61ccc3a888eb1186210c5be8c8105621f0c7f88f0c856b0e6c0408733025214f42a791e511d623c445688c30f4e18e42fd8b2b23ea4a042d480490a5e0dec15a86a113d249cca7d8d648d43479447588c3165623c41e782d10dc20d4435093e919521af44dc86c48c73294c588951d193d16a68f288f1079e020433789e90d4e49cc83187e68a9f0e6c040873319b633743a888f10f4e153c35383cf06a24fa4acd8ce48a9f53ec670452f9a1e497468b42b5a3ca23a441c88eb10861ccc1b495a129820ad4aab87c5021e14ba2a3cb4b24ba2d0a233c71522ce11d44e6439b8e6604a43a888eb1062119c2a3839b0e661d44474883911d6230c4218831115a14f47c48ed70a9a2874559820d225e30122a6d1ab0739151e66d8b7d23562fa2233c7330ea223ac418812907260e6c16887330ea223d442f88e9107223ac4618843106222b429e8f891dae0e7450e83a9956608347a78c04873b012459585fb0e660d8492b8253217a1f1421381070f3a1e6c9d488890b5216ac99987c32b420c3c9c2439b97f63f1c92b43938e661d44475883117d228e47778af0825304a462b839301023184094875111d220e452b8cdf1a6655fc65143938252315c0948757067f23ac4188bff26de495a0c5c32d055e501a09ac6a106a229c2094c18b026a04a432d86671882313462a92b918b109ee5e28c530427523c5b041298e9e04d40c582130252) (q (ReplayFast.packedGroup 6 0x28fc9298715071e45b436a872b0e1e25c447c8be1236204e41e5954b04ce0a9c0569555082e48ec6d848f9947e093c3c283cb11f215b46988d390d563d349208fe122c2298247cc8f912e7139c717497187961e1451f92530e2a0e3c48281391a2605cc1e589712a96099c153829d015a24aa4b8c56d1a6924ae8d88f9d22e644e47fe831301d233fc6e549258f0a0f2c4928fe91256539a492c92520c22c3c58d86ad0dc623548f4921d161525be49a90c1083d2496330878507961b542e08da1124a42348918417072a414c9bb81092002074c86b492b833a4a32492c9070f0a0f2c4928935083d249610e82230fcd241e06d8da88fb716ec92442bb97fe1f6c15d4233871a0e3c02c82329007357c3198d6a873723741cd47db8ce235a215dccdf0fb60aec6b4856b07961e1475c925324d228fc38a838f120a49446888fdd1a990aee6b48803057523e647c919a920b066c76648f98552429c469cf9d091e468a15dc3cb24a61c541c78139147e1e140b9954b1c620a9c14e82a904c202b48b9841722723e747fe82bb250a456a401c59525391f9e6c785208fb7337c31c8d688f47016c7df802f02791e1e91390c08c7318e494e4775953a0e52381c3cb14911bbe6928d268d8b016409e802f090a468c33482a908b21dd231cc6611e4e15f45288c571a2234cc9308d5f08c2429c84a457d87963fa4a73836f0e8a2ecc0888da28adf1d2c2c58161158114be8a991910cf219148ca43f18bfe1af490f853f0c6d0f5e9378ab2873b2eac6d58ec314fd0cfe39686ad18290ad643084c4856752644dd427b882a25b4684427185660f5a0c5d42f2b224d8203ac07518ae01d40c5833f260a096c25f8c5d0cb61cb477988c3230e31520c5c07504f6062c62e930504b612fc9a688eb1186461c0408c54831701d4629807504e209ec6198cab0ea623c447487a723d20ad45b0808118aa25c428a818a856b1d4c47883cf0d4e0ad462c8f6f18b909ee13d807518a509ee03a8271067e145413d86a702a231743bb8c58867f01d419f873118990cfe03a827118661d4c47491e918ba145462c833f1b2909c603a8c50820f093c37d40d387c63fda03ac0750e66041c3a988eb11ea210c42f80d3073a328a069c73300ea1d4c47a885f11d220e48f488eb1086034c0b98ae716920b041b495a123c24f4c7758f3b27060e9c18180eb09f623e2083ccdf00eb01d408387330ea623d442f88e923d223ac421827107e20e76ad081d108063d3c918423183b63d3a03ac667020e01d428a87330ea623ac421949d07aa56844f0857d294901d628a8075020e054434f87330ea623d442f88eb108622b4809949d04623b5a084c2ed22d1041e08387330ea623c43d38ce125963392083c51528fd01d6083810900ea0e74288852f0a2a153a297c7330ea623a48f492df0c210fc658b92df16350e763a7856f0e661d4c4758843073a361c4f090e0873b1ccc84385fb23ee093c3a988f510be23ac42183cf0d4e45ec8704271994a4b7c6544075820e042413883f1073a1794399875311ea217c47887a711d6210c49286390b7e01d45b789710a5d18e656f914915350fc628a839c84e3042408383f10e661d4c4758843079e1a9447a885f04e245ec381863887e304241ce810707e20f3c35387330ea623d442f88eb10861bbc8fa824f22f61b12381d27319511bbe3818d5887e31e1c1f88e1b195e0fcc1ea8f068d8b32a49398ca4873b0424083839d0d8a52748a48b6f1536451c5c846c58d461ccc3a988f510be23ac42183cf04e245eca4e46398cce32921cec7330ea623ac421839d293a4524ad091450afb074454d439d879e1a9c399875311ea217c4758843202652748fa8231849e45ea084c231021215f4333839d17de15cc5fa439d8cb20e722bec10904621ccc083875311d6210c41892570cd615f40ea95a10b0f323c2b98c988afb2c2c2b98b008adf19ac842454f9a6a15cc689410984620424333865b073b1ccc3a988f111622fd46008bfd002e19ac5f741098462041c069839d02e619ac32d861b0e661d4c475883124ae23c44588843021239e46528ca1191e005c64c410982122b7a2a6c46107ba151e2e08d2c87bb2c2c589846116010e76333823082132cd4399875311d620c492b804506c223a441c884322920f54ad094c1074e042411c825d100604c2118c10701a60e7411887330ea623a48f483dd18024b7c60243dd8a2a2fd42b78bf8846305cc11887330ea623ac418925710862c440ea95a1193d0f6e8a88d0c873b041c0698547073a1794399875311ea217c4758843156616fc03a8bd6873b05cc2f2839d0bca1ccc3a988f510be23ac4218b110b7e01d464f439d8e661d4c475883124ae2cd402288e910720d843e288f510be230c42185fb25022cac1ee92e704a642f409585bf03b60e7429380751fae1e5c1ed881911024e1497793010f85151e8e6810701a605cc80987330ea623ac47a885f10860f742e085bf00ea52721eec73323ea4a04024875311d6230c59585fb11d220e4421883106c2495c12990bd0f8a1534293852918cd052e1ee814b074d11e655685bf17b5109e1ea95a1039a52921d0cf2b179638c4469813908f1041e1d081070cd6196c399875311e222c461a8cd48743199c083ccdb020e51fc1d085150e6617ec8fb8ce116fa) (ReplayFast.packedGroup 6 0x11f44eb8395071e0dcc4d849d7833a0efc4cf863f8e52286402c838904c218fc4eb4a198c920ab24cfc973077f0efc0ce83cb283a28641c787210e2a287c16e496f8796267a1dfc9af077e25bc93d867292df067438a872105ba483c1e592b720bd0efe32f819d079628fc130826b14ca0e3c38f89cd033a099c736824f0cb61d1c6d986a912de37a41df496fa932196c25f84d3010236344b78d6894cb1d1c39483891ca2391c09b82dc947f06743a383cb072a48d43908a3f05b929361198da294931fbc2b449258b42371400f8483124a158a51fca3f0ad1291e4d7819d079648d415687210e2a0dc4339955f147a500c1a3813920be386421892130b9e159251fc1930abd28f6aaf82bb052d28e61b787290b4232c250fca19071e1c8438a93649433173c9098566942b4c4468c49fb8e96368a4f4c5cf281e05a24eeca050afe2c624dcc75d0c1e275a375cf5f0dd6123c7e78fb31372073c81049d7a0fa14cc01949b9a05e123c81849ada6c62e6a492c0d90fdd0a068168281060a462a47cca6b14ce40d453248b98c8a0ab2377c81d13f50aee4db8346844723e4377419d833a0f2c11183950e5248d438f82bb0eba1c544d7837115ae134c45c82230e5248d438f82bb0eba1c5439088e78d3236b245cc3cb04460e540ce8729246a1c7c02682bb0eba1c5488789e506e61c841a691d3068e3a4c26bcdf92491088e154819c843b0274269905e833b0aec1e58729143e08740ce82bb0796088c45c8fe91a961dd426b94dd0ce522e615d826d04460f2c457867282ff1f9c45c817f212a3f0c4d6909c91733ff48d189ad23611f9e89c817f210110ce22c84330f0f1a64467861512561a4231cc9d70b8510fe34d904c84470aec4d0819d0576183c3ae88b9043a1e1c4dc8346843b067415d83cb06b20a9c3ba94dd043a19cc51f89a10b3108761a4835706b22684186829f1c2e534a0cec3cb087e3fa491a8371033a1e244f4419da41e10fc7f489af246a27341b882bb0796067415684d711ce088c10e86392b2619ca31cc29114320374483940289af1e143308924833b0aec907843f246a3fa44d789cd033a49443f3419d8576285421f8a3f087e546c0ce834d241e48d41b893eb1fd226bc4e683730e3e1c8415d86612a8a18e446789dd0886135c65a49dd93ba37a221fc2bb07961ca421f8a1f8f12389a50cc6d10522130426b80dc942b26842cb49fb9d161a4a3f3c29f119d10fe133826104da483c15d83cb054e1f9c87d8673087e088c10e89af20be1b44467443f8eba0f2c1a3841f11ce1da421f886d0d2127b6a72868c92570c8c163480d8d1a1a3c04e81a485770f2c15d892b101a50744f2839493d30d6432f8924925724ac15d83cb101a408c6f2480d93d20aec336869f057624ac9a4880d297d27a649582bb0cda1672495c2bb079624ac154839503363792495c2bb0f120f2c1ac865f12563fa44cfd23506e22492495c2bb241e1e241e5954b04ce02b414e866d295a165c842835902e60ff437086e9125518e648384868afb4d4c6b442bb8afa0aec91a871b13da18e44d18999933235a231cc99f0afa18e24cfc3cb057626bc907905f133e27a24f6c57d253927a64cc89e885770ff41bc857d04da266415d49e986f215f41fe82ba93c300bc00f813c933737141ca457d8afa266c1e5899904da382c6e2805b0d4638621f4cf911f163dd47d38faf07d126de06389b69373241c186927f0a4126de06b822a91cf0f2c68583470b2e239a4cdc3cb13360e5409c857d133226bc82f899f8d46114c70c499b84da26642be400381d20c1419d882b119a49f400149998e9e0204339457d87fa15f24c4c36f046525ce27f893491730f2c39488b892df3d9476b4905807200dc7d948f997c223e23f3c661214e1e141e58905241e1f9c4b788e5019e13f4389870f0e22417c4b9844292e3039c10d4925aac2105a3efc7df082d1f9e3c283cb2a960c343f382a70fe60e5471e91228fcf0c343c283cb083e105c0ce926b0fcd236e5348a8f18c6234e3568f208e8308dca4194b88e0738f41fd90a5083d1b162e08ad28afb0f2c46d86c50f1615f42b593491c9228fc52888e50e2a1d049be838f0daa016409e802f090a0aa43818d21213a469c7d0854302fe291a381d08b12e23e822bec6c50afa16743c58703073522e6a738bb30e924e52381c3cb0e060dbc3a4898507de0a4c847470394a2426452d8d370292316a2e1c8d3233515f633085c3131215f452886d517c242745228c410292341a2e1c9890e0619842be8a511332249445c8c4d1a7232641f183690b8522e60a488b8924b1b5449290632139266652e8a25145e0f8c1b489988b8719843818d310b862e3245ccc55183e2d8400b88b92a552666330870314aa28442e1c5ff0d56170a4c4c57d1311264639b91d6931334d46b78a5914a231640a48661124b1b54845909c8d8b24948e885710b320f2c3c288e52ab61c543a0838f0daa1b145f091b0924b35b42b8859907961e14472955b0e2a1d041c786d50d8a46c447ccd211a51236e47c8925120a26dc1e58d0b07a60cb469b8d710d5a1cdc46d49259ada24161e58d0b0f16506c2ca955b054a494247cd1d107961e144929253147e45b438a86d5071e241447c8da123623e840dd8971892612448cf9337234d23e61e58785124a))) (q (ReplayFast.packedGroup 6 0x1f5603a88f884231f540788075042219b447cc57b07e6464c61f9524842303c41f98075045a1ca44b78f7d144247443d986690cc21b5447c826b027a492c9ca87430ae243e48e58b3714161ab410848f9871a37143908715003e25a42af857111f20c34084c1090b6d25beaa080f10466514c3f787150712459c06287c88f7b1ef41ca838f04d60dcc13084672491211e1f9822d14423ad450247bd8f7a1f5602682a91b891ef616e87bd04d6175439480f10b4219a409e85990e8608b4179910f0cc2492a3dec4d70b421ef42cc8743071a3714390801f0ad2376c4b98a188f93035c3ef8a1911b51ef6aa080f104661fbc1c480d7018a211a179c3f30f661ef43ea87c9039e0b0216ec2dd05e62f2a4b4cb330909135e33685a085bb0b7413582bb071e04f408b811309ad0aee4e68e6d0575251e24190251c46036c84f46958d2a4ed434549299a7626745114927944223e23efc0d7018a0d7216ec75d01e208b43948395071a1c8438a871f06e20fcc6e28775009a1f7c34a8dad0cda23b42d0857b05ba514c40e8f7d144246dc492cfa7091e46f216ec66d1b8a013416e892514324fac85b434181ae031416390b71cca0a5c1a082ac8fbf0e546e2804d01e20fcc11687df28a616642b88f7d144255a447cc5c923911f7e1ca8dc5009a007c078838d06e21c7c38a8721022a1f7c06380c501920b1c0b485631cca168433086dc91b70d74a58470381ae03641ae87030ad11f7e37781690ac616843ef80db108f0d7452f47df81ba15a4a9187039432120a377c0d701b20b1c1ae8e6529b20ab22e7c68d10460ab223ac48727be1bba15dc71f0eb62732078c2bb01e1119ea4c8967006503c649380f087d30b1c4f642bb8a220672078c19d0a2203c2132c1f321a903c60ce866f033a0f2c1f4838f0ce203c413394e7135e09ac4e6871f04da098415d8a5108ce0f4c43686630eb620142cd824f05523dc41328a5a88cf0fa41e5838f06e603c439082a7068e06f485f42bb833a0f2c078826104ce09b413583e929ce0e3c4d789cd06e6119c38a86710ad611d438f8721049e0aec43689070cc632d42e7880d0ed2395438142bb8ce215ac12782bb0cc6173e8e88c7708f90aee15d84750cc6173a15dc3490575173e16389ed0ed2500c20c8357244e256c2b4426599221d4447491e911d622b42e788f904ca4d6453f47db9e2a320a3d0c75d0daa0a9c05842458c2a203412286dc8eb7134c6f445cf94f229dc53d90c714e505fe0bf91ae8b97236c546447da02647d494e43fba20e2a321f4c0f104d604f4a40924884cb47d471d8a8082ff172c6d38d9d0b8a3612078c3cb072a03c40ce80871b8903c60ce866f033a48d47f4837101e20ab43318a3c81e30674251819d246a19c413283cb072a3fa41a4922707f6481c38f834d06e20b1c2e787a108fa1f6c14b840d100a0d341e5839501e248d41b88349058e06747f4848b07fa26741f4817f14490fa67d88faf07d21d6c63c47db9436067223ec7150e4211f21fdc66303390bceab4924884cb0d341e5923506e20d24163819d1fd2198c15083fb14a2099400f859b1efa20142cd87210fbe28944ce958d120e0bcc3ed47df8e3e27b43b48419120e1e869038e6487f748d41fd819c88fb158c253856887f71c5425b84a322cd09961e5899a833b09940ce4299809e0234026839484cb1c6c3b08299079648d41c782a513ca51ea0cec299033a0aa47f4419d833a507414c83cb13ca28020cec3fb053206741e58729135e49ec1368e0b04ca1c5438f89e508fa067c0c88565142a18ac3b487a088fb013488743fb85320aa414c819d07961ca41ca9235009a1c5438f83fb1d72443a1fdc9af246a0a641e58395009a27344f2819d05460aac3398929068e11f419483fb018a45940cf808c8c7f088c6d88b848787310468b8d111e32323a1dfcbdd21210a661e583bf0f160a643ef829907961c6c9bd429987862c7c1e1819d0e960dbc1df82990c7e0ee41e58d0b0e520a4c5d989a1215d18fe1e58d0b13110a660ce83c30e960efc3c58299081a261214cc3c3077e067414c858b239d0a663a5836f1fd20f2c119829907710f0e1e583bf12d20f0c1df878b033a0f2c4d788471a16107c11089e90c7e0e3c390871506e615a40ce8f2704da26c423e86728c7f0efc42389af078601641e58d0b0f16107c11089e9033a3c9c13682611ca219cc3a3863e908f0a9c1e1c3bf033a211c1a683c2908f26bc91a87150e420f2c1ca878b083e25bc2e7863f8c7e15a21e1c3bf128e0cb44d089a3077e06741e591831c5a0f4c91a835f1e4e19cc0408999194e4c144fd83c3108e1e9c3738fd293f72ef4158873911a62ee24a3c34907960e5491a83bf135e1c54390878b033a10642e782210e0e15a21dfc947077d26361b78a4c877f06741df8743131a562c924498d8cc20efe1df95071319275e65d89b8931b06741df836f2a32539c7f4898d283a48444fd498d931a0efc0ce836f2a32539c7f483cb0e52252413089d7215e2ecca86816105324aec3a583ad190639448b894ed0ac6484c20f49d7833a1d2c1b783cb12921ca4a8c83ad29ce1a643b994ed2576388c10e8a38933f4aec0d2498d877e3fa40ce83cb0b5a0a4c013950d17650efe4c6899f077e275c705867293af291c1368672877f26bc1df819d0796) (q (ReplayFast.packedGroup 6 0xfcc11685a10af6550409e83e92b2604449f6820f841e24a2452c5510ce50c9e3b8899f101a0c9c4f6455181e219842a883f3210a165c3e4919290a71dc4a28455181e200d43308771070e0fcc1e787650f920e3c3a387290cb654fc07885510faa04e44eb9473051a211c15692f3011213b41868e16908f03fc1ae47d58af6464a2a8c60f0e8e16842a8819f12420a7c45c47b38556442a07bc08d01ee442a122c1a5048a026c406475ba7da0ab223dce23128e10f423d935c848f036c06489ed06ba091c15646db92ce14dc2db4695a2be445c16b90028d03099c3404687933a3f8c5b346818406236c19382ac8af33e54874909128da3fd223bc6db01360fcc4fa895d130e27e44fb8ccb1c8911ce2fc86371c6a18821e1c3c31a2511468ca80a18142422c84b43c387862e12221c26d29b90e8630a83959cda1d6a133c0c701921b72122c6d5034a1a1c34080cd0489087630a869484070c741ae40a19ade418c6b54035806a1f541d080350faa099c1ca80a10af2165442340a1806a0e54050891082bf35b43568d70814300d41ca87d504ce1ecc718871b2a123f4482f87291c121a9c228867301e200d43ea82670e521ecc718871b1c1254241ca86a71fa2417c22887c9119e1c7c3ad821d141e02a436888e701e20fcc5e58e310e365424239821f0d5223b41ca82671fa2417c38f87210142064410140a1843e05cc0d5815f01420b9c2748a190885028616883f301420fd442940a1a0123b1c0508fa688e7087c0c9820288a3114438f8721043a110c239847726b91f563ea85150f651f5601a87b301e20e543c380750faa19a447347d5806a1ecc3c3839501e21f5448887830b2a211c472824f0e56200c927949925b2417a401c7c90d43200c76b88ab115a488c45288d713a216a497a86a09007200c6b3491181e201d44734787872a087477f838d20be09843c347d58cc203c401a87d500ea0e54473d2592932272482f47d5872a0874307838d04c2170a3e4d2310f7b4e841ec83df183d1ece01a83950af34924a4c896720bd0e561358e94871b1d741ca838d02721c8438a871f0af11dd601584db221117be1358261043a170c30a92bb13bd170e34c8de912561a2a2bcc729043a239a2afc5371bd914be8df919282132a2451a8a8d142e39145474035806a144408486710069042601a866f021110ce4029192841f267469d820f21f10426078810887f70fec50284330c664622219d49f150504263c6872902124742108ca2107e608b4108438f80ea474214cc5791995085606b80c511b5084610a90e88213261403a4035806a0a6404182a9133502fe1119194806b03c41f980350032009c06080cb045204f416e403581e20fcc1088729021200d4718826717961c6c42380bf071e464c5999348871f28846658f7d00ea1a6c90240bf908e23b46e2805313c21dd41f993e528a638b435382fd09da455434480bf1912464c2bf893713b902fe5108ccb0afe4f3491840358212084401a838f0e2a02fc068c78311c902fe01a8395071e09ac4e6871b021208443948e0901e209b41f980d11ee2288405f82f3a692464a068c37302da02fe3de8672806b042407883f313c200d4334826d071a1dd433387210e2a196ca6e896f12d201d436a855f199623749a491ca806b2784aa080f102120fcc1088fbf006a3c9c3c186610cda211c472848513621c4405f8e5f13260b1c36e94811cca0344ab2937d2696244c84591b909263ea2068ca21078a170c9be8575184102fe3c185f4806b03c44f0810907e6084439480351cbe0bcc2f98ee3017e4d244c280751996464a05fc729017d00d61088515006902fe59992170ace034483e8dda806b03c41f9810912de3df451088ed13c2550410885e50a2e10cc00d803500a609ac0688715017e4d245608c88817f46dc87c90a31f4e02fc2478ec7237a1f240e144338a2e04f40568113140a3b1c9a48e2d191104260848e310e3608442f7950885e707e44f44109842217c41088109072a0e3c130826b06e600cc1798f2702da4334a4c8c8885e704241c78373072a098413580330e3e1c5438d872104da0844394859d0a5e155c0b482f3086638249ff8db28a5f0e3c38a8721219a322412d84390ad10bce2ab844309c202e2084c52f0cd21e8c297866d042214bc793945301e20fcc08483c51f062912084c729042214bc3c189850cc23c9ca2980f107e6429c28b81090f663e0c3b984e1191252642da9481122104263349541059a514c0788a211f3e1d64179801b003e014c13580d10faa1c843ef810924624e649d042f38e52371409e80ad0712045c92582f30e4526163ae8cec92231c8406846ef8daa01d466588dd232914be078859d07e6084429786ef00ea332c7c18a5a8ddf0844394875d0d3202e2297d54101e20fcc9f282330fde044438f83890a2a035c06280d90fbe04f416388db055a007c37780751d36332c2978d6891f33e0c64448478f06556a3eac3f31f06290c7ae8fbd02f63d6c24790ec842303c41168211018223f414c90bb05bb3b2404b8099219a288475a89108423084416e8a268f7b1c5497e421185ba1ef41088395071e0aa413589cd06e61c5439080f107e608b43ea88e5054e0a7447c8847125215c48b38d19087253b2423d3e502d20314056884691f308b47be93e5217d) (ReplayFast.packedGroup 6 0x463a195c4df1b59042633483cf02110c9e23082f38aea468a041c05f01e2020c193428da36a3e8c24891b6810702240418f270cd2017c078803507e60f3c3b58771051a0e4439087150e3e0dc41b987c911ca0fa42ca80c701ae4fb40b5822905da0b2c9798eb50b6e0cac1798cf114110bce1798b1b161a1744585432b99e22832179cb1316360f74ab342cb8d022fac156428d8112020c02f80f1006a0f3c3b58771070e0a3416542cd872a00ca165c2cd05e61a3c411934305950bce34085010c2e4d72166c3f31e4e1f240ab82890e3a1c4430b88e5042a17c42ca8145174a16dc47c42898d1a208c48841578d0a0a24340408380be03c41f980830dde055c304805f006a1dc426f8df1052314049ae42899ef25394144824c82af017c339410987423efa041c05f01e200d41f98771010601d436a88dd199646e4339862b0e3e182c1c881091bb64702084c48f091a3ea4a8f91ca8107017c221867280bf198447680f1010601d4330805f04da09ac08482cd08b1042601a83cf00be09ac3b894eb00be0aa402f826101e200d41e780890cc2020c179826b040614dc1f984fd27ce0e141c587650e520424a4c851713620a44153863d0656055c4e2420380ea4962084c03501e20fcc04480830cc201d4665805f079e4f9c1c2826b04c20e2c17987650e5211dc29b8109103a145c10141098e8e38b41dd83bf0ad2104c084447789fa48dc26e8517005e14cc10142f380ea0334067847680bf03c4330808300ea196c02f84df05e63efc166d49924b1017e33080f1010601d402f82cd05e70e4439085b524b10b3602f80350ee2022433080f1010601d466583cf07e60b3497984ec859b0e1c3b88661079e1d9439482cd027253aa166c2cd00a613b2166d541059a04f4088811708a218f4084405f8cc203c40418075013a017c26883910a0e0214179450780be03c401a83cf0cc2020c03a92f309a20e4407c84fd0e421ca43b287151d560dcc1f9808d003e1374283859d269205b415582a30d0d141e1b9807519960fcc71683bb05da06f49ff8cf10211134601a805f01121dac146c9e52a3e17d202fc09d0cc203c40418075051a0e44271805f05e727342689258851b027401a80f1011219840418075079e0e1c1798137027225b492c949900660a3412693ef05590bce27e807519960fcc4f084dd0a2e141ca2982f28a0f1d1c716853116f21c0c0a242f385e6114629785f11f050bce2e58a888107022433080f1006a0fcc1e787710e5232ec307865b11da020c1c5826104d60e142ed89b9103a1f241ca84cf1362116428b82030522114407887c905e50a46148829b01ba055e0ab90e688a3020c15480f1006a0fcc04486610cb623b40418729070a09843b88cbb04d626e41e785db103a1f24307838b072a116428b82031362133c3b283bd08a21c4c08e86c30346439c3698afc88a31dc42ed84d50c1e1d9431e8e65055e49649329305298232ba1dec493091a3e9215dc6eb0be232b2101c59d2692236c0278924810703c401a80890cc2183c3b88cbb079e1d9439483bd07221c841af871506e20dcc6d682bb09aa5624041808509be1142041c60f0106080c41186450d190bce1f9918c84071f2430785e507e6080c2728051055a1f7c9f6920902d23ad42bc420391da1f2426a86750c5a0fcc228913f00e64bcc34a82c70646141a041c44508a201cc9798083054623b43e484d507e6141c10182f28a0f183c7328655055e0b1c22d89931d6a277424c887510861dfa101c6a90da6080c283856921d63cbc2b58eb516321eb48858aa885e7167417943bd8cb603c401a80890cc223b4307877119760fcc1e787c9072a3efc2a88137027200cca39828d108e0ab497989d513ca067c7b984ed20ae27148c98c0f077a20748c7848d222e400c89f8b2d22f1154630794c50d420a4441188470aa11a86a62875b0d411a5634a88bd22bd236e2ce9349236d176e30785db1d121a42350c847298a0ab2044c0f1006a0f3c044824f04da236c493866120261f246288c1b0e7a1a8205fc6d5017d249e46d80f1071d24861dd85b691b700d4044838504d609b41e787650e52214c452c3ad08b21c441ca48538baa11ee7b9924888eb251c23d861508e90226044885301e20c9a429c0f100ea15c633091d0811300d41e7877101120e4439487150e421c7c3b288db1b59154645c868c88a3138c02f408981e2154404483278f920fcc36a8450811322942a880350ee24aec07883f3079e15c409b8139034a0c9c49092f30112067c429839500663efc30d8669210a1f244944921806a15440788771079e22942b88139026e0c9c95d81a51223233c1564571845a514c2cc85712ad2237ca628f7c91bf0fcc49348cfa7da211a452c551006a0e1c1e787650ed61dc40788729114a19a43a1858f2a7e2784aa088cf0c321c8c887853116c9233ea6289e11bb6550446782151491233e3b892bb0e3a39441f48053018e214a452c0f1071e00d43b892bb079e154445294dd08ae114c07887c9119e04dc0198609064e186c1f989111252237c49087b3a5e61eca490c771124124a611a911b12424bcc15590090d9245f2490c247126a0ab2488c0350aa21dc41e788a529ba115c07887c9119e04dc95d8453006618240cf824726ba236e26a9248864f205c19348cf8c12)))) (q (q (ReplayFast.packedGroup 6 0x98401a9027051215ac935877105da022478a839513610dce1908035204e1d3c0788dff0fe604dc3b8808906e20fa41459249068219ca1b8c28f27da0ca652082ac864300d481382890ad60dc41308321071604dc19480990136027406680cf1e2a1a0c6e1880c8653409c3ba8e5286430984813926b0ee20bb40448f1504c214dc8fe89b085db056417681a90e220a6c1f483b306520c843464371806a03c4813836f0e5237fc3f981370ee2022478a832b0e2637b21a0c08b0a3a4d12195c539051635d412642ed82b20ddc14d81a885bb0ee4165c9d505590a2601a836f01e20a243a48293237602041da82010c1e23f49df8ddf0da2399215dc36f2ad213541c882611b76170a144c0f105120a5e6579265043a3f4c4fe83d90e5a4b1a144c2890e5e1cb46b24289851203c43a888eb11860aec3a8829705950a26078803505121d4416e88eb115a0dbcab484d50722093c13086210bee170a16ec8f510be23a48f488f10f4e356466d82ed073a0b7464f42ed967e0bb457242dd87b20b7414642eda57a4e3c1ec8b4105bb021c3d642998d664b6a144c03506de03c439482890e920a4c7a191bb010249dc100875d0c1e1c8c47e93bf07ee1b4406d86630d850a26078875711ea217c1448157a4ca08747e9815713f90a26078875705120a6467082cb9ade02848218ca485331d5c47588c305320aee2d48cde85331d5c14bc8e923d223c43d3828d81424b6c146428981e20a246708d6f194a0f6405f428991e21e9c1448ce5254e3372144c8e923d20a24146cb6f172a4e3c5ce428991e21e9c8f1424781e25454a86828f225238b2117c0a10dc5087654d85bf171d085638e93f884230984813855e841f56848f0816d855e06bcaa94157866a4e0c65740f7a47e4b6a05fc3f5010f1aa46fa405faad2496201ac0350cde017a01ac05f0a2a00d4336805e806b03c41c780f1006a0f3c02f80bf0cce1f24476808707e61d943b887290cbe03dc0ab826104d60e1445293fb0baa13b4269803305520a342cb815b0a6a4ec40918e7f13e1055e078872907221c8438a871f06e20dcc1ca80b31b5a00cc267808506820d6c15688170d9e0a5a05fc05f0cce03c41c78035010e02fc1e792f302720e1c3b28729114a11ea05fc05f0cce03c401a83cf00be0e2c0438139026e0e1c3b287710e520e3c45293fb017d03de71189470062087205fc1a50dd21bd42e7408780be19bc02f866d01e2017c28a83f309ae055c3ea408380a2023202fc05f0ce2020c288805e810703c41f980830dde017c07883f3010e03dc05f808b045a055c154839104220dcc15182ab100a05b4107421180be0e4438a84ab22cd02fe07b808701e2017c1f987c9017e10cc70281a92a5e08bc73f80fd12b502fe0418087017e09ac13080f700be00d41e7877101e2084470281a92a5e39fc0ad81a507d10846078805f0cd6020c04380bf049e1f2407b83f3045a464c10a8f7d07f6084210ad3e529a103de25b805e817f00d41e7877101e20ef2043c0f100be0fcc04387c9017e03dc045843281ef020c05f874d010e00d41c58387079e1d943b880f10e52091c116954128a6201416582151efa237c38e81450b6d02fe02f84bb01e200d41e787710106021c1c580bf003a04e416582150e3a1c443f78562817f021c01a838b070e020c3b883cf01e20a2409b80bf0c2e03da144d541027a0b2c08881170e22158a043c03507160e1c04180f100be1dc41e787650e52021c2cd874d0116091e09b8139017e00c430b82470e464d7426a853a817f091416540878b1a5504144813d010e0b2c10a871d0fde02fa144c58d2a82044408b84b9017d055e14c8a20817f0b2c25389228113185c12240838cc6017e078803507e6017c04183c501120aec06b80be821316543d140d7821219a41e787650e52035c1c8826b1149035e1e787650ee21ca439087150e3e0caa044c0f1006a020c02f808907e60f3c3b587710576035c1c5826104d6055c472871105121b549f383c285130fa406380ad1ee6244a0abcf270b2a0aa452283c507e60efc9f2816d023a16dc48940d7810603c41e2805f07e602fc0418035079e0aec07883c500be0fcc06b8b850f661dac47287110e2a1dc416580f7848e4d740ab828881af022415d8f2701e200d404183c500be0fcc1e787710b2a0b74979945901ee0e4438f837107d2035c4c982ed1d6a33c450140f7a5e62e1402680f685bb022415d85950106017c01a83cf0ee203c416e83bd87221c7c1b882cb87d24fb416542ddaad2244a15dc8ed0107017c0788035079e1d943948083049e09b4135838505760b741d684590e565264401924e85bb03c402f808304da02243398f270f920fcc16e82a9214e0a3216ec05f010609b404486730b2a104c078803500be020c13682bb0ce602242ca83cf1e4e1f241c2826b04c20e2c1f987290baa17c416e83bd08a232243ac85370a7245c42da43bd8ee24f940b6811d0b6e00bc8aa42bb806a020c1c2826b04da098402f80f107e60f3c3b287710e5211d445287c905760aa4146c28d077a249215dc08300be09b404486730b2a0aec209c0f9009d0aee078803507e6020c3b883cf04c2017c394876504da09ac1c288a501120e2c3398f270f9216542b585d50576114413585d51ee6322215dc7c908ea0fcc9f282bb07ba) (q (ReplayFast.packedGroup 6 0x4efc1d680d7015a0d6a059c08900be00d4a83874506de2eec33686690e52506c3c186711c92429c36a80b305120424119875f05420a8c11e80530c7e1b540508f488167017c3a2941b06de19a4394926b1bfe1d9414e82cd052d022602f8671011200d4a8383a100be1d14336869901ae04e481380b3026e0e2c4cf8157048d04e63a285990466392414e828c81af017c3a2866d24d637fc3b58e49257604e42cc4089806a541c078805f0e8a19b41b7872928361e0c4c282bb01ae0e2caa08233042a0a84932808900d60ebc9448fd313fa0874657833507b23b7a044c3b707a6022206bc0352a0e017ca0d866d0ce219a43c182bb0d321ca44c280d727f61d141d0848501e20dbc3ae8dff049e09ac14e82a913620ee481f83b50776058c2fb83d3277e08a405689130dd6493c31088ab115a47a446b8af7162e478c10e4139853a0ddc4d840b38bde0e32044c21d25c63f4a040c45927f5017e02f80810a2a474202fc03506de0204394805f011202cc130826d05364962059c089006a1d2c123828f01020dbc07880f724b102260408089016609ac1c5925911ce2cc2059c081016619cc28891d0816700d4044808100be541c1b780f10cd60ca4a4c80b3026e04e410889c900650846145860d070e0934156929f05d902ce9a4859d0735022602f80f1006a541c0408dff049e09b41954071806a1d2c34c875d06de1ca46ff807104c209ac3ed871d048a17841b9929a80bf1a6407880352a0e020410880b300be04dc09c80891e2a055c1ca89b106e219cc1a091d08167084434c875d006a0dbca83808101e21ca413684430c1250d405987131bda4962108c0352a0e37fc1308329057613542e1871d27f208421b9c16329920eda162c3ad058a00cc7f794ea858b00c4162435b9fde13b20d2c771190600cc0d29171086e53aa195cca719c62e6c6ad8d6d25d635a2194c08124b10ade22b862a852f1d1414e93d881ef14c407b8b791c2101c601a8eb31bfe09ac130874b06de03c4394829700e20a3c0b282b71c210c86230847285db27541d942dd9a6e358c2308d14851b1dac3f94233806a0dbc12383b9071608ca144c7450cd20dbc394954113c214ec30c87230eca1fcc3a2898c82af0a2c14783e881030204a8380348103020432d808104da03c401a894906de37fc3b8828902ae18ac38e87110c160b14123828f01ee24841db4157810209b43358289006a25243b2836f1bfe03c43948157026e0bb4333805b051a0b7438e93f918d90bb609b950d05970a2c16542dd80b60a34a35871312ce0caa146cc91051a4d3c48985bf0ae62c2a146c75111e223a43d391e91fa60a3493241578102199c040862701e21d3c040826d006a37fc02d836f027a045c808866b12921d94394872327a21cac9a4875111ea217c2db8156858b455402985d48513020413680351bfe25243b2876b0ee20dbc0788729286a110c304866700b602cc3898289026e0694145824d058a0b740c8819f0766377c07b94a924910b7614589108513550426f85c28167016c9ca81a50516233c16e40818102197c040851505da020434f80b3006a0ca433784d705121d2c1b78729064249ac6ff835b0eca09ac803843529d50c864f095410f460a6c1908ba322a90d6e394926b1bfe1d9485789b08513006414443298e5200d41b780b305da5434145829b24910bb6040874f05da1454337908485db020428a803501660bb4648835b010211f40dd824f065237fc13c94c50dea0ab2194c32911e222c48098c1b0a9a3f021adc0810a2a00d481380b306de32443a8847d11d64a749249013049e230c2fd8dff026e119c14582470e261c442da934104990ca63a892750e6234c2176c66f01010b36925903e85971d2c1b780f10e52409ca8a816111fa320c7288033087a15a215bc8fd0a6e03da059c0b3006a0204337872904d60dbc3ae88a50a2a214a14bc26b04c21d741b780f10e521d2c3ed83b9076a18540b288fd136102ce05980351bfe0204ab48296848f0dbc1dc93a7048d02ce01a8dff06de02040788729204e04dc05982978a2a4922144c02b297a4fea0d2c1a505990856411886d27d60b2c1d940b38166069419587130b6a136c26c80330516093416280f7076627540ae835b055903de89485b6816708540594081851200d41b780f10e5203dc3a48293237602041da82010eba183c3918297207e156c32a86d307ed0a5e07880810eba0a4c3a487290c1e4f0c1b783b507a646ec100927711fa091c4d88663081e18442a786550e5a1aa4790424786de0ed40788dff270e0b720acc6332672205207bc2ed01e200d4144815901ee0dbc394824704c20a5c14dd4990c323eb2123c0f1006a0a240ac80f705da15ac1b787291bfe1fccaa089e10ed618647d69249056e17d40b38e1c82b30564924874f06e5056601a80f10652056404e88fd0b6a0a749d1415985da0ca401a824719220a240ac949913610566127856b026e05647a981a907b64d4c308829b07660f4c97a854e865300d412382ed204e03c43a7828906de37fc09b8329070a0dcc4d5432985160ca41c3c7df27de4e1c746824c870b526401942ed8e9e0bb492483738a2219ca190c11721b50bb601a82ed057503de3a790690aee4db459191d50c0a4e3c35980f685db0bb41b9838b06421e1c92442ed86e6) (ReplayFast.packedGroup 6 0x8ee11d88f510be091460f837118b9091642188310476084403a867505822b545628ad91276100c200903907ea36fc9ab80eb066207a435c825320f108ee1088c3283a3084c168821106a601d433a8ee70ea623ac47488f5108647a441c885f07260cfc122847923c256841ea942106d24194201840100ce08ec18580eb20f207445618abf0d7243ca122c4d5041e2f8c5f29369070e091219fc07517da2f4c5a6833f071a06bcaa84393842201d45e08bd1177e0f641fa86a91bea2002109c21106a601d4109875311d623a447a8831108647a441c885f0726523c521839b20360ebc20181db155224c455382ed885a0bb21d7cb8316d62dfc1cec60f07190e6e5b48a9316ba062c5ad439386a60844109875311ea217c475884300ea0e4c1ce833f075e0e6cad083d515d50ebe10882c1157e4b1c548439d90862fa4107839b97c62d447ac8be487272f045e88bcf177e4bb45a7414b95c22c748f095a12842052c15c810509850e3e0d9852c86a7145492482110a2a01d426a86cd18ee1d4c47491e911d6210c1a9807519ca31441078ca886a7084403a835318a20e2e04390f286a70844a3f433f8bba2fb2109c72d0e660cfc7734211806a0844109838f0d4e0f341c5835307260d8458d85c11e82093c64e834d05ee0abc399901b0ea60754a1588ea872731441c5c353071e0e2c10991d30ca2406a1c5c21318b908461c7835304224a7462b873307163eea1c8c3cd072108461e686a7042627f44b386fb049e0d3421f82f7015608421c7c21306a6523c5ce43538426301219fd48f16d1084e01a838f04260cfc1e6934d11e21a9c7b788eb108620c41a98ca51802316499d81d526c10d4e9a688eb115a084c76b824f067e230c1a98515055e1f0c25f9249079a1d7c2758d96871f0cfc1e6934d11e21a9c1098f6f11d6210c4568acb162e3b5c1278353055e521456f4213806a084c94e821317fe0cfc9a688eb1062315c92b838ba3a64dba19fc0350736084c1c5934d11d247a4475884310621cb419f8b97071e2d841f1933b1b2a0754a2f438fa69a23c43d392cb16ed0cfe9a688eb108622b49498bff0bf63b5c19f8b57179d0e2e109839b006a4d3447491e90e5a0e2c1c783e307262a946ca8aa6873700d428a839b0b8252d48e6439b8a2a52cc8e64393a69a23ac421929317fe53c455543878d52534a109c03504261a649a688eb10860e6c1c38c0b291e2cd41278f29079a0d3417b839315c50e1e1cd838704264d3447887a711d6210c41883fd073a0f3420d8c0b0df6093c8fd83af1e960abc5719361190e07543cc85bd15990ef658188f0875f1b142ae439d96c64a4c605439b842613541cd94d30d523144775949c87370e1c1cac6991b7606921c3c0350cbe1e241098387079a49241c8ccb90e1637b21c3c213239a523c1c385c117210e1e109934d11d22a845518a93152217e48ef85bd0a4637b454f421384261e2c1e691f31bda26849a688eb070e20c48e9930507ae3bbc64443878eba1a641098fab0e121e2c1e691f31bda4c141c68ade842714544d083870c1e084c1c68bd7291e2dba1c7ca9525262ab21c6d34d11d6210c77594850d520abc7324387a69a23ac4d0884310620e1c109838d24ae523c0ea933b16dd0e366008bfd1f0a2f5a109c21317890e1e4d0838b0c360e3459a948f16720e1c7c28a94871b2af45568f85157d0e2e549929315550e1e28a8aa6870b209476b43738f6201fa1b8c8eb11ea20c4421885f03150d5e157835686df05441e8435b8526198c04443578d5252521a0c60f1a110cae1578a6c86530abc86f42ed966a0d849b48e0326420f7c79d923d0d7207cc93c94a4859b17e494a42cb86ae0d244d780dc858b455c5fd42478c26091a15dc50508810a6e3ae933f01b20fcc14993b912be256214bc75d1b5902be22b80ae8523019461e428d8d365482021c1e300850a262f88f1284f71e2c2c58ed884db0324a0086c284d71cc439789d884c31d2cac5424d83f20eca123c3752af502c61a680b0848b2f945ef842d17a508f681a90c7168108ce7578ba0842b53bc108c2c30abd075e09f90d8838b23046e54171835a06a40fc8170834b1354148911e82c744447fe86c922e504e62598596826f358469a84611a25042611b86c881ef284c68b40f18f16521a06bc35516e60ae2059c1c5218a158a044c60f125901c62148e731ecd017e5858525161900d602f866100e200d41948eb300be0dbc078874705260ed48dd8167267e16b4123407180be198402f80f10e5200d41b78749052646ec1da8201267e0ca4038902706ee091c47e82610a6e09ea038c32901e2017c01a874906de0a4c1da91bb04024cfc394903f22d61c742db405f8112017c01a80710166163ca8681370ec20b2a059c05f00e200d41b780890e8608cc14780f11e4e03dc9244071806a0dbca83805f011219b479386690e5201c49358dff0eca09841358671215e4aec0d24089811200d405980d7021204dc02f87450ce2409ca83836f0cda19a4394813905160a7423387f30ee21d9495d82c48273017c3a28671204e19b41b795070cd203c4394824707720ed4130838b032623f43d08e5303ae39247f794ec821300d406b80b300be19c409c40d78166017c01a874506de541c33480f10e5249ac6ff87710eca09ac338829d076a))) (q (ReplayFast.packedGroup 6 0x17e27d84f9234901665258a8508c229aa010c5010db9000e001866b0042000c39381bd0cd20164333865b192216749a491390ea204fc47480ef23d254f432886bf0826431c8d883d30daa3a2c1d98697234645ac31890d30b6e075402f835b284a32ba02cc0030cd216749a4813f2936413a010c13f000619ac00186690b3a4d248278003053a1a8c150872700423eaca668823277900861498667053a0a84147828b00423f9c055841300b214dc8d88ded0da90086a6693bd05920fec92440038006144401040efa09e15dc83490dd20d5008609f800301de198c15580030ce2166c402904f01de01cc09380210ce220141e98671293619443d6866f0825008678981bd068e0ecc7468205028e45ac0fc85b7004205fc39591af0ea2172447987a90319049e15180ef800619c424580ef069a053409f88050b363e741fe904f0072049c20690f121b2078c41d922e824f44e41cb83b3232645ac869841d024e456c87893eb03f225e20a6c2a101df000c338848b01de063c402859b027e3e748b983ed07fa053482783b10072084ca1c92f904c906f63898392831f03bc00186711df220142cd813f029b45cc84c814d03e646ba077c0030ce203bc402859b232645cc84c81f1027e053684c8f9d072e3dc482788a302060532077c3470ce245ac0fc816b023a16dc402859b00b346bc530924480ab1c1c32a400381de1e2c00182c70be9000e1a18293068203bc12683fd044e103400180ed20462794046801b037a16749a4823280070d041f783ed01de089c06e840d06861d2410982930c5a09341fe82ad00aa0b4416380592376213c7b893491f3a45cc001913880b30fbc8b5818f02d604749aa934921a6413c14281b9036606fa02ac05504ee006c02c81bd0b3a4d247578284868703bc12685150ce50d06077878b058e17d4077822106821d241499573272605aa1a0c0ef044241541a0808d003605ac15183b2868303bc110824d06820d6433943418f1627ac82a834107660ab40b5802d003609da1a0c28f01ba143c33942c7849a1672148d13509ee44ea0f1c1e503c642648b590d2850b44e41f683fd072e10348b98305050a49f4415826501da408c5d04265a27245cc1828f9d055a03a419d82d11d123b4c7f940ef849a4afc2cf83fd072e03bc0768ffd05220fb41f7948d21e2038c1a0862d0e920a4c1099139058e0b441a69173060a0992163c3fd072e0b1c8ad8d0324fa20aca33955c8683146433942c1860a1f32148d2bf0b3e03b47fe82910ce61b841ac9173068e039490a82c100ca4262077c24d257e167c7ce806301de19cc370835922e603a416083ed07de1462160d17307fa0e5c8c98347060e26dc9138343090e46bc413882d234607d44258e9709ee4eec8d48ea72362456c34486de81df3c4c1cb87490526084c14883ed07de03bc8ad886d20fe0b3c1a6869b0042022451b88c681df0a441f7829322723e741fe839706aa49f496b882b0f5e03bc878807920cd03be79e822b01de45cca338ffc85230a4c89c8749042618b41fe8397232655cc148947d22d60d349f5880f21a632348ad426d87de0fb44e2424d849a0fbc1f689c5078509361e1824d05560a8c16083ae849b0d041e1866d0cc21b54934841b07220ebc126920b2b120364243826d027e19b4330842708263d24489426d98de415409f8445101232141368fc7202e2cfa136c13f0cda198421386bf04da1942213d01713f9106e15085f1068d0d0633683c32a520d02209c6bf0ca21acca9e426d914e54f210ac60904e608520e1c74905260ddc0e1875f0b6e1c2c8f793a304da0fb49708dce881f1224242843b0b690fee35186090349015602a900c84c70e84019826308ae53721f4c609223d0e7e229845713750e76aac8b90849b09341d7439b8aa60e7a1a0c7451e4e084c330872506821e2c34c839d13090d0679382c10e8a084c33880350a120e6c28b801b01ba09dc1a043c5899e140484f43c38b3249a21dfc7690ee2107a12fc37504bd0ebe9cb92b4868302341a0439b82d6145c1cd80dc873b0d2420482a11d1a0fa21cdc3ed23890c8612a832087271c74390903e87234e8c1d9916b0b6d0e1612a8384814f135418680a6870f0e1ca7d438d903a243c2764387a5a2005a12fc25f10810d6e55a8ab70ba24aac85086a9157a1d241ad4353852646ea1a0c28f05590cfe26a8f730b8600742ea43318b4e3da2185c3752a590bb63ae834080db1d7403642c18442507a15cd3db1f8a0ed2148c2930e920d1cab99393299509968fc833a810300640158080848b0574873423b82ba069c0fd83b28463026c3f14213805a0dd414593d884234cf44cb420f8f92463a0e8c1d104ca41b20e8c1eb03de426a0d8c7890721052e01a8353042201d410982d103a208ec399901b0ea623ac47a884310be052c0d88427046232a20d8c7330ea623ac474883920362cd41298259190233944218e9110623bbc1b087330cea0f8c1c6948526764b041d385f7057206c447182911031052e10887330ea623d442f88e9107247a44758843166a093c80d836105a201d434c867505824b0412282ed041e4784ad0917b117a05442fc91df0b56052a176caed15d224f417642458e661d4c47491e915fe2b6c1ce8af68477074410982d106a608ec4758244847708ec122d34d18b9) (q (ReplayFast.packedGroup 6 0x2be72f89930002256c091402d800e1a94393922904d202bc334865b1ac600b4313860b0c121c4438f85f70cd6199c00386a505a21c9c30d88dd0daa1dcc6ed81511ae235f406a877d120622ec16e863681ab0f4c66583b5072e3f1406a40af8d4a02bc0a880070e4e1dca057c65b0cd600b430584850c4e183430487110e3e19a4134866705a2186c05785970b3a474c03a839705721b5405080d5a33e457488a91a704720124211825d0ffe201c96b886706aa113489e82a31e9102be32d866b005a182433380af19221b543a988f10f4e46c4371854e815f196c335802d0c16121431386090cce088c05782ab0c7102be01686090c1a1c4438f8269015e0bd47f382b900e902be13482310cb600b4304866b0cce088c30584850c4e1c4438f871d015631b431c80ed05460ddc03a83cd13d638cc6858db90f3e279490a812280e301a404a8070805b09a4a7c84e90059025e23091a2805b196c134809705ea00b406a87270d4a001ca7c8773079a19a4333861b0202205c1f980750daa332c46e911d22fe402c0849142805b036c134809705ea0abc06a94f90cb619ac39386a5000e1dcc0a882310cd2199c016856b0b3a145c09c82a3034206640cf83b315f20f4c68e85ed190a16dc58c8afb015e08f44fe413982720ab2016c0db04d2025c17a80d50e4e1a9400394f90ee60544118845304e619a43358667006a058c9a4851703ae221c016823b055a0c7c8e1423b833617d20ebc23103ae0a8c11d897701ba0ecc15f904083af0ab4122944482c709a417a94f90cb61a9430d8163222208dc89c81399f8a040626f935c81b7035413494f90cd61c9c3528007012e1dcc0a886690cce00d4168861b210a04e40b18ffd222208dc89c82a31f3a07140b990c103ad035639386a5000e09a4a7c80970ee6054411886690cd6186c06d80d505ea0404167823501b2036c13589c5027109ae135908502c509ae06c80db1389040626785011be1035613484e929f1025e13494f90cd2001c3528727068a025c06780d9138a0d6c39386a5000e21341a28097019e03644e280d505ca0aac334866b006a0b440808151210a0e4c7fe8f9d02e60712080c7270d4a001c3b9409781aa0a6c1728df1069e0a8413494f905560d141a6832d08a600d4334866b0cce196c35282d1090604047418995004e025c616907508aa0bec4e4809700ea09ac1d987531f7223d40b981ad10be0dd41028407131d0bee04b80990be216740b98375190a2532080c65b0cd609a4a7c845309060d3c3338521000e1c9c08082ef02a2035414d82e51be20a84155834d0cd219ac32d803505f652a49a4839285f70b442ce817306ea358c871807481ab0a6c1728df1069e0a8413494f905560d3422986690cd6199c32d800705a21c9c17d8483072207ec06a80751ac614842fa810109d205442ce817306e90d6e317813881ab07ec10081ff07a60a84155832d006a2be47098a2d0b7614842fa856b09d20dd46b1875701aa23a467c8ce919fa33ec67391e906b50e461a2834d07ed0bee1a680d9068a0fda172c3450cce196c00386a50e4e0b94a72429b84d2137ca7c40078d4a1c643ae870f0e2e1c6c3b2865b0cce09a436a82fb0536001c272840505fd0a6e38d870f01624cfc1f9829b26b50dd61ba8fa1038a40021bad423038a3fe431a8fe486b71cdc35692a08687039c66142fb8e4e18ac3b18722852f3f1c0a5949a851f332c0a5855484db1cf439a8c7c800b00146da40a3884a39c498480a284c7122c853415d8cea131a0abc6090016199c32d81a52491032e5d8846f233e18d48994029820a00662d88ace801700a4065800b0f1600d400c8027286a04ec0ab82630a2a0572131c3cd05f5057600583ed0d32033c04e809b1b86427a0abc097013200d41ac834d08124b24642894b129e24e4499895504aa4a4c7a689530cc22532065c00b07da474c1128029013a032c1ac81570d32427a0abc0cf013a026c1f240cb819e027404d83bf2946427a014c26d00171e2c82a89eb001600a44d3900f0ee20d641a480cb02ae05746e38e17213d032e04d809d0d220a847464029806a1d740018029004e0274065816b264e170a005d0550e963bfc14b83430442002c1d995010ad20a3c28180dc801705941a182210f1627ac0058eff052e00d409f8f2720aa0d6c14788fb27460dd42f88f6d087214441318ddb0da60e4c1c8949b202e35c21c9c13f279e19448274391827e03dc9b19367202e523c7e3435b899e256a1a1c78b13d63bfc28a829720aa10641a387710692055c0b38e1682af0ecc993957302ad002e0b082250b16002c0d542978e963c9c3c589eb20aa14541a187210e1a1c7c1ba82970ee21a5ca01841906924fac11086930a1a1b4433943438f1627ac3a590551c220ed40b3828f01ba0a84a0183c486830f4c637433b85623f349b0432b87b24de2163c3d90ca6437ca4783f520721e9407581e9061e1acc8c0428b8f1e1732142cbc304aa2d7a0c5c85f106e21240c542658ea64d343978d22849b4f5c5f34241920a01ea119c069012a13c4994422781d60b642f1820d0675084e100806a83c7090401a8276834b1a640d2418f8dfe0cac37c417f8f16374a0a6d01f1169049e399824f123103be07289fe80234bc4966854909ee00443e8400591320012068c74501a1) (ReplayFast.packedGroup 6 0x40ec03584a10f8d02fe07e90e50212037c0798fe501f23e1c03e94b720761ed43fe87af00c60314a6d80bf042e073c0a290c2817f03fc895807d01f23e1c0798fe5065e0712035d13500fa031414887af259a02fc29e913b002242040c9806a817f2ec4a2180db226501f607c8f8700c603cc7f28037011e03f487280ff225603140608ebb1d7a05cc0c39563030202fc89c903b00d6044429e8557226a0a4489d81e9019601f43d788cd259a0c440778bb108d244c4893913308420e6c125805b0065032e07c8f8701fa43940c391392ac603140b98181207601ac2ab811113c63d12059d13b024644e405980ff22560c2435480f91f0e018c0798fe5006e023c07e90e501be031427d81e911364c9446684b701963d149cd80f901fa032406281732ac6155c35a40cb9f0e43944f381732ac6060481d806b0a7a155c0659134824702cc89980ff22560c2407c8f8700c603cc7f28037011e03f487280df09264fcc3d7913b09f607a445441019b5e43fa059c0ff22560c2407c8f8700c603cc7f28037011e03f487280df016644d427c8101227212449f987af021222a2080c0b3226a13e407f912b061203e47c3806301e63f9401b808f01fa439406f80c50202048c44d88cd273601e40b9956300d640ea091c0fd02124392080c0fd21ca0404084c1e922750406059913509f203fc895830901f23e1c03180f31fca00dc04780fd21ca037c06280c11d763af444d939d115223343ca8827273601e40b99563017e089c81d85530ab2059487f82431c020e246bc40b381fe44ac18480f91f0e03cc7f28037011e03f487280df28ca02cc2ab913b2ac613ec0f4939a8167519424e80c90862489405940db89be44da059c0f91f0e03f48729139030e14f407f912b0612018c0798fe5011e037c062913b0bd613ec0f48cc31b4a073c2d180b3218502fe8728f872ac606043f7903a810f021c08440b18cc219b463786d5016102a61b183d90e6a1af42ff8e8f1db6240442188e3285e148c93640a7814e02a483040a7814e1aa48e392490d661ab460d881b2539029e924875f014e036c809814b23a202fca3f8c51238e048c94e8915073a527439c83e31fb502fe06d901302464a742fd91c7014e3144879890112060404421839d02720f3c0a891cd293a058c1b0930d27e206bc05f4139a38e029c62890f302020e7439c80db2026048c94e83df203a0abc01a91cd24b642a4127832d12f5048e05391c724923144084949c8203240441880db2026029c62891ab0201042639c83e30efa2404421948502da4cea06dc0a718a2471c39c92490ebe036c09191d1122a0e74a4e83e302121df44808843290a4ceca7882af035e554c94e4109a492471c35483e9253a1ab40844123a38e029c628812307c65272091c109014e31448e387392492048c6ca877d010e4a72091d005238d036e8e380a718a24924a3f83df0cd2474403a83e90d520fd205fc0a718a21cfc92485230dfa149c2948df90b764a7425f867b118a2324926883d10be21240538c5106c249242d183cd28fe52741ea91a12b42495c74887c50806096412992cf288102a605f80a7029619b48e840a7a38e49243af80db014e1e048e880a9073a00d48e69293017f199c80940a9a4921d7c06d80a70f0247448e380a90362531c05f40a98152404c94e85fb24921d7c06d80a70f02474434f8fed049e04e409180ab21f904e6054901324921d7c06d80a70f0247449a688f1116223ac46185fb0272306ca9c86bd21de09e482d867c827317ec3af8295048e0abc3e1867d097e1aa42da85130a161c2c29889da8247492405389450ebe036c3c091d1269a23ac461853721de306c32f80a6815349240538945042a4a740548657183502a6924875f01b6029c3c091d1238e1a743c486bd0245029e0538c1b20c2067c8e8872f0ea623c43d392a7238d029e01a91cd01b641840cf91d10cb6404ca47839d0d4e029c09c929d0eee471a053c65b249200d48e68293033e474406d9013291e1bec1ce824f0d4e0d3417f80a904620ab433180ab011a0acc93b9429014e070a09cc6a70271067e334901320c2036c924875f006a4734330819f28fe2454457949d073a397494e419f9836471c195949c81b7036c080c0352399036e06d839d0202306c3b5819f037600b433690130f6e47420ddc0db073a1dac0dd802d202506ee0cf81011836036c1ce815102c61ceca4e8363072e17e433781bb08c21124223866d23a21d4c8f5958512ea23ac129831300ce09fc42188e310163a4487b419f8202306c06d839d02a2058c39d949d06c61dac01690130bf2441412c8253033e122c33891d10ea61edc475884311c63a4429385292486019c034897483af22ec46c86e2833f06ec0808c1b01b60e740a8816320c249241c380a72539058e2a38b0a81b70de406d83fd05a20f42084c66720c1036e0808c1b28fe0f3406d839d293a471c0b191d125264d3480988eb02ae199c461810882c70404a3f83cd01b652741b1839d183619a42f3901282134184a95929c82030424a3f83cd01b6471c080839d252615c2084c109073a52743b8815107fa19848e8865f0cc641848428139253a4af48e34139a492135426086a9238e048ea6383f4821300d433091cd23a2523c080c65b2025036e1e591cc81ab2914580812d17dd))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec0118a370a02439468e80eb03d2430c0e685b104325174a2040a580a640ec01194e907fe3f9410d84e5017e1fda03ec53f0a9201f489c40618952066435a4053814a01848408111016644cc029913913aa3e1c249810b02824392052c0cb226a13fc0309081016644cc0299139014e179401187b5112a028c05c84810a7a27547c384930b0a02cc89980532272018484080cb226a12044ea8f87092600d409f81611979028e28880a680c302cc89980532272008c03081132186028c0528f87007a04043d792f101f651da052c061022e045401780cb226a3aec75e84ff094a23ba051c117022a00bc06591351d763af424580a280c302cc89980532272018424980a480c3051c03090c301920544052c0a51f0d054687280b32266014c89c80a70bca008c039810b03561ed43fe8f8d17463f92064d13b00c2430c029913900462cbc91087b502823e1c0cd80c88283029c011806b1d7a279c7f285f325ee54249744061847e44ec0f98053227215040a380b32266029c2f2802321ca02947c381ab007a042c03087af0f6a4bc43fe815312e20e5c1fe80752ad20722052c04d0149042e01e93f28197032c7f28141021642020a0c0a700a644e40599133091a150c0a081458a22341a0a0c053028e116c2b340cb80a644e40599133091a116c0538511028a014c89c80b32266123401189d51f0e279c3d792cd206644ea059c0532272008c059913509d23f9426f913701963e1c06080c681970504059913500a644e425880cb028b42042a185671a0d0506059913509d23f9402d80532272029c2f28023091612447c380cb13ca0aa41559081006a439487f912b03ca010416c82f9039e3ed486140b9806a1fb2059c0b9016504f62748fe4817310c424f8117022a3aec75e80a389fe23ba029cebb1d7a014c05c8141014644cc02d8431016621fc08a86a3071a376c303907c8147029ca8f8f8701723f9401b80e1004617c4872913b027a44dc27984250146430c0a88145110105460899137098a168c0e44145919a372a051c1cf014504f60538053028220742c580c8817301ac053951f1f0e008c75d8ebd25ee1a9c09e90ff007617c427180b921ca44ec89b82ef05d6039c0f484f3012a44ac8938303273504f6053806b25ee1a9c75d8ebd05e202e2029d135014e547c2f890e522760514899813d032642042a48052827b13a47f2805b014e44ec2f890e50046404409e84df2186520489b81cf0b62281a0a2c0a70be2439489d81e92a3e3e1c0738291028244d403485e50046123c01e807b0f5e1ed446692cd00221ff45d8908112e214f40c98213122e44c499483e1149505060538593019104e632d887e824744f4184912a821b279c07089f28217044401a92e882130c0406e41019f0e008c03f40618bd639dc9f940539f0e008c2748fe509be44dc02984f108520384030810108e2372c0f287af08be4bc443088cb02a6131c085810d0e7a17fc360864a82033e1c070803700461ee207dc5412275036e87f80231f0e1bd489582d90389032e0c887ce818f1244029c47f13cd008e01190e500a6036c7c387e72272061481d80c700d605cc0fc80fb0451031e288802321ca036c7c380530fce07e4065405380a63f9406d8f87004643940b9806b0be208ac0fc913b2102040424584a1095a44d414891330a92031a080c02321ca01ac0b985f1045608b406d8f8703f242040bb903b01f7067409f40ef806a000c0b740db804643940b9806b01b6037e25c85f10456135c18640db8976036c89c802321ca05cc03594c5011a40ec00d803502f20354840857f03f205ac793949a81b705cc06d903b0976531206dc02321ca44e40bc92152101014e01190e502e601ac06d8f8701be08ac2f891390fce061481d851100a5037e06d8f8700c613a4899802321ca05cc0f081f703f607e4861913b226242040488177207603ec89584e301d20c1c89b842509e621a473840db804643940b980ed097200d42889139027e485481d81792101014e02988ff033a48ca065c06b02e608aa011c023210205cc0ba903b01963e1c026806b02fa03bc89c402381b602640658f8702e601ac25d82a9298a03b415590ff20763f948958183011e038c0ec94890bc644e489887bb1e7e119489a913b052244f403481e90045036e0658f8702e601ac06d903b0306037c89c40f980d6037e06f801b01df12f404640df897a44ec81d806b096a44cc02390c3039a3aec75e804f01da43fc7f280e3014644dc155912b2912178c89887bb040205a40b5903d073644d414882bb00d22d14184913c81b7032c7c38173022200d40a040cb830240ec0b980c9806a04fa063c423036a11a2062d449218502fe89b8095062102ce02d80a5806a050a03ec199210101ae07980f91fca3e1c03e8dcb016644f407c80fd21ca03cc7f280ff2256037c06480c70f5e1ec446688610f2a01ac2458109296e40ec89d80a50dd2190c4868e230db2108489b867509e6131a052cf8700c600dc7a2829100b603bc89381010c52078c16880a480d71ec43ca807d016644f407c8f8701e63f9407f912b00d639646d782d105aa43fc5d7912680d744dc03580bf226901ae03591390f5e4b34a2180c18a7e44ea05fc0b3227a1ba4321826680d701ac89b80bf227501ae0798fe501fa4394059913d296e) (q (ReplayFast.packedGroup 6 0x16c4aa4842b2881004689d8001226e01ac18080990a7a00447c380a5009e44d427f8d9b090e00ac21d80dd00fa44e4006866103fa430c2dd85b1269e351203ec0111f0e44ec04c80a500d614f402791351b36007c046830109fe00ac06e819900fa430c08881ff1fca44c41838a75253244aa03ec0111f0e44ec04c80a500d614f402791351b36007c0468199210202d40009137005244cc21280532076008c0e6814f110639c2027d13b00a614fc05c854900fa013c89c40a5894a12e489a853f2271004604c913b0022128c89a853f096e44e2008c073013214f401480011d763af40088f4509fe121c3218647227a534caa18315061e44c41439126802300a403980990a7a0c04029903b226644ec102806b002244d427f8d9b0056037405d81a3006a0352008c02300a640ec02380b500f61ebc1808001226e13cc23180110c5a4204052912b017e1bb401040bfa27a1adc01f8d128177000489b81fd289a031204cc0b500a640ec0149133008e000489b80230132420405d8f87017e032406591351e8a058a065c30100d613fc2ab8d9b090e00ac6e791310c860c5489e40c99f0e44cc1028053004644e40d68493148902fe029903b005244cc0238001226e44ec2798023091601ec3d787b5259a22545d89135094244e42f58580817702648408175014b01ac1838303061244c4893913d0136119204cc0bb0602000489b802922661094029903b008e44ec27981e9012a008c08194191b321f7491580991f0e03ec7f280b3225600fc05240b3846a000489b82a521fe08e489382e702ba0b22052d13b000244dc035830706060c248989127227a02cc28085e50bd6148425c9138813348843da80ca807f1bd43748122805300fc06480291f0e0294861809903fa03d489c80bf0b46431207ac0e700c6000489b913b09e607a404a802300d617ac0b28109068502fe05f913500523e1c029903b000244dc03c87af10c23d9a05fc55728c902967c380532076000489b8c11227500a60648001226e44ec279805320761f3c0cc91390bd603d405280292185029602880bf09160264052913508621bdc90040a5a2761f3c0cc91390bd60324000913709e607a404a802300d601a415482ab21fe44ac07580a5198644c41848465227903d629e853f28ca44d205fc0c9017e44e407a90c3013200fc0fe80f9245a3e1a07cc001226e44ec27981e900a640ec011806b00c600e4073807b0f5e1ed4966886129b61ff4180821901ba140427f913d226a10a4a21846b0b8a1b0426540f5817e44e489d8001226e014c81d8023020a16c4a2494411f0e1fc43e792ff033242043e89419226a037e29e9464817f032489d81e9004617ac05f821901c604f205fc7f90f2a13a402980bf20750326029903b03b204f2006c053207608140119081034e040c076800d1fc9023e86290c28087018c24980e72522042a01fc4e902223f92000c001011e44ea000c4e31fca000487280532076076426f9133008e00fc0118043021a3e1a047c00121ca00fc08c81310fba1e54064404f81f24202000c04f007e00040d084fd0be212e426b90c08003037c29e809f011e00fc029903b004601ac7c380e101ea074c86181210a0610e42ab800122764204180810303e6395c27d957d227904867c3853d09be44cc0298023226a3d1412087af259a0a445d840f59f0e0384029903b09be44cc023802301ea04367a2810c81eb037c029903b09be44cc0238151007d037e26f803f00d6037c07a848b103a3d1207ac06b00a600fc26f903b01ea430c0e980df1f0e44cc023815281bf068406f40f5811e00fc029903b004603d48408103227607cc4f88301023244d4148854902f2395a08cc4bf103a05f40b640f58232537a01fc03f009f138c7f2403f809e439401f913a809f12fc027816b2275013e029903b004603d421c84a51052060c027853d2102048486184ef19d651da090cd890872140c912881d0242158a07ac0f509be44ca07ad135227212ec0c2908100a640ec07a913a830b44e4011806b032a023402894c3226503d6a23886f2065013e0fc81952272008c0358ebb1d7a388c02790ff006a196c330857b143a294c12a84e1142203d4902403f80a640ec01f91390046038c0f481d90bd6171a0c1c4390a06489440e8b79158105ae7c380e102d505f62718fe502f3038407281779f0e05d6155912a82db1284252816b82d644da062c053207607e40fe80c521c905ae89c8f8700a640ec01c802309c6137c7f29133092601ec08687af03a64bc48619447077642020b2c053207600e401184fd09fe44dc89a84910a7e058e23f807a82a7008c0864151a27604c44c087dc828319742cb413180a640ec011853d0aae375c84041178fa244ea08ac08f00a640ec011806b020607cc72b93dd06021f7400087950de64392088c0532076076401f80232102040c08887d702610446029903b0f7e1bca07dc05320765064a5787dc8087014c81d84df09c603248998fe50f7e1f043ca808f01c64bfc3fe8043218603ec79f91ad210214f4a0c404380a640ec01181051f1a16f40214101a832420207dd13500d2014c81d802300d644ec14881e901724e749ee8301210207f470b40cb80a601e481d40c980a640ec27180bf8de63f9205cc53d0a9201f48b59080816701ac04d913b00a6) (ReplayFast.packedGroup 6 0x2fe7938a450cc2297452a804b14620cac51d40bb8cd2343205cc66d1a2502de958934c816b0f8c96240b18eba02c201cc72f007102ce0f59474815f08dc14040a58e6a0fc204cc48b135902561ec818e811f023468686691a2e3454047802d04d23f4432d8667269a23c43d38d131226085404a408fa69a23c43d386671a26023c0ab865b012b088c371408f8cb6199c689826511e21e9c047809519a6478c5c540959a26025400892a7199d025668986a90d66088ca1e8329199d023e64b8c7f16da0cd4954865b192502366868c4b0cce19a432d8d13189247ec622407f8e7a1acc1ef931c80fb1d4c47588f1103e1e9c037d1dd00de4b6a03dcfd917fd01b60368255066a0b8403d81df070501ee418885903ba1b1a036c25510420f9c926885d0d960e0a023c2550bf60d8c158935720e2188c41a882f008e0f9c45b922305be0b6c33e867f1b7e03940e9831509ea07b499a406b85260002030c34d079a014e68580a680a3305c372404f879a01b2025c6b303ae0b32021c14b007f002c05340398e6a1cec6c24031832626ca015c515014d00a6307891a804f04b45e240258d5a4ab2011c031003e09da00cc1b3267500461ec83f4801b1cbc1364001801a0044000849f22650006006848b00a640ec0128f870072008c1b98053207600947c38001226e1094006803909164402006c0251f0e004400690e5000244dc04a80532076008c03580192266009c29e913b09e600a424991390aae13fc2f890810a42040c0f9803f0dea395c074912a805344ec0138053207600947c380390022008c01494d7026100a6013802300a6006481d9133148a00940d4815b299e000489b913b09e610947c380390896218c43084c51ce2168c41f90c2804f00a4013913a805300440148487003244cc0128f87001a43940358493227217c40a08520804f014c81d80251f0e00e4011807f000244dc27980110052120401780192266109400690e50f5e21842628e710b46009a014c4ff0021006600880df0031009e6c490c2803301ac00884e91fca519427f8001226e41cc89e84f500a640ec01390810ab644ec2da805d005214842f2808f020a074c00c4029804a036a013c01109d23f9427f8001226e41cc89e84f5227600947c380e100a640ec01c802303e604549ee90c30fba074c4c040258022003487284a5004a17c40d084d704e9009600884a5004a48040288138804b004425284ff001a439400080532076008c012908103f2065435a80ed04b63f9450290c503a6430a012d13922660aa487f80532076040c0328001226e10940238095004e1e4c3ee8024804f000489b842500a640ec0238029089e040c01182530266009c3e9402980a640ec4318027a5e20096a23913a802300940089135001a43940009137004600a42f285f1227244ec013802b032a3e1c24884cd288500ae00690e503f2000489b8053207601ac114816f02d24f9412d811b218637ec2d881be804f003487280290be2004475d8ebd0056009c00690e5005201ac00881f9005608a402994e70be2034481d90c9274a1d2c48f865129360f4c1f6851f07ea47b4209402b801a439401485f1227200940089135032a05847c38491028900a6012800d21ca00440fc8001226e44d421480532076008c035921504563e1c0cb80392272031c2488fe5016e13a443291e72265009689a8025018244e2013c1bd00a644e400690e503f2000481d802300d608a40b7916b24d2539c86185bb293628149b581b30aed009629e800d21ca00440fc805300d63af4a6f8197004e047408d80ef015d00460009137226a00443ee922b1ece168c89d85b12186003487281f72535004689a908100a640ec0818023022d003689d81e9000244dc029903b004600a4899804700220034012848b097212847c3913501ce01ec4668232804b0034008913b03d2000489b80532076008c03e80a500563f9407186f3004a1efc3dd87950b8a4bfca6d808d2832018c89a90811f0e13fc09881fd00c100ae03e800d002200a489d81e9000244dc029903b009644d40158233009e4bfc0218f44809701f40068011000244dc0149133084a014c81d8047227613cc0f48095004601ac27f80990a7a155c09890810fba48840328103245613243cd80c301ce44ac7c380b300960d2c2ef404f8022014c81d80292266011c89d81e9000244dc011802b04664c94466804e814b01f40068001226e00a48998425227613cc05291351f020232027c07b2886013c7c340a5800244dc279809902623e043ee40999b3610ec0179118811b00440009137227613cc0f4809500d200ac9ce407d800244dc0149133084a44ec029903b218616c4a2087f5039639c2021c9ef01720402015c0e701d605da006c011000244dc0149133227613cc0f4809500a640ec89c80431f0e00ac861807d0b460234862800c811b000489b8095005244cc89d84f303d200440218f87084a008c24584a510d644d203ec001226e02540149133227613cc0f480112272010c7c385eb004601f4449808d091602942c0408da272014c81d8001226e44ec01491330056430c04a84f303d200440218f87084a0034046889f0c9d02360fe80011d763af429e853f1c9a44d427f8d9b090e10ec20a85b51a0901f60009137005244cc89d84f3084a0ad2015c105039a))) (q (ReplayFast.packedGroup 6 0x4d40b48cda826b2fa40b58ce30df609646408163026a3374149816b19c603dc475883115e204ac42188ad26c207543318c87199a00041bd82bc82d704d43308cdc813704d466e866102d2336c5be8ce3291e026a0b4c333026b33940b1802b19c2059467181350ce2333209ac02b19c2058c053813519c605961de80f6826b00ac6708ab92142058c245803517d218b43c1941b1c92162466a84610ba2335c207813f026a412a0b1c16319ba00ac6708ce50f7a4de20b1c66119c6196c0a58cda82c311844ba415d843a0f5c3c7865b249d054e6a086ad1a8503de3ab934d01ee18443a987310e5e198c6bf40f78ea61cbc9a68d65269a03dc3ab856b269a1d3c6a98153258503de4fe8757269a15bc90680f682b71d4c397934d1ac9054e0b091ef10a105465b68035192a343464b929317a9053e5f983e317a9053608a82e2828b1c243938ea2828319346ed40918122366209ec091058d04ee0489242827302445944133812249e2098c0911849048e0488310824302449cd411d8122260a08dc0911eed04660488e56822f02443cd40158122005208ac0910f25044e048939c82230244994410d81221e72085c0910f2d042604887e08203024419e40fb81221e4207cc0910a5503d604888e081df032c78940218daa008428084df186d03862c480a681bf4c6405340db806a2fda066c03507ad032e2368e288193190c3394079a96e01e204ec7011121024e39c8f8e808f02440234007879a001c0bf4091812602449a689ce812723ac01a884312fa3a444b24091939e02744c5897d0192024404983c7109224249c789bd0cc2271a064c9c10cda271a04ec0a7138e003c2c8819d0b2a259448e8943025a25f46fb8e90813700d45f4408d827e0a5c02640598b4215ec78940538136027406680cf1f6d01367148e2b0ee5012e73385f4804f28940138aca801f19b401a800f24d2014c065804d001e49a40298bd101be1e1475f8bc70ce2012c5e14053801e014c0778a1c80a7003c06f80c922da1e1475f92690ce20164604805317e5016693487851d7e45b406480df009a19c402c8053001e2fba02cc0df001e1e1475f937907c62f62029c17302920162026c03501de014c00780df019245b43c28ebf24d22f3c50e8149009a0166230857504c642aca29905c80a7003c3c28ebf006a301a007c0ef001d01363388d12801f003c33687850ce2037c75f9269009a31649be8d1314b215d4070404d86f20324833400f81be0324026844500a6003c0a68f56801f1e1475f86691a5e1e1475f804d001e023433886691a1a45b499b805901be239438985d108c20bcca358a6e811b023406f8059214224044188053001e1e1475f866914c63bbc590408d81be01343c2916d1d7e19c433493371a1a11848d240538ce20164026844501be229c3c28ebf22da013499b800f01be49a4046866914520c9c62f400f81b60aac02987851d7e013433886691c96036c15580f524d2003c1bc840b110e069a07ad00f014d036e3c28ebf24d2013433486711c9605c41bc888680b319c405380f90f0a3afc8b6804d266e03d41bc80c911ca1c4c93480db209e016ca29813b0226468c02c909921a6052426f85b7235e46a42d88d7681f3036c3c28ebf26f903d633487851d7e49a4632804d088a037c63985f90c3e22cc43d8671189603d4638856d23b503d606f926918e617e402684450f0a187c455888d11ca1cac75f8c650ce2312c230863b04f222cc43d80f501be1e1475f926918ca118403980db092e15d451540f5a4d231cc07a824f04aa0ab41a68b6881eb49a406f8c730bf203241c08c2e809b49a40268c5d0cd201343c28ebf24d23134934804d0ce2314c62080df0d6601343c288e50e5649a49bc832107a627ac5b0404d8ce245b43c28ebf009a03d433483611a1a1e1406f88e50e1e179c48a8b8481eb429c31c404d8f0a1b8406f837901920aac15182a9000209f407c80f5009903e6064916d0f0a3afc93494e101f22794824904f209612346838543202a065473340f9868e241c65a40f586c203241bf80df0d6620d443c8d1701be1e1415180010c6a1acc0398ebf09324df4077c0db014d01361fe905322ee44544f2804d1c6643d49798fb52002435c0e78b9e81bf19a406f878511ca1c3c389916d1626355465085bf1a7e37b46af8385122a2e5206fc03522da2ff2064c0c91352029a064c0c90f0a239438a81251bf645b4a9e40c98cda1e1475f80df019234e4070cd3526f20f8c64c40df8f0a239438a81251bf619b4338866901be2fbc3c288e50e2a37ec6028c0100962fea06fc0a7024a1e1447286690ce219b438a8dfb0e5645b440880db082603547e383212999036e3c28ed88193036c3c288e50e263afc9348acb025a03245128e4d014e089498281d503be076c2dd84e31f91036e934878511ca1c540928dfb1789032e3348bcc819349a43c288e50e2a04946fd8027144a3c9405340c7806a3002052c74f014a15f405280a70c224d3447887a70a2a4b2c2a740a5818e1cc405380a50ea623c43d386630a2a08bc6b740a5818e029c05286631abe47ec28a8d66814b4d3447491e911e21e9c45880a7014a145496586631ac1031e0538d391a6602dc28a8d34818b3b5c5ff40c3806a2ff2060c78f11ae478a05fca110d4e02fc058c0b12295) (q (ReplayFast.packedGroup 6 0x1c9c6b9400980123c246ec8063003e3ba407487270e52000418284af00ba004c02492391e16137c067849100463c3c01b8f1305a213c40aa81c50d623a04103820b11ed00266ec803d009a3c6c00f8ee900aa1c9c392829d0002004c27f84a3009219cc2498f13001220742cb859d1e1e17c40b984f51e2e3a040f48130801318b46ec801f1dd203a478d870d0a7a155c78b83531c8613ec0f980090262416478280b304223b5202ac04d003e1dbc3b3841f01fa376414e8001002613fc25180490a42124c1444013803e3ba40748f1b0e4e1c2438287251b663c2c2458012809b007c0178ee91bb23c2c01e848f009250e425b87af1e264b348198f16805f1c9c39284a30191007e05d80a30092027c249804d00aa02b4394834d018213fc7418d9b005e007c0a1835112e601cc393872500b209141f9808e815b02b4026409f809a028c02a876d071a5284784404d9e16028c024848f00e6027c06086f52646371c02681c5019f3c242748e0680b3028c02a8725282d01360b980590099027e15382d1013e033c056c0550146366c00f80ff0eda02b41c640cf855603fc06080a300920154393876f0ece1c9437a9323063a371cac38501053e088420c85f50412373c2ce81a307423efc9448e0f1b7a123c706409f819e0b4406a809f014601543b6838d1e15035604f845b017601cc18b80c101460154393876f0ece1c943b680ff0dea0d749918dc70a020a7c1108f790bea1064276859d1b9e439c7368fbe819f3a7416b8ed48183028c393876d0101023678b85491c8501366ec8e810ede1d9c3b687290302013202cc7050e1a07ec0fc83b701190156382870d00aa033c02c83b481770aac6ec405980b201541f680d502ce033c06080ba81ab033c02a87050e1a0ee2067c055052602ea059c0b31c8501561508059069202ec06a80cf01b2015206ac059059602ec33180d500b2023413d830c811b1c9c3b787670e4a1db4394808c81c311b470f40d586b2016605d865f01aa1c9c392805901fe1f6404740df8fda3efa02cc0df01760354070820103fe07ec1538663055603e4392872900b2390c74e8dd91d0239842f2817b0076039c7b08a5b143a25fc0e6901a81f3518c18640e1868a0fe206fc0d50e4e1c9404740d581aa059c05d870d06a50356382870d01aa0c6c18c83b481ab02ec14980c18cc61c9c3b6808100ab1c243828dc700a902ee39287270dea02e60518672809b04fc02640b39bb205ec74040b18a7a27542ab80ee8127162c053408f851e3c1203dc73707c64952024c0f90092343a001c0350005012668b808f00f601240a8803516a619b468980b1049a4de2047c1510cda023c64783e306c201ec39a8d130d66034c0498901120620c442188c3107a46849b08dbf0f8a0e941d3804503aa041411c827d03d6244c2d180b329e61fc42ff8f55021610bcaab408f831e01ec5c2804902a21c94053808f183a2b2462181870ebe3eac618408f92260544a0d86b30dc20de4316813f01aa414c1ca86d480f702e44a88d1300f6054404785e704aa0d7c1b18c1d0e8a056205cc03517dd01ee03d80bb1a1a17e401a873502a2254468986b31dfa25845f3814f17aa0384747863306d2024c683890104ae0944471810f0a4e22b409d8f5680f7054403f80b880931a9c05d8d0d0092030401a8be717aa2d4c5f983d901be344c19a840110b21a64461807a818303040c140df8ee21d8c3c081508183054405c86a701be2e2c02480c119a5037e353804901be2dec34c8cd125ca0d8c63f40df8ec605443b880df0f02344a06fc6a701be2e120c3d38f0316242206fc28b00da1ab434c8b0680931a9c0248151033a1dc406f88af17fd037e3b880df02a2198402486a31a1a22bc6238b891dfa347a0c1c6a31a1903e633081508093063c02480df033a02ec6868bf318960d8497286a7171502ee33481508093054405d80df009206740a88661188a2fc439c836125ca234c1a08b86809317ec35686e10cea037c0ce87710ed2054431687350daa060c1e98c6f1e9a4a3c20b8285115a230c19682ab05423e247aa92ef0dca3e8400080490472236446a8063073222ec3f591e913a603e43bd854511a1060e39a88d281bf1a9c0a88745033a1d8c070818312ae037c0014183830e054433080e11a3619a46868183031e28cc0ce87710ed206447a6825517fe2f5494788c31e6906460a886691a1a19840ce81831a3e324c72e8bf081c30384007418f817205420c3c151017606740c18bf31a4e325c72e8b8a830705443b888ae82a334540a880a70306343468b814b01ee23c43d38d112596145468941839a2a054468b8d110cce4d3447887a72596344a0a8c0a71a2a32f40058d15005632f401a8d1302a2060c5848ab115de2b740b290df00220d5c5824183806a2fbc68b813501ee0dc464741519a2a060c65e80f711ea343401a8151030e25045a98b8b03162dea0c3c9631531060e3338182830b10b40b141838c12196c0d2891282ff196c96e417d84a60df2080c1f30a9204020bcc26f056d05de01a810d843a0f5ca47924e817b180c30080bd021905d6288808082e316fc589416f8c6a00020b6c14b249d05ae1538346825305cc6bc812882d307542d94163a1e63cec27d83df06c2217c41b87ab0802100c8d0923d01d607a408d4135806a) (ReplayFast.packedGroup 6 0x16543c18339008210b48798f3b0d7217d410285e9080620cc42d811b107a07cc7014041806227f41ef80a7005e165406d890112062424418883d10be495c7018403024a051c10281a6807b19b40119258805f00bc6444023819a008c01880f713fa2c341b88cae806f437c65740238046499401b866713fa4c147e983df2aea196c69f402f808200f401789fd009234f433386591a8647ec69f4041806a0f5c586803d029627f407b88f50062062c64d403d9a8a00bc3388048805f00d41eb802f24b22c34a85857f2816326a017c0a71e4e00bc01e8b1d0aea122c33090a7012e2c9201ec173006a04fc06d812d005e029c01e8d2b0aea413a01ec7831d7d00be0178031041a2c32018c02324c900be0118173006a04fc06d80310f9640aa011c0a7005e0134011803d24b203dc47887a7259627f2017c02f008200f40bb9258809b008c0058d40808301040158d4280830024053878b004600f492c80f711e21e9c4fe8035009e1a9c9658fab17fe2c9c6598f23038d00f605380cd0046506c33689fd149e198400586d5006a04fc018815320a500c60968b0c804700c4011925880531aa4014403b800e029a018c03713fa1cb401886e1260a39a44228903195e521405a82af0d5250f40a94031804649640188037829634f2018c6671a8500be3338fd28047008c00780a70b124c4a011c00f014e16544fe80cd161a313c52783611dde20bc41c807b1935007e1cb814b19b6007c1cb814b1ab9007e1cb807502961ccc00f80350ea623a447a91e902c62aec2df838b1819007e053803507be55d43998dc10a2a0e5c0a58b3d1802076c80d40138e5a0fd486e93910f4a1aec02282d3174d0026004802f13aa002400f808b002615ac01187050e4a1c2c255866305463c6c7858565006100be004801f0116004c0118725005e14f4255866305463c6c785803182de1812017c0cb0025007e02480130046002400f8f1b1dd20c240188f0b091a00bc15486e11d3a393c06740318012007c0118f1b0062004c39387050e1a1dbc392876d09fe0a8c01b90a7103a02248428f0f0afa342c33c8ed500760654a7e8353011d00ee009856b0ece17d201bc009002615ac382870b0162158a018c0130ad6002439293490a7a531407740138046002401b803b09760aa4789819900260a8c78d80010aae00c431a8f0a807700dc00487270e4a00ec33982a3055218b401881991e2500ee00484bd1e2500be01180090e0a1c940174037801212ec3938725006e00ac33940378c5a002415484bb0046007c1518031010a3c4c74e8f1b1c863c5c7748001243613ec0f981331d0100c6004801f01da3a7477480010e82381a017c2a30289008e05385110012145400f8ee90e4e1c9402482a9005e19cc74e8f0b054618b400087412976381c067881301da138c211848d10e63c3c78984f103320234238400980560022009c7252ad63c4a004c0a70a22008c004801f0e4e1d9c3928049006219cc31680131baa37ac6e480371bc212346f184ff0c8619246f98dcd2976029c3a0880b1b7a48ac07984e31bce39bc6e889970be900de6e48deb003e375402487270ede1c943b684e901020bfc6de80a705b236bc284851701321efca55927d01ba52ec1928dcc802700240188049007613fc01b8eb109263a94a7180130a7a016c07040378e4e1c940048031003e19cc316803b0c92190c27f8023007a00dca718013294214f402d846d00aa389201bc049004600c43938725001219cc316803b0c86192401e84930e121db402c8ec1009a52ec27192d70d161ebc01b403d89fe018c00f8efb1ea23b2c0748309015e1d04405927d1c2a48ac07984e329423d1c7988e6f09ea3b8408881e112ed00ee024805d00e63c4a018c7270e4a19cc01e8f17004637640188009003e33cc1568e9d1d023ba450c8f1b1d8a0c9401d80e703d20c2402f86d70166048201ec009003e1c9c39288b90ce500c639285f1015a065c2d040239bb200f425b8031007a008c004801f0082027c05681a3143201e2056c72501fa17c4290859709fe0faa04fc725013e17c4909409f803e286400f804900f205cc45c809f017202b479640b9803e02e47768e7d1e0238fc27c831501e902e603192d30f5e02b478f8e871e6e13e409140ad8e4e1ca406f40798e4a0fac2ce4041807a1c9403c859d0aae0124020809f891e3c2a020c0230012007c15688b91e123b140204079809200c401d803d0046002400f870d02e646cc0cb8a1911720104785848f1e3e3bc479b8e8703ce04e2020c76f0ece007c20b87250e121db438584df0d1616d41014031807a008c004801f0e523a6475084b7060e01240208ea9091e3a9426f84e91d5a37f4278809f1c6e00c470f807902e6065c44281e71ce901e639285a10be201e473a409f803e3a6418387270e5207c45e488852106387a020c01f143100f60118663007a0024024805d1e260124004801f00e637546ee8de3060e01a42468de109be13a46f38dbd09e2010407282d90d6207d46f740738092007c3b787250eda124c2488f2d1dea13a417f8e0f05b207140b9809880bb372475484911d61016600f8dd509263bc201ec03d0045015671087411f65013676087411c1900f600f8009143100de392849325a63cdc2bf815f1ad1008e39387250171002614e80088027)))) (q (q (ReplayFast.packedGroup 6 0x20c400e825f026a00241b2817c80130074353814b01ee23ac47491e9007e00f4a4c80530146186c3a78031088a3dcc0558537001219ca01ec843004632bc4fe83630e5a4fc486f8f69012a16bc1e04031829603dc47491e911d6210c456801d0d4e00c465789fd012a187a018c03f029603dc4758d8104b219d4051804911e221e400e82d10b46526426a803d0062125424d8071038a0162018c0490ad615cc2b08d390b0e2694018403d807e052c07b88f10f4e23ac418812b007a2c5a02cd19909d23fea01bc18b127d006e00e802b0086029c051803f06f2052c07b88eb10861d3c00d8059055e016c26a8023026a00dc031405b8e9e052c051802b007e0de407b88f10f4e23ac418861b0ce6534c35486e30d7e4d84652405985ea138c87d8de880370074353875d06f203dc47a885f0e9e006c3b5836f0b3a01642fa401b803a0d14353850900360bf42718fb6803700741a2832d04be1a9c02980f711ea217c4758843055e016c01184d5003637d46f685b91d26481c39091b280b70de409a8063080e437c517820d15bd0166102832d00be101c09a403f806a052c07b803f17fe23c43d3802b18024b2c602403f805600d4600814b01ee23c43d383d7007b37b438e9413223d006e00d803d13890076053851500ea2e6403a801d00b22edc01f8b7480b301d40a580f711e21e9c37186ad173900fe01f814b01ee23ac418935704b201d49b0801d108622b447483970e5a016404c807900b5026639680f711d6230c47485fb0d5a4abca1293330b4a148c25f807b8b6a008a03cc2930002035c6438dbf020a047200ec043003900fe00e814b006a01d45ac8079007e2ffa03cc14b256203da03ac01d029603dc47588c3108622b4053878f00ea01e401a800b17fe03147c486ad0d5e1aac12b825112d63064149800117ca40b474f82b1101610949158115098a0db40db83c880f3052c07b809911d501d60a580f711d61e3c063814b0de203da02cc5fd1b22509200ec0a7006a0f440a580f711d247a447588ad0c3602b402c825500ea1d7c03d807909aa02bc222861f0bee007203cc03507a2052c07b88eb11d247a402c80ad04aa01d43af807b00f22dbc5ce8371026901e654b8aa9152a2a9455386ad002101d6421802316e216fc1b18a9715520cc49f84059806a0f440a580f711d622b430d80591f12187c5ff85f70eba01e4058810d09aa0076a7781a50b861d2400e82490cc601d202cc0ad006a0f440a580f711d6230c30d84450c3a02c45ff83d70ebe01ec02c40b1821a02be6dd833e815b00d40a580f711d247a44758843106222b476b86210c4a17dc37f844506fa2ffc34c833f004616fc5568aaf012a2b0a052c30901f5027e01a8c0481331e3c063409786160212049c5a70045023e3538072811b03dc003408b9f8e009ca9e8efd2999002600482ec8113002407840858012320a03dc0091c1101e6004952680eb00241d6407380123eaa02fc009082101760dc8ade808f011c19d405b975a2ed40b28bb68053001c1278035009200a42bf9367166a2892014c007049e00a43ab88eb10624d5c8b18c1e8083458c62c4029809e00d402a8c010d462f14602875711d247a45eb83a901a62ffc0148bfc806709a4003c04f006a015402d8041000e00cc3ab88eb11d247a402e8023260a16fc4fe8caf02ba034c589405d8c120172019c04f00b6182402a805d0092029c2b9857f006a01044fe934d11d223d48f4930507ae061409a8c8904f64c4a003c04f006a015402d80410c12537422986a3056e50d40198023014e001c3e4805f180a2c6c62e838f1951017e9a6957511d223d48f4805e80c7301458d912d1951017e01180a7260a16fc1eb89fd000e058c5784033801206947bd911f0586190401985370a72047c6fc404180aa013c02d8041162d017632d81a48083196c30481a50081016e02780550cb602840ad88e923d2016c2b580a7014a565c982805d13f9016e024803500aa013c32d805b02b623c43d3822e80bb02d4657405b82b623c445880a118ee1b546008d671ac22c5c6b78c5915ea17fc4c8953914b218dc69a827908b6024c4974059980230145aa8bd70562440a02ac667009f052c00cc019004b007c62940198092067400c814b224a009447588311f8e0b12012d26720f500660a58019014e09ec1ed401980aa00640a58d5d1c82327a00cc04f00aa1ccc0b6814b003200ac8b187551aba23c447487a710723564053827b1a5e17642eb92a7004a39ec37183090d521de46fa92c1175208dc19b810880ab052c6294019814e052c6ae800900aa0f34027814b00b21a9c078802300b64d3447588430032327a02dc009009e015402c83cd0d4e03c40118fab1e72052c61381b31cc501660a58ad116760d849a688eb11d247a400488430e5a0f3435380f115ca008c775926307c6521433b93d480ab00249bf404f833a052c5fd40418b7e008a01ec1c10db500c69a688f510be23a48f488eb108650bc86f86531ed24e0c00881ef061e03ac27d907880270f6400990de805f19ac0244029a69a23ac4218eeb00525212011c02324b227f4018802f014e506c01e804118d62b3406d866118d2061c6114041807a01046a1404d87be20c444e4041806227f41ef8041080221743d386e68083036c4fe80310e720f7c1b080a7005e) (q (ReplayFast.packedGroup 6 0x12200bc48d009100562ba80488027118402440119e22005a006c4ff1b2500260328090800f029c01480190ebe0044047802b002604d400b83d9000e4de401840078052001c0048019002e021c01784d50b6a1c841d591b2800f003400b80190056004c35680a700521d7c008808f0036001c09a83d9002a062c464890926661df425f873704b60072008c0a700221454009401180220024019800d000e006c00c8029014e005400b8087005e002c0368134802300cc0068007003600642fd86ad0022011c00b401b806a006a006c6670026196c05380290dc200c401d866b00460fec00485ff005a003401c863711762364a7d400d8bfe096c2b784bf001a480c7aa402d806217fc014802d04b612fc85640238d520fa4011403b8dc200a401a813f004a00f431381a5007500f6174803b80461b548294037a39646dc88d914110e246f2003c0071ab500ce0038b9a8063001c6b1402f800e316a016c00705b900a60039258804b001ca4d4023800e237200fc0070b0500760038d368037001c6014019800e35c200bc007194d00560038b188027001c6b64011800e270a004cd69000f001c00980090d4a19ac13480330022055c01f8db880230024003866b009200542bf8269011a23d442f88f30f5223c445888eb106200cc1cb86670cb600c409a801700460044781837f0dfe0d9c6528ca915be3284923820d2a2643444e9818907c2174c0804011802a0024333865b002600c401a86510826004200bc135000e00240168667002a09a47e8865b002600c401a82150142005c3288011825a004456f4017800e0024333865b04d200b47e8821501421b5401a8013027e414a00ac007001209a40168fd10ec2196c352801300620054644821514ba295452b8135015228ba004c017001200d400f8c53006e03da00bc0a7000e0f34004924f0d4e0222009c007002600ec00e8007002609a404688f1116223ac421802d0ed63f4433380330cb6012401a874f0f1a00646b280170c1221dc10a8023051a0abc03140179ade35ac00b89fd0ade34e200cc135000e004c016876b04d2199c32d86a50e5a00641fa87a50d5202841968df110ee139417f4019826a0f6400e8007002609a404688f1116200b47e880330cb6012465782611942085464c89911945004e00e80091aba26d400c802519b6004c3708c3b0e5a001c16883f5207237043d284fb03d2006a012c061000d00760038061001219ac3378025002700246ac8cdb1aba30ec07b88e923d200246ae872d006236540098c9e800f029c0218667003a2e746b78ca9000e03dc47588f111861e9c32d8d652a5635ac00591e30135001e00e80310086001c0938c5c803b010c3968031003a04d4014800b000e093c660803c8053010c32d801d026a010c33380a107ea0f4c01780070cd605ac1128028805f010c33380a122420fd41e986d5003a04d4017804107664e8c1dd90d70b6e024a020c00912160a8414e915d068e500c8bb862b222a08e402b86c9200100be33580490c163a3431382a302823d2200ec0430cce0074021865b0142004465286f1269900763ae8043286a199c00e8041049e00bca6e839f0d2e18240bc8053010a196c028804924ce23a444788f10f4e0694011804f02e21acc2a592db1719013e6b0854b1a69010693388f10f4e23ac40f80311dca3294021806f16dd00be02180310e5a001c1279163008201f45b0401d8086199c027801d005d01463358042803b010c34b860902f250d43ae872d0afe15cc00e80f711e21e9c028824f0cb653741cf8053010a2e3469882991a69014e021865b01ee23c43d3803127120abc86f8ca116de0a64652405181ee23ac41880430d2e18240bc94350eba00c49ab837d06be014404b8a2e80a3010c5c6807d1a6900760218c59000e00745b0404f80620e5c09380078cd6001a021c0090086009407b8043006a00da021c0091aba2e4c0188c9f014e010c07b800b21ba23ac6ab8843292e07545884043814e14440274031806a00240188bfa807f3f147cd4031806a196c33380310c1206941eb4031806a00c43338c010cd609a404688f10f4e00b43b5865b0d4a2ffc028832d05ee0abc6098bfc806300d401f8bff006203dc47887a7013e199c9658c00807f00d430483d7014e0fa4a7786670a1205fa018c0310c1200d41eb83e90cd653bc1918e89000d00c604f803517fe00c405b8c00806719ac019403da3424d5c60f40378012357409a8bfb16220dc464f40318cca015200ec24f00f9006e07580a4802b01cc0534009802a00240a580f711e21e9c0538ca92596145465240158012052c07b88eb0bf6007401f86fb115a028c024825304b20dec00d875f0b46210c41888f511d20e5c1b180a70bca023c09a8271006e00f40188015022e05341308c9110aa50941b8888902c2359201ed36102560414a178b1a806f00dc4e54031872e05340354009807e052c37d825304b203dc47588ad014601241bd801b0ebe00241bc88f5108620c41cb801d05a200c49b080a726e2023c2b78d33008600f4149800100ce0a0c06b880b190e041408a40438e62002401f89bf1ad604f409a403d9aca2d040c58cf880630024651401b829603dc011800911e21e9c2df8b1513fa42c49658b130cbe2c5a004c03f020e006c0b9802b008600fc0a580f711d6) (ReplayFast.packedGroup 5 0x3dc401e80228007028c007802b0106000c0028037008e470400b91b8808f00d409f8413208d004e0098b128007000c3e44007a632001a021c0d1000d0106abb8006807f000c4c9403d8006288201dc003243100e62c880068067165400340318f06001a017c0030269009e00183f28037004c58b40159622004e053800d800e003401780110ce2001c29e86611aca004c00190a707e6083a008c003000e00bc09a800d006a19a433686710cc2006c0088c5918aa061c60f40118006001c017800d006a0054334866d0ce21654330801b0f0604d428d8003000e00443368669026a00bc00680350ce2198400d81db03aa4e3465240118006001c017800d006a0054334866d0ce21654330801b026a1e0c013804d24ae00440ed8168804f0f7c009842d0d6601fc43e89011206496c03388311176495c09589d3025e17e405e401b800604d45e28c0117fa2fec009842d0bf24c3a00ac0070ce2001c3368003006a00bc39b8135001a009c0198bc5143a0f7c0a4820d002a00c47a788a10bae176442d88570fd220f48f4818d074e0e8c879801b06d60c4c0844033801a00d401380330006001c09a8669007100ce001800d005e04d4106812d0006001c01a813f0a7a40ac7338e5f202a41442a4904b0cc2121a013c003026a009c600400d800e000c01a802f026a029ca0d800d180a287439b820d0006001c01a8c05026a198433680c318021acc98d8bd6801b000c0038035014e506c09f8783005e14f409a80250cc219b43388e49006604dc35f800d209500ce00380a7006600e6529806d017d00ce106812d0be240aa017c003000e029c0168d39026a00ac69a803517ea198464c81871a6100b67938006804f29649438c58804b19a40034003814e001c017800280473e548c9801d0032463c99b918c801f1984003400b9f3a466c01191a2800719a400785890ce2198401a800b0f160ff409f8003209217c485390511c6640ac82584f703d201a40118f6b25e60aac15482a31f66411481b82c10001000e3388e4b001600d409f8e2b001e16241fe85e50be21f3c27484e720a240ac7b58fb302ea038c0f48905000604a43fd400b806a00b411280250cda00d40168225004a002c013865100660f8c02e4033806a00b411280250cc254f435f865108264cba016c035000e19840078589005e54f4328800b004e017401683e3143a00aca8280d3120620f4abc8bf4805b001c017800b0f1638cc01a86610cd2022a005c035005e247c00785890cc219b40058003082600b2018c09d1da100be2ca800e805b1b5478e402988ba0122011c48f009100762488048803701dc02440198926))) (q (q (ReplayFast.packedGroup 3 0x45dc84e90010206039408c4009802e41248869093233a040c11b80450a8207cc00480291a61006601280a3000a00742f28173212a46942a080190336412ca2387e5112e007a00cc025006a06a47cc801901be465a00ec21f005a00ec0208e4b00163e6400c91968017005c00e8f96800b087c01680a3004a46bc8d18023000a00ec0208e4b0015001603480a3001e42640f985491a6200a400240238146009401a89e501be002a002d09902e606a482782a90546040c9ee911100021f7411b80450229000e001802d014d000e051802b2182010c01380fd0062012c0078487006a00fc36e813f000a0a8c1548002800b) (ReplayFast.packedGroup 2 0xc42fa4001814e142400180a3004a003c0158035218200b42438005003a006400081a901be002a000c019004a028c002801d000e1c44389821f005a00ac0b9800f0552066c15582a30002002472584e709be13a4040802100f62714a34830103a2005c7ff917521661d0488940178a7e13dc698863520a6)) (q (ReplayFast.packedGroup 1 0x1400880150026006c1ee893f140a2c2c2fc8002800b029c0068b1a8007274cab388bf117617642e885d710be236492395811116044a000c001014e) (ReplayFast.packedGroup 0 0x2b014e00bc012800f005a000401980390bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41483 : (runProg 6 (evenMask 217) (s41483,get4 s41483 0) p41483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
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
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s41483 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R (R Z7000 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4738 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5379 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6052,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z166 u20 20),Z3665,(R (R Z7217 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),Z4894,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1813,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1813,Z1813⟩,⟨Z2746,(R (R Z6310 u28 28) u92 92),Z2746,Z2746⟩⟩,⟨⟨Z387,Z3882,Z7495,Z387⟩,⟨Z1129,(R (R (R Z4992 u42 42) u78 78) u106 106),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5649 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2947 57),Z6530,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,(R Z4392 u93 93),Z7705,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5244,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2264 u42 42),Z5814,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3301 126),Z6794,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z7060,(R u65 Z25 65)⟩,⟨Z794,(R Z4799 u93 93),Z794,Z794⟩,⟨Z1659,(R Z5422 u93 93),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6118,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3753,Z7259,Z268⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4930 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 Z1849 104),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2813 126),Z6366,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4014,Z7546,(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5023 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2081 104),Z5699,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z590,Z4502,(R (R Z7748 u28 28) u92 92),Z590⟩,⟨Z1361,Z5287,Z1361,Z1361⟩,⟨(R Z2294 u106 106),Z5844,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3327,(R (R Z6847 u28 28) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z7108 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z4835,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5444 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6192,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3801,Z7313,(R u71 Z318 71)⟩,⟨Z1053,(R Z4950 u78 78),Z1053,Z1053⟩,⟨Z1885,(R Z5578 u93 93),Z1885,Z1885⟩,⟨Z2838,Z6418,Z2838,Z2838⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4082 u42 42) u78 78) u106 106),Z7601,(R Z490 u106 106)⟩,⟨Z1206,(R Z5047 u78 78),Z1206,Z1206⟩,⟨Z2196,(R (R Z5764 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z6644 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R (R Z4579 u42 42) u106 106),Z7781,Z638⟩,⟨Z1464,Z5314,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5960,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7159,Z88⟩,⟨(R u84 Z892 84),Z4869,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6254 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3833,(R Z7392 u111 111),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4971 u78 78) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5614 u42 42) u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2878,Z6478,Z2878,Z2878⟩⟩,⟨⟨Z529,Z4265,Z7656,Z529⟩,⟨(R u57 Z1239 57),(R (R Z5212 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u111 111),(R (R Z5780 u42 42) u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3195 126),Z6720,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z705,Z4630,Z705,Z705⟩,⟨Z1562,(R Z5336 u93 93),Z1562,Z1562⟩,⟨Z2426,Z5998,Z2426,Z2426⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7005,(R u1 Z12 1)⟩,⟨Z762,(R Z4745 u78 78),Z762,Z762⟩,⟨Z1634,(R Z5389 u127 127),Z1634,Z1634⟩,⟨(R u121 Z2538 121),(R (R Z6064 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3699,(R (R Z7238 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),Z4899,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1817,(R Z5518 u93 93),Z1817,Z1817⟩,⟨Z2761,Z6320,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7518,(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R (R Z5001 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5664 u42 42) u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u121 Z2951 121),(R (R Z6538 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4430 u42 42) u106 106),(R Z7727 u111 111),(R Z569 u28 28)⟩,⟨Z1322,Z5254,Z1322,Z1322⟩,⟨Z2274,Z5821,Z2274,Z2274⟩,⟨(R u126 Z3305 126),Z6812,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7065 u111 111),(R u65 Z29 65)⟩,⟨(R Z805 u78 78),Z4807,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5427 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R (R Z6130 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3763,Z7272,(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4936 u78 78) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1853,(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),Z1853,Z1853⟩,⟨Z2825,Z6374,Z2825,Z2825⟩⟩,⟨⟨Z443,Z4036,Z7572,Z443⟩,⟨(R u71 Z1175 71),(R Z5034 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R Z5706 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6592 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4555 u42 42) u106 106),(R (R Z7755 u28 28) u92 92),(R Z596 u92 92)⟩,⟨(R Z1365 u28 28),Z5299,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),(R Z5859 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3337,Z6855,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7129 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4842,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1728,Z5452,Z1728,Z1728⟩,⟨(R u116 Z2649 116),Z6204,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3809,Z7336,(R u71 Z322 71)⟩,⟨Z1072,(R Z4954 u78 78),Z1072,Z1072⟩,⟨(R Z1895 u38 38),(R (R Z5583 u93 93) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2848,Z6428,Z2848,Z2848⟩⟩,⟨⟨Z503,(R Z4096 u78 78),Z7619,Z503⟩,⟨(R u84 Z1213 84),(R (R Z5053 u78 78) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R (R Z5768 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6660,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4584 u42 42) u106 106),(R Z7791 u111 111),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5319,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5974,Z2404,Z2404⟩,⟨Z3384,Z6917,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7169,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z4874,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,Z5483,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6266,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R (R Z7444 u28 28) u92 92),(R u7 Z340 7)⟩,⟨Z1108,(R (R Z4976 u78 78) u93 93),Z1108,Z1108⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5627,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z6494 u28 28) u92 92),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z540,Z4306,Z7684,Z540⟩,⟨(R u57 Z1248 57),(R Z5221 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u111 111),(R (R Z5784 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3201 126),Z6733,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4636,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,(R (R Z5342 u42 42) u106 106),Z1578,Z1578⟩,⟨(R u46 Z2458 46),Z6008,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3434,(R (R Z6972 u28 28) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R Z7031 u111 111),(R u1 Z16 1)⟩,⟨Z774,(R (R Z4774 u42 42) u106 106),Z774,Z774⟩,⟨Z1646,(R Z5396 u127 127),Z1646,Z1646⟩,⟨(R u121 Z2547 121),Z6076,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,(R (R Z7248 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z4921 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,(R Z5524 u93 93),Z1827,Z1827⟩,⟨Z2770,(R Z6340 u111 111),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z415 65),(R Z3976 u78 78),(R (R Z7527 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5668 u42 42) u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2955 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,Z4453,(R (R Z7735 u28 28) u92 92),Z574⟩,⟨(R Z1338 u92 92),(R (R Z5270 u42 42) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2285,Z5829,Z2285,Z2285⟩,⟨Z3318,Z6825,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7075,(R u65 Z33 65)⟩,⟨Z809,(R Z4817 u93 93),Z809,Z809⟩,⟨(R u65 Z1689 65),Z5431,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6168,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z303 7),Z3780,(R Z7280 u111 111),(R u7 Z303 7)⟩,⟨Z1032,(R Z4940 u78 78),Z1032,Z1032⟩,⟨(R u104 Z1857 104),(R Z5561 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2829,Z6386,Z2829,Z2829⟩⟩,⟨⟨(R Z462 u42 42),(R Z4055 u78 78),(R (R Z7588 u28 28) u92 92),(R Z462 u42 42)⟩,⟨Z1191,(R Z5038 u78 78),Z1191,Z1191⟩,⟨(R u121 Z2121 121),(R (R Z5756 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z6614,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,(R (R Z4562 u42 42) u106 106),(R (R Z7765 u28 28) u92 92),Z602⟩,⟨Z1386,Z5305,Z1386,Z1386⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3352,Z6880,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R (R (R Z7134 u28 28) u92 92) u111 111),(R u65 Z65 65)⟩,⟨Z871,(R (R Z4861 u42 42) u106 106),Z871,Z871⟩,⟨(R u102 Z1739 102),(R (R Z5466 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2658,Z6220,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3824,(R (R Z7356 u28 28) u92 92),(R u71 Z327 71)⟩,⟨Z1076,(R Z4960 u78 78),Z1076,Z1076⟩,⟨(R u102 Z1902 102),Z5594,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2863,Z6448,Z2863,Z2863⟩⟩,⟨⟨Z517,(R Z4114 u78 78),Z7639,Z517⟩,⟨(R u84 Z1221 84),(R Z5194 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2217,(R (R Z5772 u42 42) u106 106),Z2217,Z2217⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6698,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4588 u42 42) u106 106) u127 127),Z7822,(R u46 Z656 46)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5326 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2413,Z5982,Z2413,Z2413⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,Z7181,(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,Z4883,Z908,Z908⟩,⟨Z1791,(R Z5493 u127 127),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6284 u111 111),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R (R Z7449 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1119,(R (R (R Z4981 u42 42) u78 78) u106 106),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z5634,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2920 104),Z6502,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z545,(R (R Z4330 u42 42) u106 106),(R (R Z7691 u28 28) u92 92),Z545⟩,⟨(R u121 Z1270 121),(R Z5227 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,(R (R (R Z5788 u42 42) u106 106) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3208 126),(R (R Z6754 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4693,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u93 93),Z5358,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u104 Z2498 104),(R Z6020 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3445,Z6985,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z7049,(R u65 Z20 65)⟩,⟨Z780,Z4784,Z780,Z780⟩,⟨(R Z1655 u92 92),(R Z5411 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2556,Z6100,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3742,(R (R Z7253 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),(R Z4925 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R (R Z5542 u42 42) u93 93) u106 106),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6358,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4009 u42 42) u106 106),Z7533,(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5673,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z2959 121),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z581,Z4492,(R (R Z7742 u28 28) u92 92),Z581⟩,⟨Z1352,(R (R Z5274 u42 42) u106 106),Z1352,Z1352⟩,⟨(R Z2290 u106 106),(R Z5834 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3322,(R (R Z6841 u28 28) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7092 u111 111),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z4828 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6180,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3786,Z7298,(R u7 Z308 7)⟩,⟨Z1046,(R Z4945 u78 78),Z1046,Z1046⟩,⟨(R u104 Z1862 104),(R (R Z5571 u93 93) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2833,Z6408,Z2833,Z2833⟩⟩,⟨⟨Z480,(R Z4060 u78 78),(R (R Z7593 u28 28) u92 92),Z480⟩,⟨Z1202,(R Z5042 u78 78),Z1202,Z1202⟩,⟨(R u121 Z2128 121),(R (R (R Z5760 u42 42) u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,(R (R Z4569 u42 42) u106 106),Z7775,Z620⟩,⟨(R Z1391 u92 92),Z5310,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5871 u127 127),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7149 u111 111),(R u65 Z69 65)⟩,⟨Z884,(R (R Z4865 u42 42) u106 106),Z884,Z884⟩,⟨(R Z1762 u106 106),(R (R Z5470 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2695 116),Z6240,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3828,Z7366,(R u71 Z331 71)⟩,⟨Z1088,(R (R Z4965 u78 78) u127 127),Z1088,Z1088⟩,⟨Z1911,(R (R Z5610 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2874,Z6460,Z2874,Z2874⟩⟩,⟨⟨Z522,Z4236,(R (R Z7646 u28 28) u92 92),Z522⟩,⟨(R u84 Z1226 84),(R Z5207 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2225,(R (R Z5776 u42 42) u106 106),Z2225,Z2225⟩,⟨(R u116 Z3105 116),Z6715,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z663,Z4604,(R Z7850 u111 111),Z663⟩,⟨Z1557,(R Z5331 u93 93),Z1557,Z1557⟩,⟨Z2420,(R (R Z5990 u28 28) u92 92),Z2420,Z2420⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,Z7203,(R Z162 u20 20)⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨Z1799,(R Z5505 u127 127),Z1799,Z1799⟩,⟨Z2735,Z6300,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3868,Z7457,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1125,(R Z4987 u78 78),Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z5643,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6512,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z550,(R Z4367 u127 127),Z7697,Z550⟩,⟨Z1288,(R (R Z5234 u93 93) u127 127),Z1288,Z1288⟩,⟨Z2259,Z5800,Z2259,Z2259⟩,⟨Z3231,(R (R Z6769 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),(R Z4732 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),(R (R Z5375 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R (R Z6994 u28 28) u92 92),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7001,(R u1 Z6 1)⟩,⟨(R Z754 u111 111),(R Z4739 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5380 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6056,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u84 Z179 84),Z3666,Z7227,(R u84 Z179 84)⟩,⟨(R Z941 u20 20),Z4896,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1814,(R Z5513 u93 93),Z1814,Z1814⟩,⟨Z2751,(R (R Z6312 u28 28) u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z389 1),Z3883,Z7508,(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R Z4995 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5651 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6532,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z559,(R Z4402 u93 93),Z7712,Z559⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5246 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2265 u42 42),(R Z5815 u127 127),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u126 Z3302 126),Z6795,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z7061,(R u65 Z26 65)⟩,⟨Z801,Z4800,Z801,Z801⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),Z3754,Z7261,(R Z269 u38 38)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4932 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6368,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z436,Z4018,Z7553,Z436⟩,⟨(R u71 Z1171 71),(R Z5029 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5701 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2964 121),Z6576,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4510 u127 127),(R (R Z7750 u28 28) u92 92),(R Z593 u92 92)⟩,⟨(R Z1362 u28 28),Z5288,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R Z5846 u127 127),Z2295,Z2295⟩,⟨Z3328,Z6848,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7114,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z4837 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5446,Z1706,Z1706⟩,⟨(R u116 Z2645 116),(R (R Z6194 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3803,(R (R Z7322 u28 28) u92 92),(R u71 Z319 71)⟩,⟨Z1056,(R (R Z4951 u78 78) u127 127),Z1056,Z1056⟩,⟨Z1888,(R (R Z5580 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2839,Z6420,Z2839,Z2839⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4083 u42 42) u78 78) u106 106),Z7604,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1207 u20 20),(R Z5048 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,(R (R Z5765 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z6650,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4581 u42 42) u106 106),Z7783,(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5315,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5964,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3378,(R (R Z6907 u28 28) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R Z7160 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z4870,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1776,Z5479,Z1776,Z1776⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6256 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3835,Z7394,(R u7 Z336 7)⟩,⟨Z1103,(R (R Z4972 u78 78) u93 93),Z1103,Z1103⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5615 u42 42) u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6480,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4274 u42 42) u106 106),Z7659,Z531⟩,⟨(R u57 Z1242 57),Z5215,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u111 111),(R (R Z5781 u42 42) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3197 126),(R (R Z6721 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4632,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,(R Z5337 u93 93),Z1566,Z1566⟩,⟨Z2427,Z6002,Z2427,Z2427⟩,⟨Z3428,Z6955,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7008,(R u1 Z13 1)⟩,⟨Z764,(R Z4747 u78 78),Z764,Z764⟩,⟨Z1635,Z5390,Z1635,Z1635⟩,⟨(R u121 Z2541 121),Z6068,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z187 84),Z3703,Z7241,(R u84 Z187 84)⟩,⟨(R u84 Z945 84),(R Z4900 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,(R Z5519 u93 93),Z1818,Z1818⟩,⟨Z2766,Z6324,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z401 1),Z3895,(R (R Z7522 u28 28) u92 92),(R u1 Z401 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z5012 u42 42) u78 78) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5665 u42 42) u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u121 Z2952 121),(R (R Z6542 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4431 u42 42) u106 106),Z7729,(R Z570 u28 28)⟩,⟨Z1331,(R Z5257 u127 127),Z1331,Z1331⟩,⟨Z2275,Z5824,Z2275,Z2275⟩,⟨(R u126 Z3306 126),Z6814,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R Z7072 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R Z806 u78 78),(R Z4812 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1674 1),(R Z5428 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R (R Z6132 u28 28) u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u102 Z292 102),Z3775,Z7274,(R u102 Z292 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4937 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5551 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2826,Z6376,Z2826,Z2826⟩⟩,⟨⟨Z446,Z4038,(R (R Z7578 u28 28) u92 92),Z446⟩,⟨Z1177,(R (R Z5035 u78 78) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R (R Z5753 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4556 u42 42) u106 106),(R (R (R Z7756 u28 28) u92 92) u111 111),(R Z597 u92 92)⟩,⟨(R Z1366 u28 28),(R Z5302 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2302 46),(R Z5861 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3339,Z6857,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3606,(R (R Z7130 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4848 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5453 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2651,Z6206,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z3818,Z7337,(R u71 Z324 71)⟩,⟨(R Z1073 u93 93),(R (R (R Z4956 u42 42) u78 78) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1897,(R (R Z5586 u93 93) u127 127),Z1897,Z1897⟩,⟨Z2850,Z6434,Z2850,Z2850⟩⟩,⟨⟨Z512,(R Z4100 u78 78),(R Z7620 u111 111),Z512⟩,⟨(R u84 Z1215 84),(R (R Z5055 u78 78) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2210,(R (R Z5769 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u121 Z3060 121),(R Z6664 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4585 u42 42) u106 106) u127 127),Z7793,(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),Z5320,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3385,(R (R Z6922 u28 28) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,Z7173,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z4875 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,Z5485,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6268,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R (R Z7445 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1110,(R (R Z4977 u78 78) u93 93),Z1110,Z1110⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5628,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u116 Z2911 116),(R (R Z6496 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z541,(R Z4309 u127 127),(R (R Z7688 u28 28) u92 92),Z541⟩,⟨(R u57 Z1250 57),(R Z5222 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,(R (R (R Z5785 u42 42) u106 106) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3203 126),(R (R Z6738 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4646 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,Z5344,Z1579,Z1579⟩,⟨Z2461,Z6014,Z2461,Z2461⟩,⟨Z3437,Z6978,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,Z7033,(R u1 Z17 1)⟩,⟨Z775,Z4775,Z775,Z775⟩,⟨Z1652,Z5401,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6080,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R (R Z7249 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z4922 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1833,(R Z5527 u93 93),Z1833,Z1833⟩,⟨Z2771,Z6348,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z418 65),Z3986,(R (R (R Z7528 u28 28) u92 92) u111 111),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5016 u42 42) u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R Z5669 u42 42) u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2956 121),(R (R Z6554 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z576,(R Z4467 u127 127),(R (R Z7737 u28 28) u92 92),Z576⟩,⟨Z1339,(R (R Z5271 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2286,(R Z5831 u127 127),Z2286,Z2286⟩,⟨Z3319,(R (R Z6829 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7076,(R u65 Z34 65)⟩,⟨(R Z810 u78 78),(R Z4822 u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5433 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,Z6172,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z304 7),Z3782,Z7282,(R u7 Z304 7)⟩,⟨Z1038,(R (R (R Z4942 u42 42) u78 78) u106 106),Z1038,Z1038⟩,⟨(R u116 Z1858 116),(R Z5562 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2830,(R Z6392 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R Z464 u42 42),(R Z4056 u78 78),(R (R Z7589 u28 28) u92 92),(R Z464 u42 42)⟩,⟨Z1196,(R Z5039 u78 78),Z1196,Z1196⟩,⟨(R u121 Z2123 121),(R (R Z5757 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),Z6616,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R (R Z4564 u42 42) u106 106),(R (R (R Z7767 u28 28) u92 92) u111 111),Z609⟩,⟨(R Z1388 u92 92),(R Z5306 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2313,(R Z5868 u127 127),Z2313,Z2313⟩,⟨Z3353,(R (R Z6891 u28 28) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R (R Z7136 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z873,(R (R Z4862 u42 42) u106 106),Z873,Z873⟩,⟨(R u102 Z1744 102),(R (R Z5467 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z6224 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z3825,(R (R Z7358 u28 28) u92 92),(R u71 Z328 71)⟩,⟨Z1077,(R Z4961 u78 78),Z1077,Z1077⟩,⟨(R u102 Z1903 102),(R Z5597 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2864,Z6452,Z2864,Z2864⟩⟩,⟨⟨Z518,(R Z4116 u78 78),(R (R Z7643 u28 28) u92 92),Z518⟩,⟨Z1223,Z5196,Z1223,Z1223⟩,⟨Z2219,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2219,Z2219⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6700,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z657,Z4590,(R Z7837 u111 111),Z657⟩,⟨Z1553,(R Z5327 u93 93),Z1553,Z1553⟩,⟨Z2415,Z5984,Z2415,Z2415⟩,⟨Z3412,Z6926,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R (R Z7192 u28 28) u92 92),Z141⟩,⟨Z909,Z4884,Z909,Z909⟩,⟨Z1792,(R Z5498 u127 127),Z1792,Z1792⟩,⟨(R u116 Z2713 116),Z6292,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3863,(R (R (R Z7450 u28 28) u92 92) u111 111),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1121,(R Z4984 u78 78),Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z5637 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6504,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨Z546,(R (R Z4331 u42 42) u106 106),(R (R Z7693 u28 28) u92 92),Z546⟩,⟨(R u121 Z1271 121),(R Z5230 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z5792,Z2250,Z2250⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6758,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4709,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5362 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u104 Z2500 104),Z6026,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3446,Z6988,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R Z7050 u111 111),(R u65 Z21 65)⟩,⟨Z783,(R Z4785 u93 93),Z783,Z783⟩,⟨Z1656,(R Z5416 u127 127),Z1656,Z1656⟩,⟨Z2560,Z6104,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3743,(R (R (R Z7254 u28 28) u92 92) u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R (R Z5543 u42 42) u93 93) u106 106),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 Z2807 126),Z6360,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4010 u42 42) u106 106),Z7535,(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2073 104),Z5675,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2960 121),(R (R Z6566 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z583,Z4494,(R (R Z7744 u28 28) u92 92),Z583⟩,⟨Z1355,(R (R Z5275 u42 42) u106 106),Z1355,Z1355⟩,⟨(R Z2291 u106 106),(R Z5836 u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3323,(R (R Z6842 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R (R Z7097 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4829,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5437,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6184,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3787,Z7299,(R u7 Z312 7)⟩,⟨Z1047,(R Z4946 u78 78),Z1047,Z1047⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5573 u93 93),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2834,(R (R Z6410 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R Z487 u78 78),(R Z4061 u78 78),(R (R (R Z7594 u28 28) u92 92) u111 111),(R Z487 u78 78)⟩,⟨(R Z1203 u20 20),(R Z5043 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u106 106),(R (R Z5761 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3032 57),Z6630,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R (R Z4570 u42 42) u106 106),Z7776,Z621⟩,⟨(R Z1392 u92 92),(R Z5311 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2347 u111 111),(R Z5872 u127 127),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3372,(R Z6898 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7152,(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R (R Z4866 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R (R Z5471 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6244,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3829,Z7370,(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4966 u78 78) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5611 u42 42) u106 106),Z1914,Z1914⟩,⟨(R Z2875 u127 127),Z6464,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z523,Z4240,(R (R Z7648 u28 28) u92 92),Z523⟩,⟨(R u84 Z1227 84),(R Z5208 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2230,(R (R Z5777 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3120 u92 92),Z6716,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u46 Z665 46),Z4610,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R Z5332 u93 93),Z1558,Z1558⟩,⟨Z2423,(R (R Z5992 u28 28) u92 92),Z2423,Z2423⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z163,Z3658,Z7204,Z163⟩,⟨Z932,(R Z4888 u127 127),Z932,Z932⟩,⟨Z1802,(R Z5507 u127 127),Z1802,Z1802⟩,⟨(R (R Z2740 u54 54) u61 61),Z6304,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z3875,Z7468,(R u71 Z368 71)⟩,⟨Z1126,(R Z4988 u78 78),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5644,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6518,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4371 u93 93),Z7699,Z551⟩,⟨Z1296,Z5235,Z1296,Z1296⟩,⟨Z2260,(R Z5806 u127 127),Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),Z6773,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4734 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5376 u42 42) u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6044,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,(R (R Z6995 u28 28) u92 92),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7002,(R u1 Z7 1)⟩,⟨Z758,(R (R (R Z4741 u42 42) u78 78) u106 106),Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5381 u42 42) u106 106) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6060,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u84 Z181 84),Z3668,(R (R Z7228 u28 28) u92 92),(R u84 Z181 84)⟩,⟨(R Z942 u20 20),(R Z4897 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1815,(R Z5515 u93 93),Z1815,Z1815⟩,⟨Z2757,Z6316,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z3884,Z7513,(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z4997 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z5652 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R (R Z6534 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z561,(R Z4408 u93 93),Z7719,Z561⟩,⟨Z1319,(R (R Z5248 u42 42) u106 106),Z1319,Z1319⟩,⟨Z2267,(R Z5816 u127 127),Z2267,Z2267⟩,⟨(R u126 Z3303 126),(R (R Z6796 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7062,(R u65 Z27 65)⟩,⟨Z803,(R (R Z4803 u42 42) u106 106),Z803,Z803⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6126,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z7262 u111 111),(R Z270 u38 38)⟩,⟨(R u84 Z1008 84),(R Z4933 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1851 104),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2816 126),Z6370,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,Z4028,(R Z7561 u111 111),Z440⟩,⟨(R u71 Z1172 71),(R Z5031 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z594,(R (R Z4553 u42 42) u106 106),(R (R (R Z7751 u28 28) u92 92) u111 111),Z594⟩,⟨(R Z1363 u28 28),(R Z5291 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5851 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3333,Z6849,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z7118 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z4839 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R (R Z6196 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3805,Z7325,(R u71 Z320 71)⟩,⟨Z1062,(R (R Z4952 u78 78) u93 93),Z1062,Z1062⟩,⟨(R Z1893 u38 38),(R Z5581 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2840,Z6422,Z2840,Z2840⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4084 u42 42) u78 78) u106 106),Z7612,(R (R Z492 u78 78) u106 106)⟩,⟨(R u84 Z1209 84),(R (R Z5050 u78 78) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2200,(R (R Z5766 u42 42) u106 106),Z2200,Z2200⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4582 u42 42) u106 106),(R Z7784 u111 111),(R Z647 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5317 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z5968,Z2402,Z2402⟩,⟨Z3380,Z6910,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,Z7162,(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z4872,Z899,Z899⟩,⟨Z1777,(R Z5480 u127 127),Z1777,Z1777⟩,⟨(R u116 Z2704 116),Z6260,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3837,(R (R Z7413 u28 28) u92 92),(R u7 Z337 7)⟩,⟨Z1104,(R (R Z4973 u78 78) u93 93),Z1104,Z1104⟩,⟨(R u102 Z1957 102),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6484 u111 111),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4275 u42 42) u106 106),Z7674,Z535⟩,⟨(R u57 Z1244 57),Z5218,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,(R (R (R Z5782 u42 42) u106 106) u127 127),Z2239,Z2239⟩,⟨(R u126 Z3199 126),Z6725,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4633,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R (R Z5339 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2454,Z6004,Z2454,Z2454⟩,⟨Z3430,(R (R Z6961 u28 28) u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7010,(R u1 Z14 1)⟩,⟨Z770,(R Z4748 u78 78),Z770,Z770⟩,⟨Z1640,Z5391,Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6070,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z189,Z3706,Z7242,Z189⟩,⟨(R u84 Z947 84),Z4901,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R (R Z5520 u93 93) u127 127),Z1820,Z1820⟩,⟨Z2767,Z6328,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z402 1),Z3939,(R (R Z7523 u28 28) u92 92),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5013 u42 42) u78 78) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2061 104),(R (R Z5666 u42 42) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2953 121),(R (R Z6544 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4434,(R (R Z7733 u28 28) u92 92),(R Z571 u28 28)⟩,⟨(R Z1336 u92 92),(R (R Z5268 u42 42) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2277,Z5826,Z2277,Z2277⟩,⟨(R Z3315 u127 127),Z6818,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7073,(R u65 Z31 65)⟩,⟨(R Z807 u78 78),(R Z4813 u93 93),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1675 1),(R Z5429 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6136,Z2613,Z2613⟩⟩,⟨⟨(R Z294 u78 78),Z3776,(R Z7275 u111 111),(R Z294 u78 78)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4938 u78 78) u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 Z1855 104),(R (R Z5558 u93 93) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2827,Z6378,Z2827,Z2827⟩⟩,⟨⟨Z452,Z4042,Z7581,Z452⟩,⟨Z1182,(R Z5036 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R Z5754 u42 42) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z6602,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4558 u42 42) u106 106),(R (R Z7758 u28 28) u92 92),(R Z598 u92 92)⟩,⟨Z1379,Z5303,Z1379,Z1379⟩,⟨(R u46 Z2304 46),Z5864,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3608,(R (R Z7131 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z859,(R (R Z4859 u42 42) u106 106),Z859,Z859⟩,⟨(R Z1735 u38 38),(R (R Z5464 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2655,Z6208,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3821,Z7347,(R u71 Z325 71)⟩,⟨(R Z1074 u93 93),(R Z4958 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1899 102),(R (R Z5588 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2852,Z6436,Z2852,Z2852⟩⟩,⟨⟨Z514,(R Z4104 u78 78),Z7634,Z514⟩,⟨(R u84 Z1219 84),(R (R Z5056 u78 78) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2212,(R (R Z5770 u42 42) u106 106),Z2212,Z2212⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z653,(R (R (R Z4586 u42 42) u106 106) u127 127),Z7797,Z653⟩,⟨(R u126 Z1541 126),Z5321,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,Z5978,Z2409,Z2409⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R (R Z7178 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z4876,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1789,(R Z5487 u127 127),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6272,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3860,(R (R Z7446 u28 28) u92 92),(R u71 Z361 71)⟩,⟨Z1114,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1114,Z1114⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5631 u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u104 Z2914 104),Z6498,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z543,Z4319,(R (R Z7689 u28 28) u92 92),Z543⟩,⟨(R u57 Z1254 57),(R Z5223 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2247,(R (R Z5786 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u126 Z3204 126),Z6742,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4648 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R Z5351 u127 127),Z1584,Z1584⟩,⟨(R u46 Z2467 46),Z6016,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3441,(R (R Z6982 u28 28) u92 92),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7043 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z777,Z4780,Z777,Z777⟩,⟨(R Z1653 u92 92),(R Z5402 u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2550 121),Z6086,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,(R (R Z7250 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z4923 u78 78) u93 93),Z958,Z958⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5530 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2800 126),Z6352,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z421 65),Z3990,(R (R Z7530 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5017 u42 42) u78 78) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5670 u42 42) u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z2957 121),(R (R Z6556 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z577,(R (R Z4474 u42 42) u106 106),(R (R Z7740 u28 28) u92 92),Z577⟩,⟨(R Z1340 u92 92),(R (R Z5272 u42 42) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2287,Z5832,Z2287,Z2287⟩,⟨Z3320,(R (R Z6839 u28 28) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7079 u111 111),Z35⟩,⟨Z811,(R Z4824 u93 93),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6176,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z3783,Z7289,(R u7 Z305 7)⟩,⟨Z1041,(R Z4943 u78 78),Z1041,Z1041⟩,⟨(R u116 Z1860 116),(R (R Z5565 u93 93) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2831,Z6400,Z2831,Z2831⟩⟩,⟨⟨(R Z465 u42 42),(R Z4057 u78 78),(R (R Z7590 u28 28) u92 92),(R Z465 u42 42)⟩,⟨Z1197,(R Z5040 u78 78),Z1197,Z1197⟩,⟨(R u121 Z2125 121),(R (R Z5758 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z6620 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,(R (R Z4565 u42 42) u106 106),Z7769,Z615⟩,⟨(R Z1389 u92 92),Z5307,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5869,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7139,(R u65 Z67 65)⟩,⟨Z882,(R (R Z4863 u42 42) u106 106),Z882,Z882⟩,⟨(R u102 Z1750 102),(R (R Z5468 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,Z6232,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),Z3826,(R (R (R Z7359 u28 28) u92 92) u111 111),(R u71 Z329 71)⟩,⟨Z1079,(R Z4963 u78 78),Z1079,Z1079⟩,⟨(R u102 Z1905 102),(R (R Z5608 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2872 u127 127),(R (R Z6454 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z519,(R (R Z4120 u78 78) u127 127),(R (R Z7644 u28 28) u92 92),Z519⟩,⟨Z1224,(R (R Z5198 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2223,(R (R Z5774 u42 42) u106 106),Z2223,Z2223⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6708 u111 111),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4594,Z7839,(R u46 Z659 46)⟩,⟨Z1554,(R Z5328 u93 93),Z1554,Z1554⟩,⟨Z2417,Z5986,Z2417,Z2417⟩,⟨Z3413,(R (R Z6936 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z152,Z3653,Z7193,Z152⟩,⟨Z910,Z4885,Z910,Z910⟩,⟨Z1793,Z5500,Z1793,Z1793⟩,⟨Z2719,Z6294,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),Z3864,(R (R Z7452 u28 28) u92 92),(R u71 Z365 71)⟩,⟨Z1123,(R Z4985 u78 78),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5640,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6506,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z547,Z4334,(R (R (R Z7694 u28 28) u92 92) u111 111),Z547⟩,⟨(R u121 Z1276 121),(R Z5231 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,Z5794,Z2251,Z2251⟩,⟨Z3229,Z6760,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5373 u42 42) u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6028,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3449,(R (R Z6992 u28 28) u92 92),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R (R Z7058 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z790,(R (R Z4789 u42 42) u106 106),Z790,Z790⟩,⟨(R Z1657 u92 92),(R Z5419 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2570,Z6112,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3749,(R (R Z7256 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4928 u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1845 104),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2809 126),(R (R Z6362 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4011 u42 42) u106 106),Z7538,(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R Z5021 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2074 104),(R Z5686 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2961 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z585,Z4498,(R (R (R Z7745 u28 28) u92 92) u111 111),Z585⟩,⟨Z1358,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1358,Z1358⟩,⟨(R Z2292 u106 106),(R Z5837 u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3325,(R (R Z6844 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7101,(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z4832,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z5439,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6188,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,Z7300,(R u7 Z315 7)⟩,⟨Z1049,(R Z4947 u78 78),Z1049,Z1049⟩,⟨(R u116 Z1864 116),(R (R Z5576 u93 93) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2836,(R (R Z6412 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4067 u78 78) u93 93),(R (R Z7596 u28 28) u92 92),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1204 u20 20),(R Z5044 u78 78),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2189,(R (R Z5762 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6632,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R (R Z4571 u42 42) u106 106),Z7778,Z623⟩,⟨Z1393,(R Z5312 u127 127),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5954,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7154,(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4867 u42 42) u106 106) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1768,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1768,Z1768⟩,⟨(R u116 Z2697 116),Z6248,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3830,Z7377,(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4967 u78 78) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,(R (R Z5612 u42 42) u106 106),Z1923,Z1923⟩,⟨(R Z2876 u127 127),Z6468,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z525,Z4248,(R (R Z7651 u28 28) u92 92),Z525⟩,⟨Z1232,Z5209,Z1232,Z1232⟩,⟨Z2235,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2235,Z2235⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6717,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4614,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,(R Z5333 u93 93),Z1559,Z1559⟩,⟨Z2424,Z5994,Z2424,Z2424⟩,⟨Z3424,(R (R Z6949 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,Z7209,(R Z164 u20 20)⟩,⟨Z935,Z4891,Z935,Z935⟩,⟨Z1805,(R Z5508 u127 127),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6306,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3880,(R Z7476 u111 111),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1127,(R Z4989 u78 78),Z1127,Z1127⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5646 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2945 57),Z6520,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R (R (R Z4383 u42 42) u93 93) u106 106),Z7701,Z553⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5237 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2261,Z5809,Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6783 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4735 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5377 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6046,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3472,(R (R Z6997 u28 28) u92 92),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3496,Z7003,(R u1 Z10 1)⟩,⟨Z759,(R Z4743 u78 78),Z759,Z759⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5387,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z6062 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u84 Z183 84),Z3670,Z7234,(R u84 Z183 84)⟩,⟨Z943,Z4898,Z943,Z943⟩,⟨Z1816,(R Z5517 u93 93),Z1816,Z1816⟩,⟨Z2758,Z6318,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z396 1),Z3885,Z7515,(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),(R Z4998 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R (R Z5663 u42 42) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),(R (R Z6536 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z564,(R Z4416 u93 93),(R Z7720 u111 111),Z564⟩,⟨Z1320,Z5253,Z1320,Z1320⟩,⟨Z2273,Z5818,Z2273,Z2273⟩,⟨(R u126 Z3304 126),(R (R Z6808 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7064,(R u65 Z28 65)⟩,⟨Z804,Z4804,Z804,Z804⟩,⟨(R u1 Z1668 1),(R Z5425 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2589 116),Z6128,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3757,Z7266,(R Z271 u38 38)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4934 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1852 116),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6372,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z441,Z4030,(R (R Z7568 u28 28) u92 92),Z441⟩,⟨(R u71 Z1174 71),(R Z5032 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R Z5704 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6588,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4554 u42 42) u106 106),(R (R Z7753 u28 28) u92 92),(R Z595 u92 92)⟩,⟨(R Z1364 u28 28),Z5293,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2299 46),(R Z5852 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3335,Z6852,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7128 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4840,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,Z5450,Z1715,Z1715⟩,⟨(R u116 Z2647 116),Z6200,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3806,Z7326,(R u71 Z321 71)⟩,⟨(R Z1070 u93 93),(R Z4953 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1894 u38 38),(R Z5582 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2842,Z6424,Z2842,Z2842⟩⟩,⟨⟨Z493,(R Z4092 u78 78),Z7617,Z493⟩,⟨Z1212,(R Z5051 u78 78),Z1212,Z1212⟩,⟨Z2204,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2204,Z2204⟩,⟨(R u121 Z3058 121),Z6658,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4583 u42 42) u106 106),Z7786,(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5318,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,Z5972,Z2403,Z2403⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R Z7167 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z4873,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z5481,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6264,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3854,Z7417,(R u7 Z339 7)⟩,⟨Z1105,(R (R Z4975 u78 78) u93 93),Z1105,Z1105⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5620,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6492,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4276 u42 42) u106 106),(R Z7682 u111 111),Z538⟩,⟨(R u57 Z1245 57),Z5220,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2240 u111 111),(R (R Z5783 u42 42) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3200 126),Z6732,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4634,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1577,Z5340,Z1577,Z1577⟩,⟨(R u46 Z2455 46),Z6006,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3433,Z6965,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7016,(R u1 Z15 1)⟩,⟨Z771,(R (R Z4750 u78 78) u127 127),Z771,Z771⟩,⟨Z1642,Z5395,Z1642,Z1642⟩,⟨(R u121 Z2544 121),Z6074,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,Z7244,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4903 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1822,Z1822⟩,⟨Z2769,Z6336,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z405 1),Z3947,(R (R Z7525 u28 28) u92 92),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5014 u42 42) u78 78) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2064 104),(R (R Z5667 u42 42) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2954 121),(R (R Z6546 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z573,Z4452,(R (R Z7734 u28 28) u92 92),Z573⟩,⟨(R Z1337 u92 92),(R (R Z5269 u42 42) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2278,Z5828,Z2278,Z2278⟩,⟨Z3317,(R (R Z6819 u28 28) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7074,(R u65 Z32 65)⟩,⟨(R Z808 u78 78),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1677 1),(R (R Z5430 u93 93) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2626,Z6146,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z3778,Z7279,(R u7 Z302 7)⟩,⟨Z1023,(R Z4939 u78 78),Z1023,Z1023⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5559 u93 93),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2828,Z6380,Z2828,Z2828⟩⟩,⟨⟨Z457,(R Z4046 u127 127),Z7582,Z457⟩,⟨Z1184,(R Z5037 u78 78),Z1184,Z1184⟩,⟨(R Z2105 u42 42),(R (R Z5755 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z3020 57),Z6608,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R (R Z4560 u42 42) u106 106),(R (R (R Z7763 u28 28) u92 92) u111 111),Z599⟩,⟨Z1384,Z5304,Z1384,Z1384⟩,⟨Z2308,(R Z5865 u127 127),Z2308,Z2308⟩,⟨Z3351,(R Z6878 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R (R Z7133 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z864,(R (R Z4860 u42 42) u106 106),Z864,Z864⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5465 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2656,Z6212,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3823,(R (R Z7355 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R Z1075 u93 93),(R Z4959 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1900 102),Z5593,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2855,(R Z6440 u111 111),Z2855,Z2855⟩⟩,⟨⟨Z515,(R Z4112 u78 78),Z7637,Z515⟩,⟨(R u84 Z1220 84),Z5193,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2213,(R (R Z5771 u42 42) u106 106),Z2213,Z2213⟩,⟨Z3071,(R Z6692 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z654,(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z7820 u111 111),Z654⟩,⟨(R u126 Z1544 126),Z5324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z5980,Z2412,Z2412⟩,⟨Z3388,Z6924,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,Z7179,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4877,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,Z5491,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6280,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3861,(R (R Z7447 u28 28) u92 92),(R u71 Z362 71)⟩,⟨Z1116,(R Z4979 u78 78),Z1116,Z1116⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6500,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z544,Z4322,(R (R Z7690 u28 28) u92 92),Z544⟩,⟨(R u121 Z1265 121),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,(R (R (R Z5787 u42 42) u106 106) u127 127),Z2248,Z2248⟩,⟨(R u126 Z3206 126),(R Z6745 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R (R Z5353 u42 42) u106 106),Z1585,Z1585⟩,⟨(R u104 Z2497 104),(R Z6018 u111 111),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3443,Z6983,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7045,(R u65 Z19 65)⟩,⟨Z779,Z4782,Z779,Z779⟩,⟨(R Z1654 u92 92),Z5409,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2551 121),(R Z6092 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3732,(R (R Z7251 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z4924 u78 78),Z969,Z969⟩,⟨(R Z1842 u52 52),(R (R Z5531 u93 93) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2803 126),Z6356,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4003,Z7531,(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z2958 121),(R (R (R Z6558 u28 28) u92 92) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z579,Z4490,(R (R Z7741 u28 28) u92 92),Z579⟩,⟨Z1341,(R (R Z5273 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2289 u106 106),Z5833,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3321,(R (R Z6840 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R (R Z7085 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z4825 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5435,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6178,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R (R Z7297 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1044,(R Z4944 u78 78),Z1044,Z1044⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5568 u93 93),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2832,Z6404,Z2832,Z2832⟩⟩,⟨⟨Z469,(R Z4059 u78 78),(R (R Z7591 u28 28) u92 92),Z469⟩,⟨Z1198,(R (R Z5041 u78 78) u127 127),Z1198,Z1198⟩,⟨(R u121 Z2126 121),(R (R Z5759 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6626,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z618,(R (R Z4566 u42 42) u106 106),Z7772,Z618⟩,⟨(R Z1390 u92 92),(R Z5309 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5870 u127 127),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7141,(R u65 Z68 65)⟩,⟨Z883,(R (R Z4864 u42 42) u106 106),Z883,Z883⟩,⟨(R u102 Z1757 102),(R (R Z5469 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2693 116),Z6236,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3827,(R (R Z7361 u28 28) u92 92),(R u71 Z330 71)⟩,⟨Z1082,(R Z4964 u78 78),Z1082,Z1082⟩,⟨Z1909,(R (R Z5609 u42 42) u106 106),Z1909,Z1909⟩,⟨(R Z2873 u127 127),(R (R Z6456 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z520,Z4208,(R (R Z7645 u28 28) u92 92),Z520⟩,⟨(R u84 Z1225 84),Z5205,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2224,(R (R Z5775 u42 42) u106 106),Z2224,Z2224⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6713,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4602,(R Z7841 u111 111),(R u46 Z661 46)⟩,⟨Z1555,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1555,Z1555⟩,⟨Z2418,Z5988,Z2418,Z2418⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z7196,Z159⟩,⟨Z915,Z4886,Z915,Z915⟩,⟨Z1794,(R Z5502 u127 127),Z1794,Z1794⟩,⟨Z2732,Z6296,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z366 71),Z3866,Z7455,(R u71 Z366 71)⟩,⟨Z1124,(R Z4986 u78 78),Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z5642 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2924 104),Z6508,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z548,Z4362,(R (R Z7696 u28 28) u92 92),Z548⟩,⟨(R u121 Z1277 121),(R Z5232 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z5795 u127 127),Z2252,Z2252⟩,⟨Z3230,Z6764,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z733 71),Z4724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5374 u42 42) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3469,(R (R Z6993 u28 28) u92 92),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,Z7059,(R u65 Z23 65)⟩,⟨Z791,Z4795,Z791,Z791⟩,⟨(R Z1658 u92 92),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6114,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3752,Z7258,Z247⟩,⟨(R u84 Z1002 84),(R Z4929 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1847 116),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6364 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4012 u42 42) u106 106),Z7540,(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5022 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2076 104),Z5698,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2962 121),Z6570,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z587,Z4500,(R (R Z7747 u28 28) u92 92),Z587⟩,⟨Z1359,Z5280,Z1359,Z1359⟩,⟨Z2293,Z5841,Z2293,Z2293⟩,⟨Z3326,(R (R (R Z6845 u28 28) u92 92) u111 111),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,Z7103,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4834,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5441,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6190,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3792,Z7301,(R u7 Z317 7)⟩,⟨Z1050,(R Z4949 u78 78),Z1050,Z1050⟩,⟨Z1871,(R Z5577 u93 93),Z1871,Z1871⟩,⟨Z2837,Z6416,Z2837,Z2837⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R (R Z4081 u42 42) u78 78) u106 106),Z7597,(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1205 u20 20),(R (R Z5046 u78 78) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R (R Z5763 u42 42) u106 106),Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z6638,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R (R Z4573 u42 42) u106 106),(R Z7779 u111 111),Z625⟩,⟨Z1461,(R Z5313 u93 93),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5956,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R Z7155 u111 111),Z87⟩,⟨(R u84 Z891 84),Z4868,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6252,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z334,Z3832,Z7379,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5613 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2877 u127 127),Z6472,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z526,(R Z4252 u127 127),Z7652,Z526⟩,⟨Z1235,Z5210,Z1235,Z1235⟩,⟨(R Z2236 u111 111),(R (R Z5779 u42 42) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6719,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4618 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1560,(R Z5335 u93 93),Z1560,Z1560⟩,⟨Z2425,Z5996,Z2425,Z2425⟩,⟨Z3425,Z6950,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3663,Z7211,(R Z165 u20 20)⟩,⟨(R Z938 u20 20),(R Z4893 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,(R Z5509 u93 93),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),Z6308,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3881,(R (R Z7491 u28 28) u92 92),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1128,(R (R Z4990 u78 78) u127 127),Z1128,Z1128⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5647,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2946 57),(R Z6524 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,(R Z4390 u93 93),Z7704,Z555⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5242,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z5810 u127 127),Z2262,Z2262⟩,⟨(R (R Z3234 u61 61) u64 64),Z6787,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4737 u78 78) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R (R Z5378 u42 42) u106 106),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3488,(R (R (R Z6998 u28 28) u92 92) u111 111),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41483 ok41483)
